import Phase89
open Complex Finset
open scoped ComplexConjugate
noncomputable section
namespace SC89
set_option maxHeartbeats 1800000
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def q (M : Matrix A A ℂ) (x : A → ℂ) : ℂ := ∑ i, ∑ j, conj (x i) * x j * M i j

theorem avgSum {T : Type} [Fintype T] (f : (A → ℂ) → T → ℂ) :
    avg (fun x => ∑ t, f x t) = ∑ t, avg (fun x => f x t) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (A → ZMod 4))),
    Finset.sum_add_distrib]
  simp only [div_eq_mul_inv, sum_mul]

theorem avgMul (f : (A → ℂ) → ℂ) (z : ℂ) :
    avg (fun x => f x * z) = avg f * z := by
  unfold avg
  rw [← sum_mul, ← sum_mul]
  ring

theorem avgSub (f g : (A → ℂ) → ℂ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg
  simp only [sum_sub_distrib]
  ring

theorem bilinear (M N : Matrix A A ℂ) :
    avg (fun x => q M x * q N x) = M.trace * N.trace + (M*N).trace := by
  have one (i j k l : A) :
      avg (fun x => conj (x i) * x j * M i j * (conj (x k) * x l * N k l)) =
       (d i j*d k l + d i l*d k j)*(M i j * N k l) := by
    rw [←four_avg, ←avgMul]
    congr 1
    funext x
    dsimp [four]
    ring
  unfold q
  simp only [Finset.sum_mul, Finset.mul_sum, avgSum, one, add_mul, sum_add_distrib]
  simp only [d, ite_mul, zero_mul, one_mul, sum_ite_irrel,
    Fintype.sum_ite_eq, Fintype.sum_ite_eq', sum_const_zero, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    sum_mul, mul_sum]
  try rw [Finset.sum_comm (f := fun i j => M i j * N j i)]

def sl (W : Matrix (A × B) (A × B) ℂ) (s t : B) : Matrix A A ℂ :=
  Matrix.of fun i j => W (i,s) (j,t)
def comp (W : Matrix (A × B) (A × B) ℂ) (x : A → ℂ) : Matrix B B ℂ :=
  Matrix.of fun s t => q (sl W s t) x
def part (W : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun i j => ∑ s, W (i,s) (j,s)
def flipW (W : Matrix (A × B) (A × B) ℂ) : Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun i j => W i.swap j.swap
def G (M : Matrix B B ℂ) : ℂ := M.trace*M.trace - (M*M).trace

omit [DecidableEq A] [DecidableEq B] in
theorem flip_trace (W : Matrix (A × B) (A × B) ℂ) :
    (flipW W).trace = W.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, flipW,
    Matrix.of_apply, Prod.swap_prod_mk]
  rw [sum_comm]

omit [DecidableEq A] [DecidableEq B] in
theorem compress_trace (W : Matrix (A × B) (A × B) ℂ) (x : A → ℂ) :
    (comp W x).trace = q (part W) x := by
  simp only [Matrix.trace, Matrix.diag_apply, comp, sl, part, Matrix.of_apply, q, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

omit [DecidableEq A] [DecidableEq B] in
theorem rearrange (F : A → A → B → B → ℂ) :
    (∑ s, ∑ t, ∑ i, ∑ j, F i j s t) = ∑ i, ∑ s, ∑ j, ∑ t, F i j s t := by
  calc
   _ = ∑ s, ∑ i, ∑ t, ∑ j, F i j s t := sum_congr rfl fun _ _ => sum_comm
   _ = _ := by
     rw [sum_comm]
     exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq A] [DecidableEq B] in
theorem trSquareFlip (W : Matrix (A × B) (A × B) ℂ) :
    (flipW W * flipW W).trace = (W * W).trace := by
  rw [← flip_trace (W*W)]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, flipW, Matrix.of_apply, Fintype.sum_prod_type, Prod.swap_prod_mk]
  rw [sum_comm]

omit [DecidableEq B] in
theorem energy (W : Matrix (A × B) (A × B) ℂ) :
    avg (fun x => (comp W x * comp W x).trace) =
      (part (flipW W) * part (flipW W)).trace + (W*W).trace := by
  change avg (fun x => ∑ s, ∑ t, q (sl W s t) x * q (sl W t s) x) = _
  simp only [avgSum, bilinear, sum_add_distrib]
  congr 1
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sl, Matrix.of_apply,
      Fintype.sum_prod_type]
    exact rearrange (fun i j s t => W (i,s) (j,t) * W (j,t) (i,s))

omit [DecidableEq B] in
theorem oneSide (W : Matrix (A × B) (A × B) ℂ) :
    avg (fun x => G (comp W x)) = G W + (part W*part W).trace -
        (part (flipW W)*part (flipW W)).trace := by
  have tr : (part W).trace = W.trace := by
    simp only [part, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.of_apply]
  simp only [G, avgSub, compress_trace, bilinear, tr, energy]
  ring

theorem cancellation (W : Matrix (A × B) (A × B) ℂ) :
    avg (fun x => G (comp W x)) + avg (fun y => G (comp (flipW W) y)) = 2 * G W := by
  have ff : flipW (flipW W) = W := rfl
  rw [oneSide, oneSide, ff]
  simp only [G, flip_trace, trSquareFlip]
  ring

#print axioms bilinear
#print axioms energy
#print axioms cancellation
end SC89
