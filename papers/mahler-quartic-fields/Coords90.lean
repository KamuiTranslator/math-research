import Table90
open Cyclic88 Finset
noncomputable section
namespace Box90
set_option maxHeartbeats 2500000

def step (B : ℕ) : ℤ := if B%4=0 then 1 else 2
def discriminant (x : ℕ × ℕ) : ℝ :=
  (if x.1%4=0 then 1 else 16)*(rad x:ℝ)^3

-- PPW section 2.2, A = 1 and D odd, B even. The coordinates have denominator 4.
def integers (x : ℕ × ℕ) (a b c d : ℤ) : Prop :=
  if x.1%4=0 then
    a%2=b%2 ∧ b%2=c%2 ∧ c%2=d%2 ∧
    ((x.2%4=1 ∧ (a-b-c+d)%4=0) ∨ (x.2%4=3 ∧ (a-b-c-d)%4=0))
  else ∃ i j k l : ℤ, i%2=j%2 ∧ k%2=l%2 ∧ a=2*i ∧ b=2*j ∧ c=2*k ∧ d=2*l

theorem g_cases (b : ℕ) : step b=1 ∨ step b=2 := by unfold step;split <;> simp

theorem param {x : ℕ × ℕ} (h : admiss x) :
    rad x%2=1 ∧ ((1+x.1)%4=1 ↔ x.1%4=0) ∧ ((1+x.1)%4=3 ↔ x.1%4≠0) := by
  have b := Nat.dvd_iff_mod_eq_zero.mp h.2.1
  have c := h.2.2.2.1
  unfold rad
  rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod x.2,b,c]
  norm_num
  omega

theorem coordinates {x : ℕ × ℕ} (h : admiss x) (a b c d : ℤ) :
    integers x a b c d ↔ ppw (step x.1) x.2 a b c d := by
  have o := h.2.2.2.1
  unfold integers ppw step
  split
  · omega
  · constructor
    · rintro ⟨i,j,k,l,t,w,rfl,rfl,rfl,rfl⟩
      omega
    · intro v
      exact ⟨a/2,b/2,c/2,d/2,by omega⟩

def move (w : ℤ × ℤ × ℤ × ℤ) := (w.1,-w.2.1,-w.2.2.2,w.2.2.1)
def primitive (a b c d : ℤ) : Prop :=
  let w := (a,b,c,d)
  move w≠w ∧ move (move w)≠w ∧ move (move (move w))≠w

theorem prim (a b c d : ℤ) : primitive a b c d ↔ c≠0 ∨ d≠0 := by
  unfold primitive move
  dsimp only
  simp only [ne_eq,Prod.mk.injEq]
  simp only [true_and,neg_neg]
  constructor
  · rintro ⟨_,h,_⟩
    by_contra w
    push Not at w
    exact h ⟨by omega,by omega⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro ⟨_,f,g⟩;omega
    · rintro ⟨f,g⟩;omega
    · rintro ⟨_,f,g⟩;omega

def rootD (x : ℕ × ℕ) := Real.sqrt (rad x:ℝ)
def rho (x : ℕ × ℕ) := Real.sqrt ((rad x:ℝ)+x.1*rootD x)
def sigmaR (x : ℕ × ℕ) := Real.sqrt ((rad x:ℝ)-x.1*rootD x)

lemma roots_eq {x : ℕ × ℕ} {R p s : ℝ} (h : rootsFor x R p s) :
    rootD x=R ∧ rho x=p ∧ sigmaR x=s := by
  obtain ⟨r,w,p0,s0,pe,se⟩ := h
  have e : rootD x=R := by unfold rootD;rw [←w,Real.sqrt_sq r.le]
  refine ⟨e,?_,?_⟩
  · unfold rho
    rw [e,←w,←pe,Real.sqrt_sq p0]
  · unfold sigmaR
    rw [e,←w,←se,Real.sqrt_sq s0]

def heightsOf (x : ℕ × ℕ) : Set ℝ :=
  {H | ∃ a b c d : ℤ, integers x a b c d ∧ primitive a b c d ∧
    H=measure4 (rootD x) (rho x) (sigmaR x) (a:ℝ) b c d}

def ppwModel : Model (ℕ × ℕ) := ⟨id,admiss,discriminant,heightsOf⟩

lemma rescale (t : ℝ) : ht4 (4*t) = unitH t := by
  unfold ht4 unitH
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  congr 1
  ring

theorem specialize : LatticeData ppwModel where
  kind _ h := h
  same _ _ _ _ h := congrArg rad (show _ = _ from h)
  index x _ := by
    change ∃ i : ℕ, 1 ≤ i ∧ i ≤ 256 ∧ discriminant x*(i:ℝ)^2=256*(rad x:ℝ)^3
    unfold discriminant
    split
    · exact ⟨16,by norm_num,by norm_num,by norm_num;ring⟩
    · exact ⟨4,by norm_num,by norm_num,by norm_num;ring⟩
  scaled x h R p s v H e := by
    obtain ⟨a,b,c,d,w,t,eq⟩ := (show H∈heightsOf x from e)
    obtain ⟨r,u,l⟩ := roots_eq v
    rw [r,u,l] at eq
    exact ⟨a,b,c,d,(prim _ _ _ _).mp t,eq⟩
  integral x h R p s v a := by
    have h1 := (coordinates h (4*a) 4 4 4).mpr (by
      have g := g_cases x.1
      have o := h.2.2.2.1
      unfold ppw
      omega)
    obtain ⟨r,u,l⟩ := roots_eq v
    refine ⟨4*a,4,4,4,h1,(prim _ _ _ _).mpr (by norm_num),?_⟩
    change _ = measure4 (rootD x) (rho x) (sigmaR x) ((4*(a:ℤ):ℤ):ℝ) 4 4 4
    rw [r,u,l]
    unfold measure4
    push_cast
    simp only [←rescale]
    ring_nf
#print axioms coordinates
#print axioms prim
#print axioms specialize
end Box90
