-- A402918 R2. No Mathlib, no unchecked computation.
import Target
namespace Spiral
open Dir Tail
set_option autoImplicit false
set_option maxHeartbeats 2000000

def liftFrame (c : Int) (s : Frame × Int) : Frame × Int :=
  (⟨s.1.dir,s.1.u,s.1.v+c⟩,s.2)
def shift (c : Int) (p : Cell) : Cell := ⟨p.i,p.j+c⟩

theorem shiftU (c : Int) (p : Cell) (x y : Int) :
    U (shift c p) x (y+c) = U p x y := by
  simp [U,shift]
theorem shiftStep (c : Int) (p : Cell) (s : Frame × Int) (d : Int) :
    step (shift c p) d (liftFrame c s) = liftFrame c (step p d s) := by
  rcases s with ⟨⟨dir,x,y⟩,w⟩
  cases dir <;> simp only [step,liftFrame] <;>
    simp only [show y+c+d=y+d+c by omega, show y+c-d=y-d+c by omega,shiftU]

theorem shiftRun (c : Int) (p : Cell) (s : Frame × Int) (k : Nat) :
    run (shift c p) (liftFrame c s) k = liftFrame c (run p s k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,ih,shiftStep,run]

theorem shiftRepeated (c : Int) (p : Cell) (s : Frame × Int) (k l : Nat) :
    repeated (shift c p) k (liftFrame c s) l = liftFrame c (repeated p k s l) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [repeated,ih,shiftRun,repeated]

theorem original (r : Tail) (m : Nat) (p : Cell) :
    atOrigin r m (shift (centerY r m) p) = (origin,wind r m p) := by
  have h : liftFrame (centerY r m) (start r m,0) = (origin,0) := by
    cases r <;> simp [start,centerY,liftFrame,origin] <;> omega
  unfold atOrigin
  rw [← h,shiftRepeated]
  change liftFrame (centerY r m) (actual r m p) = _
  rw [actual_eq]
  cases r <;> simp [start,centerY,liftFrame,origin] <;> omega

theorem counted_eq (r : Tail) (m N : Nat) (h : 6*m+3 ≤ N) :
    counted r m N = polynomial r m := by
  change mass N (fun p => hit (atOrigin r m (shift (centerY r m) p)).2) = _
  simp only [original]
  exact all_windows r m N h

-- The nth allowed order: positive, not divisible by 4, with exactly n
-- allowed positive integers up to and including that order.
theorem ranking (j : Nat) :
    let k := order (residue j) (j/3)
    0 < k ∧ k % 4 ≠ 0 ∧ k - k/4 = j+1 := by
  have h : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
  rcases h with h|h|h <;> simp only [order,residue,h,offset] <;> omega

def closed (n : Nat) : Int :=
  match n with
  | 0 => 0
  | j+1 => polynomial (residue j) (j/3)

theorem seq_closed (e n : Nat) : seq e n = closed n := by
  cases n with
  | zero => rfl
  | succ j => exact counted_eq _ _ _ (by omega)

theorem third_diff (r : Tail) (m : Nat) :
    polynomial r (m+3) - 3*polynomial r (m+2) + 3*polynomial r (m+1)
      - polynomial r m = 0 := by
  cases r <;> simp only [polynomial,Int.natCast_add,Int.natCast_one] <;> grind

theorem generating_function : Statement := by
  intro e n
  simp only [seq_closed]
  by_cases h : n < 10
  · have cases10 : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
    rcases cases10 with h|h|h|h|h|h|h|h|h|h <;> subst n <;> decide
  · obtain ⟨j,hj⟩ : ∃ j : Nat, n = j+10 := ⟨n-10,by omega⟩
    subst n
    rw [show j+10-3=j+7 by omega, show j+10-6=j+4 by omega, show j+10-9=j+1 by omega]
    simp only [closed,numerator,show (j+9)/3 = j/3+3 by omega,
      show (j+6)/3 = j/3+2 by omega, show (j+3)/3 = j/3+1 by omega,residue,
      show (j+9)%3 = j%3 by omega, show (j+6)%3 = j%3 by omega, show (j+3)%3 = j%3 by omega]
    exact third_diff (residue j) (j/3)
end Spiral

namespace Spiral
open Dir Tail
set_option autoImplicit false
set_option maxHeartbeats 3000000
-- All cells omitted by the finite sum have zero winding.
theorem outside (r : Tail) (m N : Nat) (p : Cell) (h : 6*m+3 ≤ N)
    (out : p.i < -(N:Int) ∨ (N:Int) ≤ p.i ∨ p.j < -(N:Int) ∨ (N:Int) ≤ p.j) :
    (atOrigin r m (shift (centerY r m) p)).2 = 0 := by
  rw [original]
  have hc := cover r m p
  cases r <;> simp (disch := omega) only [core,arms,box_eq,hit] at hc <;>
    grind (splits := 50)

-- First %F, with the displayed denominators cleared.
theorem three_formulas (m e : Nat) :
    let j := 3*(m:Int)
    3 * seq e (3*m+1) = 16*(j+1)*(j+1)-24*(j+1)+11 ∧
    9 * seq e (3*m+2) = 28*(j+2)*(j+2)-82*(j+2)+70 ∧
    3 * seq e (3*m+3) = 16*(j+3)*(j+3)-56*(j+3)+48 := by
  simp only [seq_closed,closed,residue,show (3*m)%3=0 by omega,
    show (3*m+1)%3=1 by omega,show (3*m+2)%3=2 by omega,
    show (3*m)/3=m by omega,show (3*m+1)/3=m by omega,show (3*m+2)/3=m by omega,
    polynomial]
  grind
end Spiral
