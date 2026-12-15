-- A402918 R2. A finite sum, stable for *every* sufficiently large square.
import Cover
namespace Spiral
open Tail
set_option autoImplicit false
set_option maxHeartbeats 3000000

def sum (s : Int) (g : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum s g n + g (s+n)

theorem addSum (s : Int) (n : Nat) (g h : Int → Int) :
    sum s (fun i => g i + h i) n = sum s g n + sum s h n := by
  induction n <;> simp only [sum] <;> omega
theorem subSum (s : Int) (n : Nat) (g h : Int → Int) :
    sum s (fun i => g i - h i) n = sum s g n - sum s h n := by
  induction n <;> simp only [sum] <;> omega

theorem stepSum (s x w : Int) (n : Nat) (lo : s ≤ x) :
    sum s (fun i => if i < x then w else 0) n =
      (if s+n ≤ x then (n:Int) else x-s)*w := by
  induction n with
  | zero => simp [sum,lo]
  | succ n ih =>
    rw [sum,ih]
    by_cases h : s+n < x
    · rw [if_pos h, if_pos (show s+n ≤ x by omega), if_pos (by omega)]
      simp [Int.add_mul]
    · rw [if_neg h, if_neg (show ¬ (s+((n+1:Nat):Int) ≤ x) by omega)]
      have h' : (if s+n ≤ x then (n:Int) else x-s) = x-s := by split <;> omega
      rw [h',Int.add_zero]

def mass (N : Nat) (g : Cell → Int) : Int :=
  sum (-(N:Int)) (fun i => sum (-(N:Int)) (fun j => g ⟨i,j⟩) (2*N)) (2*N)

theorem mass_add (N : Nat) (g h : Cell → Int) :
    mass N (fun p => g p + h p) = mass N g + mass N h := by
  simp only [mass,addSum]
theorem mass_sub (N : Nat) (g h : Cell → Int) :
    mass N (fun p => g p - h p) = mass N g - mass N h := by
  simp only [mass,subSum]

theorem mass_U (N : Nat) (x y : Int)
    (hx : -(N:Int) ≤ x ∧ x ≤ N) (hy : -(N:Int) ≤ y ∧ y ≤ N) :
    mass N (fun p => U p x y) = (x+N)*(y+N) := by
  have line (i : Int) :
      sum (-(N:Int)) (fun j => U ⟨i,j⟩ x y) (2*N) = if i<x then y+N else 0 := by
    have hv (j : Int) : U ⟨i,j⟩ x y = if j < y then (if i<x then 1 else 0) else 0 := by
      unfold U
      simp only
      grind
    simp only [hv]
    rw [stepSum _ y _ _ hy.1]
    split <;> split <;> simp <;> omega
  simp only [mass,line]
  rw [stepSum _ x _ _ hx.1]
  congr 1
  split <;> omega

theorem mass_box (N : Nat) (a b c d : Int)
    (ha : -(N:Int) ≤ a ∧ a ≤ N) (hb : -(N:Int) ≤ b ∧ b ≤ N)
    (hc : -(N:Int) ≤ c ∧ c ≤ N) (hd : -(N:Int) ≤ d ∧ d ≤ N) :
    mass N (fun p => box p a b c d) = (b-a)*(d-c) := by
  simp (disch := omega) only [box,mass_add,mass_sub,mass_U]
  grind

def polynomial (r : Tail) (m : Nat) : Int :=
  let u := (m:Int)
  match r with
  | one => 48*u*u+8*u+1
  | two => 28*u*u+10*u+2
  | three => 48*u*u+40*u+8

theorem all_windows (r : Tail) (m N : Nat) (h : 6*m+3 ≤ N) :
    mass N (fun p => hit (wind r m p)) = polynomial r m := by
  simp only [cover]
  cases r <;> simp (disch := omega) only [core,arms,mass_add,mass_box,polynomial] <;> grind

def area (r : Tail) (m : Nat) : Int := mass (6*m+3) (fun p => hit (wind r m p))
theorem all_areas (r : Tail) (m : Nat) : area r m = polynomial r m :=
  all_windows r m _ (by omega)
end Spiral
