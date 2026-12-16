import Explicit28b
namespace KT84.Ports29
open KT84.CyclicPorts KT84.Offsets KT84.Ports19
open KT84.Map23 (B)
open KamuiKnot.Sphere (FaceTable)
set_option maxHeartbeats 3000000

def lr15 (len k : Nat) (right : Bool) :=
  if right then 2*k else 2*((k+len-1)%len)+1

def col (n i j : Nat) (p h r : Bool) := lr15 n i (if i=j then false else (p==h) != r)
def row (n i j : Nat) (p h : Bool) := lr15 n j (if i=j then true else !(p==h))

theorem prior {n i : Nat} (lt : i<n) :
    (i+n-1)%n = if i=0 then n-1 else i-1 := by
  by_cases z : i=0
  · rw [ite_eq_left z,z,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_right z,show i+n-1=i-1+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem right {n i j : Nat} (le : i≤j) (lt : j<n) :
    T i (n-i) (lr15 n j true) = 2*(j-i) := by
  simp [lr15,T,shift]
  repeat' split
  all_goals omega
theorem left {n i j : Nat} (le : i≤j) (lt : j<n) :
    T i (n-i) (lr15 n j false) = if i=j then 2*n-1 else 2*(j-i)-1 := by
  simp only [lr15,Bool.false_eq_true,ite_false,prior lt,T,shift]
  repeat' split
  all_goals omega

theorem pair {n i j : Nat} (le : i≤j) (lt : j<n) (p h r : Bool) (no : ¬ (i=j ∧ r=true)) :
    T i (n-i) (col n i j p h r) = B n (j-i) (u p h r (decide (j-i=0))) ∧
    T i (n-i) (row n i j p h) = B n (j-i) (v p h r (decide (j-i=0))) := by
  have hi : i<n := by omega
  by_cases eq : i=j
  · subst j
    have nr : r=false := by cases r <;> simp_all
    simp [col,row,u,v,B,nr,left (Nat.le_refl i) hi,right (Nat.le_refl i) hi]
  have nz : j-i≠0 := by omega
  cases p <;> cases h <;> cases r <;>
    simp [col,row,u,v,B,nz,eq,left (Nat.le_refl i) hi,right (Nat.le_refl i) hi,
          left le lt,right le lt]
theorem rev {n i x : Nat} (w : List Nat) :
    T i (n-i) x ∈ w.map (T i (n-i)) → x ∈ w := by
  intro hit
  obtain ⟨y,hy,h⟩ := List.mem_map.mp hit
  have back := congrArg (T (n-i) i) h
  rw [KT84.SphereTransport.undoT,KT84.SphereTransport.undoT] at back
  exact back ▸ hy

theorem apart {n i j : Nat} (le : i≤j) (lt : j<n) {p h r : Bool} {s : FaceTable}
    (no : ¬ (i=j ∧ r=true))
    (separate : ∀ w ∈ s, col n i j p h r ∈ w → row n i j p h ∉ w) :
    ∀ w ∈ s.map (List.map (T i (n-i))),
      B n (j-i) (u p h r (decide (j-i=0))) ∈ w →
      B n (j-i) (v p h r (decide (j-i=0))) ∉ w := by
  intro w hw a b
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  have eq := pair le lt p h r no
  rw [← eq.1] at a
  rw [← eq.2] at b
  exact separate _ ht (rev _ a) (rev _ b)
#print axioms pair
#print axioms apart
end KT84.Ports29
