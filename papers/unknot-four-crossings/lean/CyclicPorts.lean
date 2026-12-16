import Offsets
import Ports

namespace KT84.CyclicPorts
open H7.Raw KT84.Kernel KT84.Offsets KT84.Ports

def T (l r p : Nat) := 2*shift l r (p/2)+p%2
theorem half (l r p : Nat) : T l r p / 2 = shift l r (p/2) := by unfold T; omega
theorem bit (l r p : Nat) : T l r p % 2 = p%2 := by unfold T; omega
theorem bounded {l r p : Nat} (hp : p < 2*(l+r)) : T l r p < 2*(l+r) := by
  have fine : p/2 < l+r := by omega
  have moved := bound fine
  unfold T
  omega

theorem adjacent_visits {n p : Nat} (hp : p<2*n) :
    adjacent (2*n) p =
      if p%2=1 then 2*next n (p/2) else 2*prev n (p/2)+1 := by
  unfold adjacent next prev
  repeat' split
  all_goals omega

theorem edge_visits {n p : Nat} (hp : p<2*n) :
    edgeAt n p = if p%2=1 then p/2 else prev n (p/2) := by
  rw [edge_formula hp]
  unfold edgeIndex prev
  repeat' split
  all_goals omega

theorem carry_mate {d e : Diagram} {l r p : Nat}
    (len : d.visits.length=l+r) (len' : e.visits.length=l+r) (hp : p<2*d.visits.length) :
    KT84.Reverse.J e (T l r p) = T l r (KT84.Reverse.J d p) := by
  have cap : p < 2*(l+r) := len ▸ hp
  have inside : p/2 < l+r := by omega
  let P : Port d := ⟨p,hp⟩
  let Q : Port e := ⟨T l r p,len'.symm ▸ bounded cap⟩
  rw [j_formula Q,j_formula P]
  change adjacent (2*e.visits.length) (T l r p) = T l r (adjacent (2*d.visits.length) p)
  rw [len,len',adjacent_visits (bounded cap),adjacent_visits cap,half,bit]
  by_cases odd : p%2=1
  · rw [if_pos odd,if_pos odd,← shift_next inside]
    unfold T
    simp
  · rw [if_neg odd,if_neg odd,← shift_prev inside]
    unfold T
    have val (k : Nat) : (2*k+1)/2=k := by omega
    have parity (k : Nat) : (2*k+1)%2=1 := by omega
    simp only [val,parity]

theorem carry_edge {n l r p : Nat} (len : n=l+r) (cap : p<2*n) :
    edgeAt n (T l r p) = shift l r (edgeAt n p) := by
  subst n
  have inside : p/2<l+r := by omega
  rw [edge_visits (bounded cap),edge_visits cap,half,bit]
  by_cases odd : p%2=1
  · simp [odd]
  · simp [odd,shift_prev inside]

theorem after_next {d : Diagram} {i : Nat} (h : i<d.visits.length) : after d i = next d.visits.length i := by
  by_cases last : i+1=d.visits.length
  · simp [after,next,last]
  · have smaller : i+1 < d.visits.length := by omega
    simp [after,next,last,Nat.mod_eq_of_lt smaller]

theorem carry_after {d e : Diagram} {l r i : Nat}
    (len : d.visits.length=l+r) (len' : e.visits.length=l+r) (h : i<d.visits.length) :
    after e (shift l r i) = shift l r (after d i) := by
  have ix : i<l+r := len ▸ h
  rw [after_next (len'.symm ▸ bound ix),after_next h,len,len',shift_next ix]

theorem carry_swap {d e : Diagram} {l r a : Nat}
    (len : d.visits.length=l+r) (len' : e.visits.length=l+r) (ha : a<d.visits.length) (i : Nat) :
    exch e (shift l r a) (shift l r i) = shift l r (exch d a i) := by
  have iff (x y : Nat) : shift l r x = shift l r y ↔ x=y := ⟨injective l r x y,congrArg _⟩
  by_cases first : i=a
  · simp [exch,first,carry_after len len' ha]
  · by_cases last : i=after d a
    · have non : after d a ≠ a := fun he => first (last.trans he)
      simp [exch,carry_after len len' ha,iff,last,non]
    · simp [exch,carry_after len len' ha,iff,first,last]

#print axioms carry_mate
#print axioms carry_edge
#print axioms carry_after
#print axioms carry_swap
end KT84.CyclicPorts
