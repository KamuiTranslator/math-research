import Segment

namespace KT84.Offsets
open H7.Raw H7.Raw.Local

/-- Positions of l++r in r++l. The map stays the identity outside
    the word so that it is injective on all natural numbers. -/
def shift (a b i : Nat) :=
  if i < a then i+b else if i < a+b then i-a else i

theorem unshift (a b i : Nat) : shift b a (shift a b i) = i := by
  unfold shift
  repeat' split
  all_goals omega

theorem injective (a b i j : Nat) (eq : shift a b i = shift a b j) : i=j :=
  (unshift a b i).symm.trans ((congrArg (shift b a) eq).trans (unshift a b j))

theorem bound {a b i : Nat} (h : i<a+b) : shift a b i<a+b := by
  unfold shift
  repeat' split
  all_goals omega

private theorem read_left {α : Type} (l r : List α) (i : Nat) (h : i<l.length) :
    (l++r)[i]? = l[i]? := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using h)

private theorem read_right {α : Type} (l r : List α) (i : Nat) :
    (l++r)[l.length+i]? = r[i]? := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.getElem?_cons_succ] using ih

theorem at_cut {α : Type} (l r : List α) (i : Nat) :
    (r++l)[shift l.length r.length i]? = (l++r)[i]? := by
  by_cases left : i<l.length
  · rw [shift,ite_eq_left left,read_left l r i left,Nat.add_comm i r.length,read_right]
  · by_cases inside : i<l.length+r.length
    · have rt : i-l.length<r.length := by omega
      have er : l.length+(i-l.length)=i := by omega
      rw [shift,ite_eq_right left,ite_eq_left inside,read_left r l _ rt]
      exact (er ▸ read_right l r (i-l.length)).symm
    · have le : (l++r).length ≤ i := by simp only [List.length_append]; omega
      have re : (r++l).length ≤ i := by simp only [List.length_append]; omega
      simp [shift,left,inside,List.getElem?_eq_none le,List.getElem?_eq_none re]

def next (n i : Nat) := if i+1=n then 0 else i+1
def prev (n i : Nat) := if i=0 then n-1 else i-1

theorem shift_next {a b i : Nat} (h : i<a+b) :
    shift a b (next (a+b) i) = next (a+b) (shift a b i) := by
  unfold next shift
  repeat' split
  all_goals omega

theorem shift_prev {a b i : Nat} (h : i<a+b) :
    shift a b (prev (a+b) i) = prev (a+b) (shift a b i) := by
  unfold prev shift
  repeat' split
  all_goals omega

theorem visit_cut {d e : Diagram} {l r : Word} {f : Nat → Nat}
    (src : decode d = l++r) (dst : decode e = (r++l).map (renamed f)) (i : Nat) :
    (decode e)[shift l.length r.length i]? = ((decode d)[i]?).map (renamed f) := by
  rw [src,dst,List.getElem?_map,at_cut]

#print axioms unshift
#print axioms shift_next
#print axioms shift_prev
#print axioms visit_cut
end KT84.Offsets
