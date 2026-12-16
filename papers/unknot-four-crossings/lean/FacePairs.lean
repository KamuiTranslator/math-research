import Select30b

namespace KT84.FacePairs
open KamuiKnot.Sphere (FaceTable)
open KT84.Ports29 (lr15 prior col row)

/-- Decode a dart's old traversal gap, with the predecessor wrapping
    at the cut. Only the selected side of each gap is retained. -/
def slots (n : Nat) (w : List Nat) (right : Bool) :=
  w.filterMap (fun a =>
    if right then (if a%2=0 then some (a/2) else none)
    else if a%2=1 then some (if a/2+1=n then 0 else a/2+1) else none)

theorem has {n k : Nat} (w : List Nat) (b : Bool) (lt : k<n) (mem : lr15 n k b ∈ w) :
    k∈slots n w b := by
  refine List.mem_filterMap.mpr ⟨lr15 n k b,mem,?_⟩
  cases b with
  | true => simp [lr15]
  | false =>
    simp only [lr15,Bool.false_eq_true,ite_false,prior lt]
    repeat' split
    all_goals simp_all <;> omega

abbrev Eval := Nat → Nat → Bool → Bool → Bool → Bool

/-- For two distinct gaps, test pairs from the same face only. For a
    repeated gap the second pair must be reversed. -/
def perMask (t : FaceTable) (n : Nat) (eval : Eval) (p h r : Bool) : Bool :=
  ((!r) || (List.range n).all (fun i => eval i i p h r)) &&
  t.all (fun w => (slots n w ((p==h) != r)).all (fun i =>
    (slots n w (!(p==h))).all (fun j => !(decide (i<j ∧ j<n)) || eval i j p h r)))

def check (t : FaceTable) (n : Nat) (eval : Eval) : Bool :=
  [false,true].all (fun p => [false,true].all (fun h => [false,true].all (perMask t n eval p h)))

theorem covered {t : FaceTable} {n i j : Nat} {eval : Eval} {p h r : Bool}
    (haveAll : check t n eval=true) (le : i≤j) (bound : j<n)
    (possible : KT84.Select30.select t n i j p h r=true) : eval i j p h r=true := by
  have bit (b : Bool) : b∈[false,true] := by cases b <;> simp
  have pOK := List.all_eq_true.mp haveAll p (bit p)
  have hOK := List.all_eq_true.mp pOK h (bit h)
  have m := List.all_eq_true.mp hOK r (bit r)
  simp only [perMask,Bool.and_eq_true] at m
  by_cases same : i=j
  · subst j
    have rev : r=true := by simpa [KT84.Select30.select] using possible
    have keep : (List.range n).all (fun k => eval k k p h r)=true := by simpa [rev] using m.1
    exact List.all_eq_true.mp keep i (List.mem_range.mpr bound)
  · have someFace : t.any (KT84.Select30.On n i j p h r)=true := by simpa [KT84.Select30.select,same] using possible
    obtain ⟨w,hw,ok⟩ := List.any_eq_true.mp someFace
    simp [KT84.Select30.On,col,row,same] at ok
    have rowOK := List.all_eq_true.mp m.2 w hw
    have leftOK := List.all_eq_true.mp rowOK i (has w _ (by omega) ok.1)
    have done' := List.all_eq_true.mp leftOK j (has w _ bound ok.2)
    simpa [show i<j by omega,bound] using done'

/-- All valid sorted root II births use an entry of the sparse scan.
    The 111836 rejected root masks carry no separate receipt. -/
theorem root {high : KT84.Guarded.Cell} {eval : Eval} (ok : check KT84.Surface.faces84 168 eval=true)
    {i j : Nat} (le : i≤j) (lt : j<168) {p h r : Bool}
    (birth : H7.Raw.Local.View high.val (H7.Raw.Local.addII (H7.Raw.Local.decode H7.Raw.d84) 84 i (j-i) p h r)) :
    eval i j p h r=true := covered ok le lt (KT84.Select30.d84_all (high:=high) le lt birth)

#print axioms has
#print axioms covered
#print axioms root
end KT84.FacePairs
