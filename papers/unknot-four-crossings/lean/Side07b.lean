import Slice06
/- KT84-FULL-R1-01. Fixed-representative forward triangles, no orbit claim. -/
namespace KT84.Side07
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Piece04 KT84.Slice06
open KT84.Kernel (seamHigh landing triangle output same_refl)
open KamuiKnot.Sphere (faceNext)
set_option maxHeartbeats 18000000
set_option maxRecDepth 40000

def atPort (d : Diagram) (ys : List Diagram) (p : Nat) : Bool :=
  let f := faceNext (diagram d)
  match f p with
  | none => true
  | some q =>
    match f q with
    | none => true
    | some r => if triangle d p q r then decide (output d p q r ∈ ys) else true

def scan (d : Diagram) (ys : List Diagram) : Bool :=
  (List.range (2*(diagram d).visits.length)).all (atPort d ys)

private theorem takeLeft {a b : Bool} (h : (a && b) = true) : a = true := by
  have pair : a = true ∧ b = true := by simpa only [Bool.and_eq_true] using h
  exact pair.1

theorem sound {d : Diagram} {ys : List Diagram} (ok : scan d ys = true)
    {p q r : Nat} (h : triangle d p q r = true) : output d p q r ∈ ys := by
  have e : faceNext (diagram d) p = some q ∧ faceNext (diagram d) q = some r ∧
      faceNext (diagram d) r = some p := by
    exact of_decide_eq_true (takeLeft (takeLeft (takeLeft h)))
  have inrange : p < 2*(diagram d).visits.length := by
    apply Nat.lt_of_not_ge
    intro bad
    have he := e.1
    simp [faceNext,bad] at he
  have got := List.all_eq_true.mp ok p (List.mem_range.mpr inrange)
  simpa only [atPort,e.1,e.2.1,h,ite_true,decide_eq_true_eq] using got

def topOK (rows : List Cell) (y : Diagram) : Prop :=
  Valid y ∧ crossings y = 87 ∧ ∃ a, relation.lower y a ∧ kept rows a

theorem store {k : Nat} {c : Cell} (mem : (k,c) ∈ records)
    (bound : 84 ≤ crossings c.val) : kept localRows c.val := by
  exact ⟨c.property,c,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(k,c),mem,rfl⟩),
    bound,same_refl _⟩

theorem k1 : kept localRows row1 :=
  store (k:=1) (c:=⟨row1,v_row1⟩) (by decide +kernel) (by decide +kernel)
theorem k354 : kept localRows row354 :=
  store (k:=354) (c:=⟨row354,v_row354⟩) (by decide +kernel) (by decide +kernel)
theorem k380 : kept localRows row380 :=
  store (k:=380) (c:=⟨row380,v_row380⟩) (by decide +kernel) (by decide +kernel)
theorem k1798 : kept localRows row1798 :=
  store (k:=1798) (c:=⟨row1798,v_row1798⟩) (by decide +kernel) (by decide +kernel)
theorem k116328 : kept localRows row116328 :=
  store (k:=116328) (c:=⟨row116328,v_row116328⟩) (by decide +kernel) (by decide +kernel)

theorem from_seam (p q r : Nat) (h : triangle seamHigh p q r = true) :
    topOK localRows (output seamHigh p q r) := by
  have ok : scan seamHigh [landing] = true := by decide +kernel
  have e := sound ok h
  rw [List.mem_singleton.mp e]
  exact ⟨v_landing,rfl,row1798,fold1798,k1798⟩

theorem from_landing (p q r : Nat) (h : triangle landing p q r = true) :
    topOK localRows (output landing p q r) := by
  have ok : scan landing [left87,seamHigh,right87] = true := by decide +kernel
  have e := sound ok h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e
  · rw [e]; exact ⟨v_left87,rfl,row380,drop380,k380⟩
  · rw [e]; exact ⟨v_seamHigh,rfl,row1,dropPair,k1⟩
  · rw [e]; exact ⟨v_right87,rfl,row116328,drop116328,k116328⟩

#print axioms sound
#print axioms from_seam
#print axioms from_landing
end KT84.Side07
