import Wiring26d
/- KT84 01-27. Geometric word with first insertion at the cut. -/
namespace KT84.Splice27
open KamuiKnot.Sphere KamuiKnot.Sphere.LabelRotation KT84.Ports19
open KT84.Map23 KT84.Register25 KT84.Wiring26 KT84.Reject16
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def add (d : Diagram) (g : Nat) (p h r : Bool) : Diagram :=
  let a := (tiny p h r).visits.map (remap (fun k => d.cw.length+k))
  ⟨a.take 2 ++ (d.visits.take g ++ (a.drop 2 ++ d.visits.drop g)),d.cw ++ [!h,h]⟩

theorem outside {d : Diagram} {g : Nat} (short : g<d.visits.length) (p h r : Bool) :
    Register d (add d g p h r) (shift g) id := by
  let a := (tiny p h r).visits.map (remap (fun k => d.cw.length+k))
  have la : (a.take 2).length=2 := rfl
  have lb : (a.drop 2).length=2 := rfl
  have lc : (d.visits.take g).length=g := by simp [Nat.min_eq_left (Nat.le_of_lt short)]
  constructor
  · intro i v hit
    change (a.take 2 ++ (d.visits.take g ++ (a.drop 2 ++ d.visits.drop g)))[shift g i]? = some v
    rw [List.getElem?_append_right (by rw [la]; unfold shift; split <;> omega),la]
    unfold shift
    split
    next head =>
      rw [show i+2-2=i by omega,List.getElem?_append_left (by omega),List.getElem?_take_of_lt head]
      exact hit
    next tail =>
      rw [List.getElem?_append_right (by omega),lc,List.getElem?_append_right (by omega),lb]
      rw [show i+4-2-g-2=i-g by omega]
      have hx := @List.getElem?_append_right _ (d.visits.take g) (d.visits.drop g) i (by omega)
      rw [lc,List.take_append_drop] at hx
      exact hx.symm.trans hit
  · intro i v b _ hit
    have cap := (List.getElem?_eq_some_iff.mp hit).choose
    change (d.cw ++ [!h,h])[v.label-1]? = some b
    rw [List.getElem?_append_left cap,hit]

theorem inside {d : Diagram} {g : Nat} (short : g<d.visits.length) (p h r : Bool) :
    Register (tiny p h r) (add d g p h r) (fresh g) (fun k => d.cw.length+k) := by
  let a := (tiny p h r).visits.map (remap (fun k => d.cw.length+k))
  have la : (a.take 2).length=2 := rfl
  have lb : (a.drop 2).length=2 := rfl
  have lc : (d.visits.take g).length=g := by simp [Nat.min_eq_left (Nat.le_of_lt short)]
  constructor
  · intro i v hit
    have cap := (List.getElem?_eq_some_iff.mp hit).choose
    have ci : i<4 := cap
    have res : a[i]? = some (remap (fun k => d.cw.length+k) v) := by simp [a,hit]
    change (a.take 2 ++ (d.visits.take g ++ (a.drop 2 ++ d.visits.drop g)))[fresh g i]? = _
    unfold fresh
    split
    next head =>
      rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt head]
      exact res
    next tail =>
      rw [List.getElem?_append_right (by omega),la,List.getElem?_append_right (by omega),lc,
        List.getElem?_append_left (by omega),show i+g-2-g=i-2 by omega]
      have hx := @List.getElem?_append_right _ (a.take 2) (a.drop 2) i (by omega)
      rw [la,List.take_append_drop] at hx
      exact hx.symm.trans res
  · intro i v b hit cw
    have bound := Inventory.certified (tiny_ok p h r) v (List.mem_of_getElem? hit)
    change (d.cw ++ [!h,h])[d.cw.length+v.label-1]? = some b
    rw [List.getElem?_append_right (by omega),show d.cw.length+v.label-1-d.cw.length=v.label-1 by omega]
    exact cw

theorem reject {d : Diagram} {g : Nat} {p h r : Bool} {s : FaceTable}
    (low : check d s = true) (short : g<d.visits.length)
    (no : ¬ (decide (g=0) && r) = true)
    (split : ∀ w ∈ s, B d.visits.length g (u p h r (decide (g=0))) ∈ w →
                     B d.visits.length g (v p h r (decide (g=0))) ∉ w)
    (t : FaceTable) : check (add d g p h r) t ≠ true := by
  intro hi
  have L : (add d g p h r).visits.length=d.visits.length+4 := by
    simp [add,tiny];omega
  have H : (add d g p h r).cw.length=d.cw.length+2 := by simp [add]
  have wires := link low (check_sound _ _ hi).1 rfl L short (outside short p h r) (inside short p h r)
  obtain ⟨lo,cy⟩ := check_sound _ _ low
  have bound : s.length ≤ (add d g p h r).cw.length := by
    rw [H]
    by_cases z : d.cw.length=0
    · simp [incidenceOK,z] at lo
      simp [lo.2]
    simp [incidenceOK,z] at lo
    exact Nat.le_of_eq lo.1.1.2
  exact KT84.Deficit21.deficit (KT84.Insertion22.cut wires cy no split) bound (by omega) hi
#print axioms outside
#print axioms inside
#print axioms reject
end KT84.Splice27
