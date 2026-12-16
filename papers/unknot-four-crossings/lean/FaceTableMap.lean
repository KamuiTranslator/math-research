import LocalInventory

namespace KT84.FaceTableMap
open KamuiKnot.Sphere KamuiKnot.Sphere.Inventory KT84.LocalInventory

theorem atMost {g : Diagram} (v : Occurs g) (k : Nat) (s : Bool) :
    segOccurrences (segVisitMatches k s) g.visits ≤ 1 := by
  by_cases positive : 0 < segOccurrences (segVisitMatches k s) g.visits
  · obtain ⟨i,hit⟩ := LabelRotation.hits_witness positive
    exact Nat.le_of_eq (v.once _ (List.mem_of_getElem? hit) s)
  · omega

theorem limit {g : Diagram} (v : Occurs g) (k : Nat) : segOccurrences (inRange k) g.visits ≤ 2*k := by
  induction k with
  | zero =>
    have no := zero_hits (w:=g.visits) (f:=inRange 0) (fun a _ => by simp [inRange]; omega)
    omega
  | succ k ih =>
    rw [partition]
    have up := atMost v (k+1) true
    have dn := atMost v (k+1) false
    omega

theorem full {α : Type} {w : List α} {f : α → Bool} (all : ∀ x ∈ w, f x=true) :
    segOccurrences f w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [segOccurrences,all a (by simp),ih (fun x hx => all x (List.mem_cons_of_mem a hx))] <;> omega

/-- No missing crossing can be concealed once every visited label has
    multiplicity two and the full 2n signed positions lie in 1..n. -/
theorem allLabels {g : Diagram} (v : Occurs g) (size : g.visits.length=2*g.cw.length) :
    Counts g.visits g.cw.length := by
  have filled := full (w:=g.visits) (f:=inRange g.cw.length) (fun x hx => decide_eq_true (v.labels x hx))
  have descend (k : Nat) (eq : segOccurrences (inRange k) g.visits=2*k) : Counts g.visits k := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      rw [partition] at eq
      have old := limit v k
      have up := atMost v (k+1) true
      have dn := atMost v (k+1) false
      have low : segOccurrences (inRange k) g.visits = 2*k := by omega
      intro i inside
      by_cases last : i=k
      · subst i; constructor <;> omega
      · exact ih low i (by omega)
  exact descend _ (filled.trans size)

theorem walk {f g : Nat → Option Nat} {T : Nat → Nat}
    (carry : ∀ i j, f i=some j → g (T i)=some (T j)) (a c : Nat) (w : List Nat)
    (h : checkWalk f a c w = true) : checkWalk g (T a) (T c) (w.map T)=true := by
  induction w generalizing c with
  | nil =>
    have edge : f c=some a := by simpa [checkWalk] using h
    simp [checkWalk,carry c a edge]
  | cons x w ih =>
    by_cases edge : f c=some x
    · have tail : checkWalk f a x w=true := by simpa [checkWalk,edge] using h
      simp [checkWalk,carry c x edge,ih x tail]
    · simp [checkWalk,edge] at h

theorem faces {f g : Nat → Option Nat} {T : Nat → Nat}
    (carry : ∀ i j, f i=some j → g (T i)=some (T j)) (t : FaceTable)
    (ok : checkFaces f t=true) : checkFaces g (t.map (List.map T))=true := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | nil => simp [checkFaces] at ok
    | cons a w =>
      by_cases valid : checkWalk f a a w=true
      · have tail : checkFaces f t=true := by simpa [checkFaces,valid] using ok
        simp [checkFaces,walk carry a a w valid,ih tail]
      · simp [checkFaces,valid] at ok

def flat (t : FaceTable) : List Nat := t.foldr (fun f r => f++r) []
theorem flat_map (T : Nat → Nat) (t : FaceTable) : flat (t.map (List.map T))=(flat t).map T := by
  induction t with
  | nil => rfl
  | cons a t ih => simp only [flat,List.map_cons,List.foldr_cons,List.map_append] at ih ⊢; rw [ih]

theorem count_map (T : Nat → Nat) (inject : ∀ a b, T a=T b → a=b) (w : List Nat) (x : Nat) :
    segOccurrences (fun p => p==T x) (w.map T) = segOccurrences (fun p => p==x) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases eq : a=x
    · subst a; simp [segOccurrences,ih]
    · have ne : T a ≠ T x := fun same => eq (inject _ _ same)
      simp [segOccurrences,ne,eq,ih]

#print axioms allLabels
#print axioms faces
#print axioms flat_map
#print axioms count_map
end KT84.FaceTableMap
