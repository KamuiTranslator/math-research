import Lean
import UndoSwap
import Ports

/- Give the simplifier identifiers for the actual fixed Segment constants.
   Aliases affect name resolution only. All proof terms refer to Segment. -/
open Lean Elab Command in
run_cmd do
  let segmentSphere := (((Name.num `_private.Segment 0).str "KamuiKnot").str "Sphere")
  for (a, n) in [(`segLookup,"lookup"),(`segRotate,"rotate"),(`segFindVisit,"findVisit"),
                 (`segOccurrences,"occurrences"),(`segVisitMatches,"visitMatches")] do
    let target := segmentSphere.str n
    unless (← getEnv).contains target do throwError "missing pinned constant {target}"
    modifyEnv fun env => addAlias env a target

namespace KamuiKnot.Sphere.LabelRotation
open KamuiKnot.Sphere

theorem occurrence_at {α : Type} {f : α → Bool} {w : List α} {i : Nat} {v : α}
    (hit : w[i]? = some v) (yes : f v = true) : 0 < segOccurrences f w := by
  induction w generalizing i with
  | nil => simp at hit
  | cons a w ih =>
    cases i with
    | zero =>
      have eq : a = v := Option.some.inj hit
      simp [segOccurrences,eq,yes] <;> omega
    | succ i =>
      have pos := ih (i := i) hit
      simp only [segOccurrences]
      split <;> omega

/-- With a unique occurrence the executable first match is forced to be
    the index identified by its label and over/under sign. -/
theorem unique_find {w : List Visit} {i k : Nat} {s : Bool} (start : Nat)
    (one : segOccurrences (segVisitMatches k s) w = 1)
    (hit : w[i]? = some ⟨k,s⟩) : segFindVisit k s w start = some (start+i) := by
  induction w generalizing i start with
  | nil => simp at hit
  | cons a w ih =>
    cases i with
    | zero =>
      have eq : a = ⟨k,s⟩ := Option.some.inj hit
      simp [segFindVisit,eq,segVisitMatches]
    | succ i =>
      have pos := occurrence_at (f := segVisitMatches k s) (i := i) (w := w) hit (by simp [segVisitMatches])
      have miss : segVisitMatches k s a = false := by
        cases h : segVisitMatches k s a with
        | false => rfl
        | true => simp [segOccurrences,h] at one; omega
      have one' : segOccurrences (segVisitMatches k s) w = 1 := by simpa [segOccurrences,miss] using one
      rw [segFindVisit]
      simp only [miss,Bool.false_eq_true,ite_false,ih (start := start+1) one' hit]
      congr 1
      omega

theorem inventory {g : Diagram} {t : FaceTable} (ok : incidenceOK g t = true) {k : Nat}
    (pos : 0<k) (limit : k ≤ g.cw.length) (s : Bool) :
    segOccurrences (segVisitMatches k s) g.visits = 1 := by
  have nonempty : g.cw.length ≠ 0 := by omega
  simp [incidenceOK,nonempty] at ok
  have hits := ok.1.1.1.2 (k-1) (by omega)
  have key : k-1+1=k := by omega
  rw [key] at hits
  cases s with
  | false => exact hits.2
  | true => exact hits.1

def dartMap (f : Nat → Nat) (p : Nat) := 2*f (p/2) + p%2

theorem even_dart (f : Nat → Nat) (i : Nat) : dartMap f (2*i) = 2*f i := by simp [dartMap]
theorem odd_dart (f : Nat → Nat) (i : Nat) : dartMap f (2*i+1) = 2*f i+1 := by
  have half : (2*i+1)/2 = i := by omega
  have bit : (2*i+1)%2 = 1 := by omega
  simp [dartMap,half,bit]

theorem dart_injective {f : Nat → Nat} (inject : ∀ a b, f a = f b → a=b)
    {p q : Nat} (eq : dartMap f p = dartMap f q) : p=q := by
  unfold dartMap at eq
  have h : f (p/2) = f (q/2) := by omega
  have hi := inject _ _ h
  omega

theorem rotate_carry (T : Nat → Nat) (inject : ∀ x y, T x = T y → x=y) (a b c d p : Nat) :
    segRotate (T a) (T b) (T c) (T d) (T p) = (segRotate a b c d p).map T := by
  have iff (x y : Nat) : T x = T y ↔ x=y := ⟨inject x y,congrArg T⟩
  simp only [segRotate,iff]
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl

def slot (o u : Nat) (hand : Bool) (p : Nat) :=
  if hand then segRotate (2*o) (2*u) (2*o+1) (2*u+1) p
  else segRotate (2*o) (2*u+1) (2*o+1) (2*u) p

theorem slot_carry (f : Nat → Nat) (inject : ∀ x y, f x=f y → x=y)
    (o u : Nat) (hand : Bool) (p : Nat) :
    slot (f o) (f u) hand (dartMap f p) = (slot o u hand p).map (dartMap f) := by
  have inj := fun a b (h : dartMap f a = dartMap f b) => dart_injective inject h
  cases hand
  · simpa only [slot,Bool.false_eq_true,ite_false,even_dart,odd_dart] using
      rotate_carry (dartMap f) inj (2*o) (2*u+1) (2*o+1) (2*u) p
  · simpa only [slot,ite_true,even_dart,odd_dart] using
      rotate_carry (dartMap f) inj (2*o) (2*u) (2*o+1) (2*u+1) p

/-- R applies a crossing rotation directly, before composition with J. -/
def R (g : Diagram) (p : Nat) : Option Nat := do
  let v ← g.visits[p/2]?
  let h ← g.cw[v.label-1]?
  let o ← segFindVisit v.label true g.visits 0
  let u ← segFindVisit v.label false g.visits 0
  slot o u h p

theorem read_R {g : Diagram} {t : FaceTable} {k o u p : Nat} {h s : Bool}
    (ok : incidenceOK g t = true) (pos : 0<k) (cap : k ≤ g.cw.length)
    (atP : g.visits[p/2]? = some ⟨k,s⟩) (cw : g.cw[k-1]? = some h)
    (over : g.visits[o]? = some ⟨k,true⟩) (under : g.visits[u]? = some ⟨k,false⟩) :
    R g p = slot o u h p := by
  have ov := unique_find 0 (inventory ok pos cap true) over
  have un := unique_find 0 (inventory ok pos cap false) under
  simp [R,atP,cw,ov,un]

/-- Local conjugacy between independently certified diagrams, with a
    possible relabel k → k'. The register observations identify the two
    unique over and under segOccurrences, not the result of the rotation. -/
theorem read_carry {g g' : Diagram} {t t' : FaceTable} {k k' o u p : Nat} {h s : Bool}
    (f : Nat → Nat) (inj : ∀ x y, f x=f y → x=y)
    (ok : incidenceOK g t = true) (ok' : incidenceOK g' t' = true)
    (kp : 0<k) (kc : k ≤ g.cw.length) (kp' : 0<k') (kc' : k' ≤ g'.cw.length)
    (atP : g.visits[p/2]? = some ⟨k,s⟩) (atP' : g'.visits[(dartMap f p)/2]? = some ⟨k',s⟩)
    (cw : g.cw[k-1]? = some h) (cw' : g'.cw[k'-1]? = some h)
    (over : g.visits[o]? = some ⟨k,true⟩) (under : g.visits[u]? = some ⟨k,false⟩)
    (over' : g'.visits[f o]? = some ⟨k',true⟩) (under' : g'.visits[f u]? = some ⟨k',false⟩) :
    R g' (dartMap f p) = (R g p).map (dartMap f) := by
  rw [read_R ok' kp' kc' atP' cw' over' under',read_R ok kp kc atP cw over under]
  exact slot_carry f inj _ _ _ _

end KamuiKnot.Sphere.LabelRotation

namespace KamuiKnot.Sphere.Inventory
open KamuiKnot.Sphere

def inRange (n : Nat) (a : Visit) := decide (0 < a.label ∧ a.label ≤ n)
def Counts (w : List Visit) (n : Nat) : Prop :=
  ∀ i, i<n → segOccurrences (segVisitMatches (i+1) true) w = 1 ∧
               segOccurrences (segVisitMatches (i+1) false) w = 1

theorem indicator (a : Visit) (n : Nat) :
    (if inRange (n+1) a then 1 else 0 : Nat) =
    (if inRange n a then 1 else 0) + (if segVisitMatches (n+1) true a then 1 else 0) +
    (if segVisitMatches (n+1) false a then 1 else 0) := by
  by_cases eq : a.label=n+1
  · have pos : 0<a.label := by omega
    have lo : ¬a.label≤n := by omega
    cases o : a.over <;> simp [inRange,segVisitMatches,pos,lo,eq,o]
  · by_cases cap : a.label≤n
    · have cap' : a.label≤n+1 := by omega
      simp [inRange,segVisitMatches,eq,cap,cap']
    · have cap' : ¬a.label≤n+1 := by omega
      simp [inRange,segVisitMatches,eq,cap,cap']

theorem partition (w : List Visit) (n : Nat) :
    segOccurrences (inRange (n+1)) w = segOccurrences (inRange n) w +
      segOccurrences (segVisitMatches (n+1) true) w + segOccurrences (segVisitMatches (n+1) false) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have term := indicator a n
    simp only [segOccurrences,ih]
    omega

theorem total (w : List Visit) (n : Nat) (h : Counts w n) : segOccurrences (inRange n) w = 2*n := by
  induction n with
  | zero =>
    induction w with
    | nil => rfl
    | cons a w ih =>
      have no : inRange 0 a = false := by simp [inRange] <;> omega
      simp [segOccurrences,no,ih (fun _ hk => (Nat.not_lt_zero _ hk).elim)]
  | succ n ih =>
    have prev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨up,dn⟩ := h n (Nat.lt_succ_self _)
    rw [partition,prev,up,dn]
    omega

theorem count_bound {α : Type} (f : α → Bool) (w : List α) : segOccurrences f w ≤ w.length := by
  induction w with
  | nil => simp [segOccurrences]
  | cons a w ih => simp only [segOccurrences,List.length_cons]; split <;> omega

theorem all_of_count {α : Type} {f : α → Bool} {w : List α} (eq : segOccurrences f w = w.length) :
    ∀ x ∈ w, f x = true := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have bd := count_bound f w
    simp only [segOccurrences,List.length_cons] at eq
    cases z : f a with
    | false => simp only [z,Bool.false_eq_true,ite_false,Nat.zero_add] at eq; omega
    | true =>
      simp only [z,ite_true] at eq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | tail
      · exact z
      · exact ih (by omega) _ tail

theorem certified {g : Diagram} {faces : FaceTable} (v : incidenceOK g faces = true) :
    ∀ a ∈ g.visits, 0 < a.label ∧ a.label ≤ g.cw.length := by
  by_cases empty : g.cw.length=0
  · simp [incidenceOK,empty] at v
    have none : g.visits = [] := v.1
    simp [none]
  · simp [incidenceOK,empty] at v
    have length : g.visits.length = 2*g.cw.length := v.1.1.1.1
    have counts : Counts g.visits g.cw.length := v.1.1.1.2
    have all := all_of_count ((total _ _ counts).trans length.symm)
    intro a ha
    exact of_decide_eq_true (all a ha)

end KamuiKnot.Sphere.Inventory

namespace KT84.Inventory
open H7.Raw KT84.Surface
theorem labels {d : Diagram} (v : Valid d) :
    ∀ z ∈ d.visits, 0 < z.natAbs ∧ z.natAbs ≤ crossings d := by
  obtain ⟨_,t,ok⟩ := v
  have every := KamuiKnot.Sphere.Inventory.certified (KamuiKnot.Sphere.check_sound _ _ ok).1
  intro z hz
  have mem : ⟨z.natAbs,decide (0 < z)⟩ ∈ (diagram d).visits :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  simpa [diagram,crossings] using every _ mem

end KT84.Inventory

namespace KamuiKnot.Sphere.LabelRotation
theorem hits_witness {w : List Visit} {k : Nat} {s : Bool}
    (h : 0 < segOccurrences (segVisitMatches k s) w) : ∃ i : Nat, w[i]? = some (⟨k,s⟩ : Visit) := by
  induction w with
  | nil => simp [segOccurrences] at h
  | cons a w ih =>
    cases z : segVisitMatches k s a with
    | false =>
      have pos : 0 < segOccurrences (segVisitMatches k s) w := by simpa [segOccurrences,z] using h
      obtain ⟨i,atI⟩ := ih pos
      exact ⟨i+1,atI⟩
    | true =>
      have eq : a = ⟨k,s⟩ := by cases a; simp [segVisitMatches] at z; grind
      exact ⟨0,congrArg some eq⟩

def remap (f : Nat → Nat) (v : Visit) : Visit := ⟨f v.label,v.over⟩

structure Register (g e : Diagram) (pos name : Nat → Nat) : Prop where
  atIndex : ∀ (i : Nat) (v : Visit), g.visits[i]? = some v → e.visits[pos i]? = some (remap name v)
  sameHand : ∀ (i : Nat) (v : Visit) (h : Bool), g.visits[i]? = some v → g.cw[v.label-1]? = some h →
    e.cw[name v.label-1]? = some h

theorem conjugate {g e : Diagram} {t u : FaceTable} {pos name : Nat → Nat}
    (old : incidenceOK g t = true) (new : incidenceOK e u = true)
    (positions : ∀ i j, pos i=pos j → i=j) (reg : Register g e pos name)
    {p : Nat} (cap : p < 2*g.visits.length) :
    R e (dartMap pos p) = (R g p).map (dartMap pos) := by
  have idx : p/2 < g.visits.length := by omega
  let v := g.visits[p/2]'idx
  have here : g.visits[p/2]? = some v := List.getElem?_eq_getElem idx
  have there := reg.atIndex _ _ here
  have size := Inventory.certified old _ (List.mem_of_getElem? here)
  have size' := Inventory.certified new _ (List.mem_of_getElem? there)
  have half : dartMap pos p / 2 = pos (p/2) := by unfold dartMap; omega
  have cwidx : v.label-1 < g.cw.length := by omega
  have cw : g.cw[v.label-1]? = some g.cw[v.label-1] := List.getElem?_eq_getElem cwidx
  have cw' := reg.sameHand _ _ _ here cw
  have up := inventory old size.1 size.2 true
  have dn := inventory old size.1 size.2 false
  obtain ⟨o,atO⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label true) g.visits)
  obtain ⟨u',atU⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label false) g.visits)
  exact read_carry (p := p) (k := v.label) (k' := name v.label) pos positions old new size.1 size.2 size'.1 size'.2 here
    (by rw [half]; exact there) cw cw' atO atU (reg.atIndex _ _ atO) (reg.atIndex _ _ atU)

def opposite (p : Nat) := 2*(p/2)+(1-p%2)
theorem slot_opposite {o u : Nat} (different : o ≠ u) (h : Bool) (p : Nat) :
    slot o u h (opposite p) = (slot o u h p).map opposite := by
  have e (i : Nat) : opposite (2*i) = 2*i+1 := by unfold opposite; omega
  have b (i : Nat) : opposite (2*i+1) = 2*i := by unfold opposite; omega
  have twice (i : Nat) : opposite (opposite i) = i := by unfold opposite; omega
  have facts (i : Nat) : (opposite p = 2*i ↔ p = 2*i+1) ∧
      (opposite p = 2*i+1 ↔ p = 2*i) := by
    constructor <;> constructor <;> intro eq
    · rw [← twice p,eq,e]
    · rw [eq,b]
    · rw [← twice p,eq,b]
    · rw [eq,e]
  cases h <;> simp only [slot,Bool.false_eq_true,ite_false,ite_true,segRotate,
    (facts o).1,(facts o).2,(facts u).1,(facts u).2] <;>
    (repeat' split) <;> simp_all [e,b] <;> omega

theorem commute_E {g : Diagram} {t : FaceTable} (ok : incidenceOK g t = true)
    {p : Nat} (cap : p < 2*g.visits.length) :
    R g (opposite p) = (R g p).map opposite := by
  have idx : p/2 < g.visits.length := by omega
  let v := g.visits[p/2]'idx
  have here : g.visits[p/2]? = some v := List.getElem?_eq_getElem idx
  have size := Inventory.certified ok _ (List.mem_of_getElem? here)
  have cwidx : v.label-1 < g.cw.length := by omega
  have cw : g.cw[v.label-1]? = some g.cw[v.label-1] := List.getElem?_eq_getElem cwidx
  have up := inventory ok size.1 size.2 true
  have dn := inventory ok size.1 size.2 false
  obtain ⟨o,atO⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label true) g.visits)
  obtain ⟨u,atU⟩ := hits_witness (by omega : 0 < segOccurrences (segVisitMatches v.label false) g.visits)
  have different : o ≠ u := by
    intro eq
    subst u
    rw [atO] at atU
    exact Bool.noConfusion (congrArg Visit.over (Option.some.inj atU))
  have same : opposite p / 2 = p/2 := by unfold opposite; omega
  have hereE : g.visits[opposite p / 2]? = some v := by rw [same]; exact here
  rw [read_R (p := opposite p) ok size.1 size.2 hereE cw atO atU,
    read_R (p := p) ok size.1 size.2 here cw atO atU]
  exact slot_opposite different _ _

end KamuiKnot.Sphere.LabelRotation

namespace KT84.SwapRotation
open H7.Raw KT84.Kernel KT84.Surface KT84.UndoSwap
open KamuiKnot.Sphere.LabelRotation

theorem register {d : Diagram} {a b c : Nat} (ha : a < d.visits.length)
    (hb : b < d.visits.length) (hc : c < d.visits.length) (free : (six d a b c).Nodup) :
    Register (diagram d) (diagram (flip3 d a b c)) (σ d a b c) id := by
  constructor
  · intro i v hit
    have h : i < d.visits.length := by
      by_cases bound : i < d.visits.length
      · exact bound
      · have small : (diagram d).visits.length ≤ i := by simp [diagram]; omega
        rw [List.getElem?_eq_none small] at hit
        contradiction
    have jx : σ d a b c i < d.visits.length := switch_bounded ha (switch_bounded hb (switch_bounded hc h))
    have je : σ d a b c i < (flip3 d a b c).visits.length := by simpa [flip3] using jx
    have atJ := read_flip d a b c (σ d a b c i) jx
    rw [swap_twice d a b c i free] at atJ
    have raw : (flip3 d a b c).visits[σ d a b c i]? = d.visits[i]? := by
      rw [List.getElem?_eq_getElem je,List.getElem?_eq_getElem h]
      apply congrArg some
      simpa only [KT84.Kernel.get,List.getElem?_eq_getElem je,List.getElem?_eq_getElem h,
        Option.getD_some] using atJ
    simp only [diagram,List.getElem?_map] at hit ⊢
    rw [raw]
    exact hit
  · intro i v h hit hand
    exact hand

theorem flip_conjugate {d : Diagram} {a b c : Nat} (vd : Valid d) (ve : Valid (flip3 d a b c))
    (ha : a < d.visits.length) (hb : b < d.visits.length) (hc : c < d.visits.length)
    (free : (six d a b c).Nodup) (p : Nat) (cap : p < 2*d.visits.length) :
    R (diagram (flip3 d a b c)) (dartMap (σ d a b c) p) =
      (R (diagram d) p).map (dartMap (σ d a b c)) := by
  obtain ⟨_,t,tok⟩ := vd
  obtain ⟨_,u,uok⟩ := ve
  have inj (i j : Nat) (h : σ d a b c i = σ d a b c j) : i=j :=
    (swap_twice d a b c i free).symm.trans ((congrArg (σ d a b c) h).trans (swap_twice d a b c j free))
  exact conjugate (KamuiKnot.Sphere.check_sound _ _ tok).1 (KamuiKnot.Sphere.check_sound _ _ uok).1
    inj (register ha hb hc free) (by simpa [diagram] using cap)

end KT84.SwapRotation

namespace KamuiKnot.Sphere.LabelRotation
theorem lookup_index {α : Type} (l : List α) (i : Nat) : segLookup l i = l[i]? := by
  induction l generalizing i with
  | nil => simp [segLookup]
  | cons a l ih => cases i <;> simp [segLookup,ih]
end KamuiKnot.Sphere.LabelRotation

namespace KT84.InverseFamily
open H7.Raw H7.Raw.Local KT84.Surface KT84.Kernel KT84.Ports KT84.UndoSwap
open KamuiKnot.Sphere.LabelRotation (R dartMap opposite)

theorem face_rule (d : Diagram) (p : Nat) (cap : p < 2*d.visits.length) :
    KamuiKnot.Sphere.faceNext (diagram d) p = R (diagram d) (KT84.Reverse.J d p) := by
  have bound : ¬p ≥ 2*(diagram d).visits.length := by simpa [diagram] using Nat.not_le_of_gt cap
  unfold KamuiKnot.Sphere.faceNext
  simp only [ite_eq_right bound]
  simp only [R,
    KamuiKnot.Sphere.LabelRotation.lookup_index,KamuiKnot.Sphere.LabelRotation.slot,KT84.Reverse.J,
    diagram,List.length_map]


end KT84.InverseFamily
#print axioms KT84.SwapRotation.flip_conjugate
#print axioms KT84.InverseFamily.face_rule
