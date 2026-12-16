import KT84Actual_K72
import Representative
import InsertFace
import Input84

/- KT03 R15 K75b. ReadingPlanar is replaced by StepPlanar. Validity is
   carried from one actual reading to the next. StepPlanar itself is
   derived here from smaller obligations, one for each kind of step.
   Parts remains a hypothesis. No obligation is an axiom.

   Correction of K75: its Facing let the circle take both orders of the
   second pair. The order x y x y on the circle is not spherical, so
   LensValid of K75 was false and Parts of K75 had no proof. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded
open KT84.Equivalence (same_sym same_trans)
open KT84.Kernel (same_refl triangle output)
open KT84.Peel (labelsOK)
open KT84.CutMark (cut)
open KamuiKnot.Sphere (FaceTable checkFaces faceNext)

def StepPlanar : Prop :=
  ∀ P Q d e, Step P Q → Reads P d → Valid d → Reads Q e → Valid e

/-- Signs and label range of a reading. Nothing about the sphere. -/
structure Fit (d : Diagram) : Prop where
  signs : validSigns d = true
  labels : labelsOK d

/-! ## Obligations about pictures -/

def ReadingProper : Prop := ∀ P d, Generic P → Reads P d → Fit d

def OneLoop : Prop :=
  ∀ P Q d e, Generic P → Generic Q → One P Q → Reads P d → Reads Q e →
    Down e d ∧ crossings e = crossings d + 1

/-- The word of e is that of d with a lens inserted at two edges whose
    facing sides lie on one face of d. On the circle there is no face
    table entry to compare, and the two facing arcs run in opposite
    directions: the word is x y y x. KT84.InsertFace.sorted is the
    converse on other diagrams. -/
def Facing (d e : Diagram) : Prop :=
  (d.visits = [] ∧ ∃ p h, View e (addII [] 0 0 0 p h true)) ∨
  ∃ i j p h r, i ≤ j ∧ j < d.visits.length ∧
    View e (addII (decode d) (crossings d) i (j-i) p h r) ∧
    ∀ table, KamuiKnot.Sphere.check (diagram (cut d i)) table = true →
      KT84.InsertFace.Fits (cut d i) table (j-i) p h r

/-- The only obligation that needs an argument about the whole sphere. -/
def TwoFace : Prop :=
  ∀ P Q d e, Generic P → Generic Q → Two P Q → Reads P d → Valid d →
    Reads Q e → Facing d e

/-- The empty triangle of III is a face triangle, seen from either end. -/
def ThreeTurn : Prop :=
  ∀ P Q d e, Generic P → Generic Q → (Three P Q ∨ Three Q P) →
    Reads P d → Valid d → Reads Q e →
    ∃ a p q r, Valid a ∧ Same d a ∧ triangle a p q r = true ∧
      Same (output a p q r) e

/-! ## Obligations about words and face tables only -/

def DownValid : Prop := ∀ hi lo, Down hi lo → Valid hi → Fit lo → Valid lo
def LoopValid : Prop :=
  ∀ hi lo, Down hi lo → crossings hi = crossings lo + 1 → Valid lo → Fit hi → Valid hi
/-- The circle is not part of this obligation; see circle_valid. -/
def LensValid : Prop :=
  ∀ lo hi, lo.visits ≠ [] → Facing lo hi → Valid lo → Fit hi → Valid hi
def SlideValid : Prop :=
  ∀ a p q r, Valid a → triangle a p q r = true → Valid (output a p q r)

structure Parts : Prop where
  exist : ReadingExists
  size : ReadingSize
  unique : ReadingUnique
  proper : ReadingProper
  free : FreeSame
  one : OneLoop
  two : TwoDown
  face : TwoFace
  three : ThreeTurn
  down : DownValid
  loop : LoopValid
  lens : LensValid
  slide : SlideValid
  initial : InitialActual
  floor : WordBarrier

theorem valid_same {d e : Diagram} (v : Valid d) (s : Same d e) (f : Fit e) : Valid e :=
  KT84.Representative.valid v s f.signs f.labels

/-! ## A lens on the circle -/

def lensC (p h : Bool) : Diagram :=
  ⟨if p then [1,2,-2,-1] else [-1,-2,2,1],if h then [1,-1] else [-1,1]⟩

theorem lensC_valid (p h : Bool) : Valid (lensC p h) := by
  cases p <;> cases h
  · exact ⟨rfl,[[0,1,4,5],[2,6],[3],[7]],by decide +kernel⟩
  · exact ⟨rfl,[[0],[1,5],[2,7,6,3],[4]],by decide +kernel⟩
  · exact ⟨rfl,[[0],[1,5],[2,7,6,3],[4]],by decide +kernel⟩
  · exact ⟨rfl,[[0,1,4,5],[2,6],[3],[7]],by decide +kernel⟩

theorem lensC_word (p h : Bool) : decode (lensC p h) = addII [] 0 0 0 p h true := by
  cases p <;> cases h <;> decide +kernel

theorem lensC_size (p h : Bool) : crossings (lensC p h) = 2 := by
  cases p <;> cases h <;> rfl

theorem circle_valid {e : Diagram} (f : Fit e) {p h : Bool}
    (w : View e (addII [] 0 0 0 p h true)) : Valid e := by
  have l : (addII [] 0 0 0 p h true).length = 4 := addII_length [] 0 0 0 p h true
  have k := w.2
  have c := lensC_size p h
  have s : Same (lensC p h) e := by
    refine ⟨?_,by omega⟩
    rw [lensC_word]
    exact Orbit.sym w.1
  exact valid_same (lensC_valid p h) s f

theorem lens_all (ob : LensValid) {lo hi : Diagram} (f : Facing lo hi)
    (v : Valid lo) (g : Fit hi) : Valid hi := by
  by_cases z : lo.visits = []
  · rcases f with ⟨_,p,h,w⟩ | ⟨i,j,p,h,r,_,lt,_⟩
    · exact circle_valid g w
    · rw [z] at lt
      exact absurd lt (Nat.not_lt_zero j)
  · exact ob lo hi z f v g

/-! ## The case that K75 admitted by mistake -/

def twisted : Diagram := ⟨[1,2,-1,-2],[1,-1]⟩
def twistedFaces : FaceTable := [[0,2,4,7,5,3],[1,6]]

theorem twisted_word : View twisted (addII [] 0 0 0 true true false) := by
  have e : decode twisted = addII [] 0 0 0 true true false := by decide +kernel
  refine ⟨?_,rfl⟩
  rw [e]
  exact Orbit.refl _

theorem twisted_fit : Fit twisted := by
  refine ⟨rfl,?_⟩
  unfold labelsOK
  decide +kernel

theorem twisted_invalid : ¬Valid twisted := by
  rintro ⟨_,t,pass⟩
  have cycle : checkFaces (faceNext (diagram twisted)) twistedFaces = true := by
    decide +kernel
  have cover : (List.range (4*(diagram twisted).cw.length)).all
      (fun p => twistedFaces.flatten.contains p) = true := by decide +kernel
  apply KT84.Reject16.few (g := diagram twisted) (s := twistedFaces)
    (by decide +kernel) cycle _ (by decide +kernel) pass
  intro p hp
  simpa using List.all_eq_true.mp cover p hp

theorem twisted_excluded : ¬Facing ⟨[],[]⟩ twisted := by
  rintro (⟨_,p,h,w⟩ | ⟨i,j,p,h,r,_,lt,_⟩)
  · exact twisted_invalid (circle_valid twisted_fit w)
  · exact Nat.not_lt_zero j lt

theorem step_planar (pt : Parts) : StepPlanar := by
  intro P Q d e st rd vd re
  obtain ⟨gp,gq,m⟩ := st
  have fit : Fit e := pt.proper Q e gq re
  rcases m with m | m | m | m | m | m | m | m
  · obtain ⟨v,rv,t⟩ := pt.free P Q d gp gq m rd
    exact valid_same vd (same_trans t (pt.unique Q v e gq rv re)) fit
  · obtain ⟨v,rv,t⟩ := pt.free Q P e gq gp m re
    exact valid_same vd (same_sym (same_trans t (pt.unique P v d gp rv rd))) fit
  · have k := pt.one P Q d e gp gq m rd re
    exact pt.loop e d k.1 k.2 vd fit
  · have k := pt.one Q P e d gq gp m re rd
    exact pt.down d e k.1 vd fit
  · exact lens_all pt.lens (pt.face P Q d e gp gq m rd vd re) vd fit
  · exact pt.down d e (pt.two Q P e d gq gp m re rd) vd fit
  · obtain ⟨a,p,q,r,va,s,tr,u⟩ := pt.three P Q d e gp gq (Or.inl m) rd vd re
    exact valid_same (pt.slide a p q r va tr) u fit
  · obtain ⟨a,p,q,r,va,s,tr,u⟩ := pt.three P Q d e gp gq (Or.inr m) rd vd re
    exact valid_same (pt.slide a p q r va tr) u fit

/-- The actual reading y is kept valid as well as the carried word x. -/
def Rep (P : Knot) (x : Diagram) : Prop :=
  Generic P ∧ Valid x ∧ ∃ y, Reads P y ∧ Valid y ∧ Same y x

theorem rep_size (size : ReadingSize) {P : Knot} {x : Diagram} (h : Rep P x) :
    count P = crossings x := by
  obtain ⟨g,_,y,r,_,s⟩ := h
  exact (size P y g r).trans s.2

theorem third_left {x y e : Diagram} (s : Same y x) (vx : Valid x)
    (h : relation.third y e) : relation.third x e := by
  obtain ⟨_,ve,h⟩ := h
  refine ⟨vx,ve,?_⟩
  rcases h with ⟨a,p,q,r,va,t,tr,vo,u⟩ | ⟨a,p,q,r,va,t,tr,vo,u⟩
  · exact Or.inl ⟨a,p,q,r,va,same_trans (same_sym s) t,tr,vo,u⟩
  · exact Or.inr ⟨a,p,q,r,va,t,tr,vo,same_trans u s⟩

theorem one_step (pt : Parts) (P Q : Knot) (x : Diagram) (st : Step P Q)
    (h : Rep P x) : ∃ y, Rep Q y ∧ (x = y ∨ relation.move x y) := by
  obtain ⟨gp,vx,y,ry,vy,s⟩ := h
  have gq : Generic Q := st.2.1
  obtain ⟨w,hw⟩ := pt.exist Q gq
  have vw : Valid w := step_planar pt P Q y w st ry vy hw
  have good : Rep Q w := ⟨gq,vw,w,hw,vw,same_refl w⟩
  have stay : Same y w → ∃ y, Rep Q y ∧ (x = y ∨ relation.move x y) := by
    intro t
    exact ⟨x,⟨gq,vx,w,hw,vw,same_trans (same_sym t) s⟩,Or.inl rfl⟩
  have rise : Down w y → ∃ y, Rep Q y ∧ (x = y ∨ relation.move x y) := by
    intro t
    have m : Valid x ∧ Valid w ∧ Up x w :=
      ⟨vx,vw,up_orbit s (same_refl w) (H7.Raw.Local.undo t)⟩
    have mv : relation.move x w := Or.inl m
    exact ⟨w,good,Or.inr mv⟩
  have fall : Down y w → ∃ y, Rep Q y ∧ (x = y ∨ relation.move x y) := by
    intro t
    have m : Valid x ∧ Valid w ∧ Down x w :=
      ⟨vx,vw,down_orbit s (same_refl w) t⟩
    have mv : relation.move x w := Or.inr (Or.inl m)
    exact ⟨w,good,Or.inr mv⟩
  have side : (Three P Q ∨ Three Q P) →
      ∃ y, Rep Q y ∧ (x = y ∨ relation.move x y) := by
    intro t
    obtain ⟨a,p,q,r,va,k,tr,u⟩ := pt.three P Q y w gp gq t ry vy hw
    have third : relation.third y w :=
      ⟨vy,vw,Or.inl ⟨a,p,q,r,va,k,tr,pt.slide a p q r va tr,u⟩⟩
    have mv : relation.move x w := Or.inr (Or.inr (third_left s vx third))
    exact ⟨w,good,Or.inr mv⟩
  obtain ⟨_,_,e⟩ := st
  rcases e with e | e | e | e | e | e | e | e
  · obtain ⟨v,rv,t⟩ := pt.free P Q y gp gq e ry
    exact stay (same_trans t (pt.unique Q v w gq rv hw))
  · obtain ⟨v,rv,t⟩ := pt.free Q P w gq gp e hw
    exact stay (same_sym (same_trans t (pt.unique P v y gp rv ry)))
  · exact rise (pt.one P Q y w gp gq e ry hw).1
  · exact fall (pt.one Q P w y gq gp e hw ry).1
  · exact rise (pt.two P Q y w gp gq e ry hw)
  · exact fall (pt.two Q P w y gq gp e hw ry)
  · exact side (Or.inl e)
  · exact side (Or.inr e)

theorem barrier (pt : Parts) {P : Knot} (g : Generic P) (r : Reads P d84) :
    Barrier P := by
  intro Q k path small
  have start : Rep P d84 := ⟨g,valid_start,d84,r,valid_start,same_refl d84⟩
  obtain ⟨z,hz,walk⟩ := KT84.lift_path (rep := Rep) (m := relation.move)
    (fun _ _ h => rep_size pt.size h) (one_step pt) path d84 start
  have eq : count Q = crossings z := rep_size pt.size hz
  exact pt.floor z k walk (by omega)

theorem assembled (pt : Parts) : MainClaim :=
  ⟨pt.initial,fun _ g r => barrier pt g r⟩

/-- The claim about the stored input bytes. Scope: pictures whose
    vertices lie on rational rays, and moves through such pictures. -/
def FullClaim : Prop :=
  ∃ d, KT84.ByteInput.parse KT84.ByteInput.bytes84 = some d ∧
    (∃ P, Generic P ∧ Reads P d ∧ Unknot P) ∧
    ∀ P, Generic P → Reads P d → Barrier P

theorem full (pt : Parts) : FullClaim := by
  obtain ⟨a,b⟩ := assembled pt
  exact ⟨d84,KT84.ByteInput.parsed,a,b⟩

#print axioms valid_same
#print axioms lensC_valid
#print axioms circle_valid
#print axioms lens_all
#print axioms twisted_word
#print axioms twisted_fit
#print axioms twisted_invalid
#print axioms twisted_excluded
#print axioms step_planar
#print axioms one_step
#print axioms barrier
#print axioms assembled
#print axioms full
end KT84.Actual
