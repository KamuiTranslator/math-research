import Wide
import Realize

/- Every deletion from a curl on a tracked 86 crossing row lands in the
   lower set. The deletion menu of MarkedDown is restated for an arbitrary
   property P, so that the target can be the infinite lower set K. -/
namespace KT84.CoreDown
open H7.Raw H7.Raw.Local KT84.StartDown KT84.Guarded KT84.Surface KT84.Height87
open KT84.Down08 (cutOut renamed_cut renumber)
open KT84.LensAtMark (old hi touches)
open KT84.GapErase (Family)
open KT84.Residual (Core K)
open KT84.Births (Seed)
open KT84.RootCurl (Curl85)

def Wanted (P : Diagram → Prop) (w : Word) : Prop :=
  ∀ dst : Cell, (80 < crossings dst.val ∧ crossings dst.val < 87) → View dst.val w → P dst.val

theorem view_orbit {d : Diagram} {a b : Word} (e : Orbit a b) (v : View d a) : View d b :=
  ⟨v.1.chain e,(orbit_length e).symm.trans v.2⟩

theorem equiv {w v : Word} (P : Diagram → Prop) (e : Orbit w v) : Wanted P w ↔ Wanted P v :=
  ⟨fun h dst n v => h dst n (view_orbit e.sym v),fun h dst n v => h dst n (view_orbit e v)⟩

def Adequate (P : Diagram → Prop) (w : Word) : Prop :=
  ∀ e ∈ ring w, (kink e ∨ ∃ j ∈ ring w, lens e j) → Wanted P (cutOut e w)

theorem cut (P : Diagram → Prop) (a b : Word) :
    Adequate P (a ++ b) ↔ Adequate P (b ++ a) := by
  have q (e : Arc) : Wanted P (cutOut e (a++b)) ↔ Wanted P (cutOut e (b++a)) := by
    unfold cutOut
    rw [List.filter_append, List.filter_append]
    exact equiv _ (.cut _ _)
  unfold Adequate
  simp only [cut_mem a b,q]

theorem ren (P : Diagram → Prop) (w : Word) (f : Nat → Nat)
    (inj : ∀ u ∈ w, ∀ v ∈ w, f u.name = f v.name → u.name = v.name) :
    Adequate P (w.map (renamed f)) ↔ Adequate P w := by
  have eqv {u v : Visit} (hu : u ∈ w) (hv : v ∈ w) :
      f u.name = f v.name ↔ u.name = v.name := ⟨inj _ hu _ hv, congrArg f⟩
  have k (e : Arc) (he : e ∈ ring w) :
      kink (both (renamed f) e) ↔ kink e :=
    eqv (vertices he).1 (vertices he).2
  have z (e j : Arc) (he : e ∈ ring w) (hj : j ∈ ring w) :
      lens (both (renamed f) e) (both (renamed f) j) ↔ lens e j := by
    unfold lens both renamed
    simp only [eqv (vertices he).1 (vertices hj).1,eqv (vertices he).2 (vertices hj).2,
      eqv (vertices he).1 (vertices hj).2,eqv (vertices he).2 (vertices hj).1]
  unfold Adequate
  rw [ring_map]
  simp only [List.forall_mem_map]
  constructor
  · intro h e he bad
    apply (equiv P (renamed_cut w f inj e he)).mpr
    apply h e he
    rcases bad with one | ⟨j,hj,two⟩
    · exact .inl ((k e he).mpr one)
    · exact .inr ⟨both (renamed f) j,List.mem_map.mpr ⟨j,hj,rfl⟩,(z e j he hj).mpr two⟩
  · intro h e he bad
    apply (equiv P (renamed_cut w f inj e he)).mp
    apply h e he
    rcases bad with one | ⟨j,hj,two⟩
    · exact .inl ((k e he).mp one)
    · obtain ⟨pre,hpre,eq⟩ := List.mem_map.mp hj
      rw [← eq] at two
      exact .inr ⟨pre,hpre,(z e pre he hpre).mp two⟩

theorem orbit {P : Diagram → Prop} {a b : Word} (e : Orbit a b) :
    Adequate P a ↔ Adequate P b := by
  induction e with
  | refl => exact Iff.rfl
  | sym _ ih => exact ih.symm
  | chain _ _ ih jk => exact ih.trans jk
  | cut a b => exact cut P a b
  | relabel w f inj => exact (ren P w f inj).symm

theorem target {P : Diagram → Prop} {lo : Diagram} {w : Word} {x y : Nat}
    (g : Wanted P (w.filter (survives x y))) (valid : Valid lo)
    (small : 80 < crossings lo ∧ crossings lo < 87) (dest : Base lo (erase x y w)) : P lo :=
  g ⟨lo,valid⟩ small (view_orbit (renumber w x y).sym dest.1)

theorem down {P : Diagram → Prop} {d lo : Diagram} (ad : Adequate P (decode d))
    (small : 80 < crossings lo ∧ crossings lo < 87) (step : relation.lower d lo) : P lo := by
  obtain ⟨_,v,edge⟩ := step
  cases edge with
  | @one a b x p h site ca cb src dst =>
    refine target ?_ v small dst
    let u : Visit := ⟨x,p,h⟩
    let w : Visit := ⟨x,!p,h⟩
    have here : (u,w) ∈ ring (a ++ loopPair x p h ++ b) := by
      simpa [u,w,loopPair,List.append_assoc] using pair_mem a b u w
    exact (orbit src.1).mp ad (u,w) here (.inl rfl)
  | @two a b c x y p h k r diff site disk ca cb cc src dst =>
    have hk := (two_turns p h k r).mp disk
    subst k
    refine target ?_ v small dst
    let u : Visit := ⟨x,p,h⟩
    let w : Visit := ⟨y,p,!h⟩
    let s : Visit := ⟨x,!p,h⟩
    let t : Visit := ⟨y,!p,!h⟩
    have first : (u,w) ∈ ring (a ++ pair x y p h (!h) ++ b ++ mates x y p h (!h) r ++ c) := by
      simpa [u,w,pair,List.append_assoc] using
        pair_mem a (b ++ mates x y p h (!h) r ++ c) u w
    apply (orbit src.1).mp ad (u,w) first
    right
    cases r with
    | false =>
      have second := pair_mem (a ++ pair x y p h (!h) ++ b) c s t
      exact ⟨(s,t),by simpa [s,t,mates,pair,List.append_assoc] using second,
        by cases p <;> cases h <;> simp [lens,u,w,s,t]⟩
    | true =>
      have second := pair_mem (a ++ pair x y p h (!h) ++ b) c t s
      exact ⟨(t,s),by simpa [s,t,mates,pair,List.append_assoc] using second,
        by cases p <;> cases h <;> simp [lens,u,w,s,t]⟩

theorem family {x : Diagram} (stored : kept KT84.CurlRows.rows x) : Family x := by
  rcases KT84.CurlRows.classify stored with root|curl
  · exact KT84.GapBirth.of_root root
  · exact KT84.GapBirth.of_curl curl

theorem menu {table : List Row} {a b : Visit} {w : Word} {m : Nat} (p h : Bool)
    (ad : KT84.MarkedDown.Adequate KT84.CurlRows.rows (old a b w)) (base : Wanted (K table) (old a b w))
    (fresh : ∀ z ∈ old a b w, z.name ≠ m) : Adequate (K table) (loopPair m p h ++ old a b w) := by
  let u : Visit := ⟨m,p,h⟩
  let v : Visit := ⟨m,!p,h⟩
  change Adequate (K table) (hi u v a b w)
  have um : u.name=m := rfl
  have vm : v.name=m := rfl
  have diff : u.over ≠ v.over := by
    change p ≠ !p
    cases p <;> decide
  have na := fresh a (by simp [old])
  have nb := fresh b (by simp [old])
  intro e he site
  by_cases useMark : touches m e
  · rcases site with kinked|⟨j,hj,lensSite⟩
    · have internal : e=(u,v) := by
        rw [KT84.LensAtMark.arcs] at he
        simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
        rcases he with eq|rfl|here|rfl
        · exact eq
        · exact (nb (show b.name=m from (Eq.symm kinked).trans vm)).elim
        · obtain ⟨l,r⟩ := trail_vertices (u:=e.1) (v:=e.2) here
          exact (useMark.elim (fresh _ l) (fresh _ r)).elim
        · exact (na (show a.name=m from kinked.trans um)).elim
      subst e
      have all : ∀ z ∈ old a b w, survives m m z=true := fun z hz => by simp [survives,fresh z hz]
      simpa [cutOut,hi,um,vm,u,v,survives,List.filter_eq_self.mpr all] using base
    · have names := (KT84.LensAtMark.alignment fresh um vm diff he hj lensSite useMark).2.1
      rw [KT84.LensAtMark.keep_filter fresh um vm diff he hj lensSite useMark]
      intro dst cap actual
      have stored := ad (a,b) (KT84.LensAtMark.old_arc a b w) (.inl names) dst cap.2 actual
      exact .inl ⟨dst.property,family stored,by omega⟩
  · have hp := KT84.AllKinkDown.remote um vm useMark he
    have onOld : kink e ∨ ∃ j ∈ ring (old a b w), lens e j := by
      rcases site with hk|⟨j,hj,hs⟩
      · exact .inl hk
      · have clean : ¬touches m j := by
          intro marked
          apply useMark
          have ident := hs.2.2.2.2
          unfold touches at marked ⊢
          grind
        exact .inr ⟨j,KT84.AllKinkDown.remote um vm clean hj,hs⟩
    intro dst cap actual
    have l : e.1.name ≠ m := fun a => useMark (.inl a)
    have r : e.2.name ≠ m := fun a => useMark (.inr a)
    have raw : cutOut e (hi u v a b w) = loopPair m p h ++ cutOut e (old a b w) := by
      simp [cutOut,hi,u,v,loopPair,survives,Ne.symm l,Ne.symm r]
    rw [raw] at actual
    have rem : ∀ t ∈ cutOut e (old a b w), t.name ≠ m :=
      fun t ht => fresh t (List.mem_filter.mp ht).1
    obtain ⟨z,small⟩ := KT84.Realize.drop (hi:=dst) actual rem (by omega)
    have step : crossings dst.val=crossings z.val+1 := by
      have s := small.2
      have t := actual.2
      have pair : (loopPair m p h).length=2 := rfl
      rw [List.length_append] at t
      omega
    have stored := ad e hp onOld z (by omega) small
    have birth := KT84.LiftKink.one (lo:=z) (hi:=dst) p h small actual rem
    exact .inl ⟨dst.property,KT84.GapBirth.rise_one (family stored) birth (by omega),by omega⟩

/-- All presentations of the parent row and of the curl are covered. The
    only premise is the row condition that room 01 checks. -/
theorem core {table : List Row}
    (down' : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    {a x y : Diagram} (old' : Core table a) (up : relation.birth a x) (top : crossings x=87)
    (lo : relation.lower x y) : K table y := by
  obtain ⟨r,mem,eq⟩ := old'
  have rank : crossings a=86 := eq.2.symm.trans r.rank
  have parent := (KT84.MarkedDown.orbit eq.1).mp (down' r mem)
  cases up.2.2 with
  | @two w i g p h q src site dst =>
    have size := dst.2
    rw [addII_length] at size
    have base := src.1.2
    omega
  | @one w i p h src site dst =>
    let l := w.take i
    let t := w.drop i
    have splitW : l++t=w := List.take_append_drop _ _
    have low : View a (t++l) := view_orbit (Orbit.cut l t) (splitW.symm ▸ src.1)
    have size := low.2
    obtain ⟨b,c,s,word⟩ := KT84.AllKinkDown.ends (w:=t++l) (by omega)
    have m := (KT84.MarkedDown.orbit low.1).mp parent
    have inOld (z : Visit) (hz : z∈t++l) : z∈w := by
      rw [← splitW]
      exact (KT84.Normal.cut_mem (show KT84.Normal.Cut (l++t) (t++l) from ⟨l,t,rfl,rfl⟩) _).mpr hz
    have clean : ∀ z∈old b c s, z.name≠crossings a+1 := by
      intro z hz
      have smaller := src.2 z (inOld z (word.symm ▸ hz))
      omega
    have base : Wanted (K table) (old b c s) := by
      intro dst' _ view
      have wide := view.2
      rw [← word] at wide
      exact .inr ⟨dst'.property,r,mem,(eq.1.chain low.1).chain (word.symm ▸ view.1.sym),by
        have n := r.rank
        omega⟩
    let X := loopPair (crossings a+1) p h
    have atHigh : Orbit (decode x) (X++(t++l)) := by
      have original : Orbit (decode x) (l++(X++t)) := by
        simpa [addI,X,l,t,List.append_assoc] using dst.1
      exact (List.append_assoc _ _ _ ▸ original.chain (Orbit.cut l (X++t)))
    have upper := menu (table:=table) p h (word ▸ m) base clean
    have allH := (orbit atHigh).mpr (word.symm ▸ upper)
    have strict := relation.rises _ _ (relation.undo _ _ lo)
    have near := up_size (relation.undo _ _ lo).2.2
    exact down allH (by omega) lo

/-- The seed premise of first_drop is left with the curl parents only. -/
theorem seeds {table : List Row}
    (down' : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (curls : ∀ {a x y : Diagram}, Curl85 a → relation.birth a x → crossings x=87 → ¬Family x →
      relation.lower x y → K table y)
    {x y : Diagram} (seed : Seed table x) (lo : relation.lower x y) : K table y := by
  cases seed with
  | curl one up top out => exact curls one up top out lo
  | core old' up top _ => exact core down' old' up top lo

#print axioms down
#print axioms menu
#print axioms core
#print axioms seeds
end KT84.CoreDown
