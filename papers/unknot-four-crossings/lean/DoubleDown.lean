import DoubleSide
import CurlRows

namespace KT84.DoubleDown
open H7.Raw H7.Raw.Local KT84.Guarded KT84.StartDown KT84.Surface
open KT84.Peel (mark)
open KT84.CutMark (cut)
open KT84.LensAtMark (hi old touches arcs)
open KT84.Down08 (cutOut Good)
open KT84.AllKinkDown (remote good_use)
open KT84.DoubleSide (Double)
open KT84.RootCurl (Curl85)
open KT84.CurlRows (rows)

theorem original_menu {a b : Visit} {w : Word} {m : Nat} (s h : Bool)
    (base : Good [] (old a b w)) (clear : KT84.RootSites.Forbidden (old a b w))
    (fresh : ∀ t ∈ old a b w, t.name≠m) :
    KT84.Down08.Adequate [] (loopPair m s h ++ old a b w) := by
  let u : Visit := ⟨m,s,h⟩
  let v : Visit := ⟨m,!s,h⟩
  change KT84.Down08.Adequate [] (hi u v a b w)
  have um : u.name=m := rfl
  have vm : v.name=m := rfl
  have diff : u.over≠v.over := by change s ≠ !s; cases s <;> decide
  intro e he site
  by_cases used : touches m e
  · rcases site with kinked|⟨j,hj,lens⟩
    · have internal : e=(u,v) := by
        rw [arcs] at he
        simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
        rcases he with eq|rfl|here|rfl
        · exact eq
        · exact (fresh b (by simp [old]) ((Eq.symm kinked).trans vm)).elim
        · obtain ⟨l,r⟩ := trail_vertices (u:=e.1) (v:=e.2) here
          exact (used.elim (fresh _ l) (fresh _ r)).elim
        · exact (fresh a (by simp [old]) (kinked.trans um)).elim
      subst e
      have all : ∀ z ∈ old a b w, survives m m z=true := fun z hz => by simp [survives,fresh z hz]
      simpa [cutOut,hi,u,v,survives,List.filter_eq_self.mpr all] using base
    · have forced := KT84.LensAtMark.alignment fresh um vm diff he hj lens used
      exact (clear (a,b) (KT84.LensAtMark.old_arc a b w) (.inl forced.2.1)).elim
  · have hp := remote um vm used he
    exfalso
    apply clear e hp
    rcases site with single|⟨j,hj,lens⟩
    · exact .inl single
    · have clean : ¬touches m j := by
        intro hit
        apply used
        have ident := lens.2.2.2.2
        unfold touches at hit ⊢
        grind
      exact .inr ⟨j,remote um vm clean hj,lens⟩

theorem parent_menu {x : Diagram} (shell : Curl85 x) : KT84.Down08.Adequate [] (decode x) := by
  obtain ⟨k,s,h,equiv⟩ := shell
  let d := cut d84 k
  have size : (decode d).length=168 := KT84.RootCurl.root_len _
  obtain ⟨a,b,w,wd⟩ := KT84.AllKinkDown.ends (w:=decode d) (by omega)
  have lab : KT84.Peel.labelsOK d := KT84.CutMark.valid_labels rootCell.property k
  have fresh : ∀ t ∈ old a b w, t.name ≠ crossings d+1 := by
    intro t ht
    rw [← wd] at ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    have lim := (lab z hz).2
    change z.natAbs ≠ crossings d+1
    omega
  have good : Good [] (decode d) := ⟨d84,KT84.Guarded.start [],(KT84.CutMark.same d84 k).1,size⟩
  have menu := original_menu s h (wd ▸ good) (wd ▸ KT84.RootCurl.quiet_gap k) fresh
  have idn : Orbit (decode x) (decode (mark d s h)) := equiv.1
  rw [KT84.Peel.decode_mark d s h lab] at idn
  have turned := idn.chain (Orbit.cut (decode d) (loopPair (crossings d+1) s h))
  exact (KT84.Down08.orbit turned).mpr (wd.symm ▸ menu)

theorem second_menu {a b : Visit} {w : Word} {m : Nat} (p h : Bool)
    (ad : KT84.Down08.Adequate [] (old a b w)) (base : Good rows (old a b w))
    (fresh : ∀ z ∈ old a b w, z.name ≠ m) :
    KT84.MarkedDown.Adequate rows (loopPair m p h ++ old a b w) := by
  let u : Visit := ⟨m,p,h⟩
  let v : Visit := ⟨m,!p,h⟩
  change KT84.MarkedDown.Adequate rows (hi u v a b w)
  have um : u.name=m := rfl
  have vm : v.name=m := rfl
  have diff : u.over ≠ v.over := by change p ≠ !p; cases p <;> decide
  have na := fresh a (by simp [old])
  have nb := fresh b (by simp [old])
  intro e he site
  by_cases useMark : touches m e
  · rcases site with kinked|⟨j,hj,lensSite⟩
    · have internal : e=(u,v) := by
        rw [arcs] at he
        simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
        rcases he with eq|rfl|here|rfl
        · exact eq
        · exact (nb (show b.name=m from (Eq.symm kinked).trans vm)).elim
        · obtain ⟨l,r⟩ := trail_vertices (u:=e.1) (v:=e.2) here
          exact (useMark.elim (fresh _ l) (fresh _ r)).elim
        · exact (na (show a.name=m from kinked.trans um)).elim
      subst e
      apply good_use
      have all : ∀ z ∈ old a b w, survives m m z=true := fun z hz => by simp [survives,fresh z hz]
      simpa [cutOut,hi,um,vm,u,v,survives,List.filter_eq_self.mpr all] using base
    · obtain ⟨z,keptZ,view⟩ := KT84.LensAtMark.adequate_overlap ad fresh um vm diff he hj lensSite useMark
      exact good_use ⟨z,KT84.CurlRows.include_root keptZ,view⟩
  · have hp := remote um vm useMark he
    have onOld : kink e ∨ ∃ j ∈ ring (old a b w), lens e j := by
      rcases site with hk|⟨j,hj,hs⟩
      · exact .inl hk
      · have clean : ¬touches m j := by
          intro marked
          apply useMark
          have ident := hs.2.2.2.2
          unfold touches at marked ⊢
          grind
        exact .inr ⟨j,remote um vm clean hj,hs⟩
    obtain ⟨z,kz,small⟩ := ad e hp onOld
    intro dst cap actual
    have l : e.1.name ≠ m := fun a => useMark (.inl a)
    have r : e.2.name ≠ m := fun a => useMark (.inr a)
    have raw : cutOut e (hi u v a b w) = loopPair m p h ++ cutOut e (old a b w) := by
      simp [cutOut,hi,u,v,loopPair,survives,Ne.symm l,Ne.symm r]
    rw [raw] at actual
    have rem : ∀ t ∈ cutOut e (old a b w), t.name ≠ m :=
      fun t ht => fresh t (List.mem_filter.mp ht).1
    have low := KT84.CurlRows.root_only kz
    have lifted := KT84.LiftKink.one (lo:=⟨z,kz.1⟩) (hi:=dst) p h small actual rem
    have size := actual.2
    have inner := small.2
    have rootRank : crossings z=84 := low.2.symm.trans rfl
    simp only [List.length_append,loopPair,List.length_cons,List.length_nil] at size
    exact KT84.CurlRows.enter (KT84.RootCurl.rise low lifted (by omega))

theorem all {x y : Diagram} (twice : Double x) (step : relation.lower x y) :
    Same d84 y ∨ Curl85 y := by
  obtain ⟨parent,first,k,p,h,eq⟩ := twice
  let d := cut parent.val k
  have one := KT84.CutMark.same parent.val k
  have rank := KT84.RootCurl.curl_rank first
  have span := KT84.StoredFold.span parent.property (by omega)
  have size : (decode d).length=2*crossings parent.val :=
    (orbit_length one.1).symm.trans (by simpa only [decode,List.length_map] using span)
  obtain ⟨a,b,w,shape⟩ := KT84.AllKinkDown.ends (w:=decode d) (by omega)
  have lab : KT84.Peel.labelsOK d := KT84.CutMark.valid_labels parent.property k
  have fresh : ∀ t∈old a b w, t.name≠crossings d+1 := by
    intro t ht
    rw [← shape] at ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    have bound := (lab z hz).2
    change z.natAbs≠crossings d+1
    omega
  have good : Good rows (decode d) := ⟨parent.val,KT84.CurlRows.enter first,one.1,size⟩
  have parentOK : KT84.Down08.Adequate [] (decode d) := (KT84.Down08.orbit one.1).mp (parent_menu first)
  have menu := second_menu p h (shape ▸ parentOK) (shape ▸ good) fresh
  have idn : Orbit (decode x) (decode (mark d p h)) := eq.1
  rw [KT84.Peel.decode_mark d p h lab] at idn
  have turned := idn.chain (Orbit.cut (decode d) (loopPair (crossings d+1) p h))
  have proper := (KT84.MarkedDown.orbit turned).mpr (shape.symm ▸ menu)
  have cost : crossings (mark d p h)=crossings parent.val+1 := by simp [mark,d,cut,crossings]
  have n := eq.2.trans cost
  have smaller := relation.rises _ _ (relation.undo _ _ step)
  exact KT84.CurlRows.classify (KT84.MarkedDown.down proper (by omega) step)

#print axioms parent_menu
#print axioms second_menu
#print axioms all
end KT84.DoubleDown
