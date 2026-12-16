import RootSites
import RootShadow

namespace KT84.RootCurl
open H7.Raw H7.Raw.Local KT84.Guarded KT84.StartDown KT84.Surface
open KT84.Kernel (triangle output same_refl)
open KT84.CutMark (cut)
open KT84.LensAtMark (hi old touches arcs)
open KT84.Peel (mark)
open KT84.RootSites (Forbidden)
open KT84.Down08 (cutOut Good)
open KT84.AllKinkDown (remote good_use)

theorem quiet_gap (k : Nat) : Forbidden (decode (cut d84 k)) := by
  rw [KT84.CutMark.decoded]
  let l := (decode d84).take k
  let r := (decode d84).drop k
  have quiet : Forbidden (l++r) := by simpa [l,r] using KT84.RootSites.root_forbidden
  intro e he h
  apply quiet e ((cut_mem l r e).mpr he)
  rcases h with a|⟨j,hj,rel⟩
  · exact .inl a
  · exact .inr ⟨j,(cut_mem l r j).mpr hj,rel⟩

theorem single_menu {a b : Visit} {w : Word} {m : Nat} (s h : Bool)
    (base : Good [] (old a b w)) (clear : Forbidden (old a b w))
    (fresh : ∀ t ∈ old a b w, t.name≠m) :
    KT84.MarkedDown.Adequate [] (loopPair m s h ++ old a b w) := by
  let u : Visit := ⟨m,s,h⟩
  let v : Visit := ⟨m,!s,h⟩
  change KT84.MarkedDown.Adequate [] (hi u v a b w)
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
      apply good_use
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

def Curl85 (x : Diagram) := ∃ (k : Nat) (s h : Bool), Same x (mark (cut d84 k) s h)

theorem root_len (k : Nat) : (decode (cut d84 k)).length=168 :=
  (orbit_length (KT84.CutMark.same d84 k).1).symm.trans rfl

theorem curl_rank {x : Diagram} (shell : Curl85 x) : crossings x=85 := by
  obtain ⟨k,s,h,eq⟩ := shell
  exact eq.2.trans (by simp [mark,cut,crossings,d84])

theorem curl_down {x y : Diagram} (shell : Curl85 x) (step : relation.lower x y) : Same d84 y := by
  have n := curl_rank shell
  have decrease := relation.rises _ _ (relation.undo _ _ step)
  obtain ⟨k,s,h,equiv⟩ := shell
  let d := cut d84 k
  have size : (decode d).length=168 := root_len _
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
  have menu := single_menu s h (wd ▸ good) (wd ▸ quiet_gap k) fresh
  have idn : Orbit (decode x) (decode (mark d s h)) := equiv.1
  rw [KT84.Peel.decode_mark d s h lab] at idn
  have turned := idn.chain (Orbit.cut (decode d) (loopPair (crossings d+1) s h))
  have proper := (KT84.MarkedDown.orbit turned).mpr (wd.symm ▸ menu)
  obtain ⟨_,c,mem,_,same⟩ := KT84.MarkedDown.down proper (by omega) step
  have one : c=rootCell := List.mem_singleton.mp mem
  rw [one] at same
  exact same

theorem curl_third {x y : Diagram} (shell : Curl85 x) (step : relation.third x y) : False := by
  obtain ⟨k,s,h,equiv⟩ := shell
  let d := cut d84 k
  have raw : KT84.LocalCarry.Data d := ⟨rootCell.property.1,KT84.CutMark.incidence _ _ (KT84.LocalInventory.of_valid rootCell.property)⟩
  have chart : KT84.LocalCarry.Data (mark d s h) := ⟨KT84.CutMark.signed rootCell.property k s h,
    KT84.LocalInventory.mark raw.inventory s h⟩
  obtain ⟨p,q,r,ok,_⟩ := KT84.LocalCarry.transfer equiv chart step
  have size : (decode d).length=168 := root_len _
  obtain ⟨a,b,w,wd⟩ := KT84.AllKinkDown.ends (w:=decode d) (by omega)
  rcases KT84.NormalSide.alternative raw s h wd ok with ⟨hp,hq,hr⟩|shadow
  · change triangle (mark d s h) p q r=true at ok
    have pos : 0<crossings d := by change 0<84; decide
    rw [KT84.ProjectIII.triangle_eq (d:=d) s h (KT84.CutMark.valid_labels rootCell.property k) pos hp hq hr] at ok
    obtain ⟨_,_,_,tri,_⟩ := KT84.LocalCarry.carried raw (KT84.LocalCarry.of_valid rootCell.property)
      (KT84.Equivalence.same_sym (KT84.CutMark.same d84 k)) ok
    exact List.not_mem_nil (KT84.Side07.sound KT84.RootSites.root_scan tri)
  · exact KT84.RootShadow.gap wd shadow

theorem rise {x y : Diagram} (parent : Same d84 x) (step : relation.birth x y)
    (cap : crossings y≤85) : Curl85 y := by
  have n : crossings x=84 := parent.2.symm.trans rfl
  cases step.2.2 with
  | @one w i s h base site high =>
    obtain ⟨k,_,eq⟩ := KT84.CutMark.normalize (row:=rootCell) (parent:=⟨x,step.1⟩) (high:=⟨y,step.2.1⟩) parent s h base high
    exact ⟨k,s,h,eq⟩
  | @two w i g s h r base site high =>
    have size := high.2
    rw [addII_length] at size
    have lo := base.1.2
    omega

/-- Every guarded path to the first lower level exceeds 85. All
    cap-85 diagrams lie either in the root orbit or its one-curl shell. -/
theorem first_drop {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak)
    (goal : crossings z≤83) : 86≤peak := by
  by_cases cap : peak≤85
  · have reach := bounded_path_stays_inside (inside:=fun x => Same d84 x ∨ Curl85 x) (cap:=85)
      (fun {x y} inside edge small => by
        rcases inside with base|marked
        · rcases relation.casesOf _ _ edge with up|down|side
          · exact .inr (rise base up small)
          · exact (KT84.RootSites.root_down base down).elim
          · exact (KT84.RootSites.root_third base side).elim
        · rcases relation.casesOf _ _ edge with up|down|side
          · have strict := relation.rises _ _ up
            have n := curl_rank marked
            omega
          · exact .inl (curl_down marked down)
          · exact (curl_third marked side).elim) path cap (.inl (same_refl _))
    rcases reach with base|marked
    · have n : crossings z=84 := base.2.symm.trans rfl
      omega
    · have n := curl_rank marked
      omega
  · omega

#print axioms single_menu
#print axioms curl_down
#print axioms curl_third
#print first_drop
#print axioms first_drop
end KT84.RootCurl
