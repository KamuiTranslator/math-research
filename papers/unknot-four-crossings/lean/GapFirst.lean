import GapBirth

namespace KT84.GapFirst
open H7.Raw H7.Raw.Local KT84.StartDown KT84.GapChart KT84.GapErase KT84.GapBlock KT84.Guarded
open KT84.Surface (Valid)
open KT84.Representative (from_raw test)
open KT84.WordTransport (expose)
open KT84.GapBirth (tail_agree bare_inflate)

/-- The opposite visit of the same crossing. -/
theorem twin {d : Diagram} (valid : Valid d) {u : Visit} (hu : u∈decode d) :
    ∃ v∈decode d, v.name=u.name ∧ v.over=(!u.over) := by
  have one := from_raw valid u hu (!u.over)
  apply Classical.byContradiction
  intro none
  have zero : segOccurrences (test u.name (!u.over)) (decode d)=0 := by
    apply KT84.LocalInventory.zero_hits
    intro a ha
    cases hit : test u.name (!u.over) a with
    | false => rfl
    | true =>
      have both : a.name=u.name ∧ a.over=(!u.over) := by
        simp [test,expose,segVisitMatches] at hit
        first
        | exact hit
        | exact ⟨hit.1.symm,hit.2.symm⟩
        | grind
      exact (none ⟨a,ha,both⟩).elim
  exact absurd (one.symm.trans zero) (by decide)

/-- The hand of a visit depends on its crossing only. -/
theorem hands {d : Diagram} {u v : Visit} (hu : u∈decode d) (hv : v∈decode d) (same : v.name=u.name) :
    v.hand=u.hand := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
  have eq : z.natAbs=y.natAbs := same
  change decide ((d.hands[z.natAbs-1]?.getD 0)>0)=decide ((d.hands[y.natAbs-1]?.getD 0)>0)
  rw [eq]

theorem visit_eq {v : Visit} {n : Nat} {p h : Bool} (a : v.name=n) (b : v.over=p) (c : v.hand=h) :
    v=⟨n,p,h⟩ := by
  cases v with
  | mk x y z =>
    change x=n at a
    change y=p at b
    change z=h at c
    rw [a,b,c]

/-- A block of at most two visits that holds both visits of a crossing is
    one curl. -/
theorem curl_block {w : Word} {u v : Visit} (hu : u∈w) (hv : v∈w) (name : v.name=u.name)
    (over : v.over=(!u.over)) (hand : v.hand=u.hand) (short : w.length≤2) :
    ∃ p : Bool, w=loopPair u.name p u.hand := by
  have va : v=⟨u.name,!u.over,u.hand⟩ := visit_eq name over hand
  have apart (a : Visit) (x : u=a) (y : v=a) : False := by
    rw [x,y] at over
    cases h : a.over <;> simp [h] at over
  match w, hu, hv, short with
  | [], hu, _, _ => cases hu
  | [a], hu, hv, _ => exact (apart a (List.mem_singleton.mp hu) (List.mem_singleton.mp hv)).elim
  | [a,b], hu, hv, _ =>
    rcases List.mem_cons.mp hu with ua|restU
    · rcases List.mem_cons.mp hv with ya|restV
      · exact (apart a ua ya).elim
      · have vb := List.mem_singleton.mp restV
        have eq : [a,b]=[u,v] := by rw [ua,vb]
        exact ⟨u.over,eq.trans (congrArg (fun z => [u,z]) va)⟩
    · have ub := List.mem_singleton.mp restU
      rcases List.mem_cons.mp hv with ya|restV
      · have eq : [a,b]=[v,u] := by rw [ya,ub]
        have back : u=⟨u.name,!(!u.over),u.hand⟩ := visit_eq rfl (Bool.not_not _).symm rfl
        exact ⟨!u.over,eq.trans ((congrArg (fun z => [z,u]) va).trans
          (congrArg (fun z => [(⟨u.name,!u.over,u.hand⟩ : Visit),z]) back))⟩
      · exact (apart b ub (List.mem_singleton.mp restV)).elim
  | a::b::c::t, _, _, short =>
    have n := short
    simp only [List.length_cons] at n
    omega

theorem inflate_agree {fill other : Arc → Word} (w : Word) (agree : ∀ e∈ring w, fill e=other e) :
    inflate fill w=inflate other w := by
  cases w with
  | nil => rfl
  | cons a u => exact congrArg (List.cons a) (tail_agree (o:=a) (a:=a) (u:=u) agree)

theorem old_bound (v : Visit) (hv : v∈decode d84) : v.name≤84 := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  exact (KT84.Inventory.labels rootCell.property z hz).2

/-- A valid family member with 85 crossings is the root with one curl. -/
theorem curl {x : Diagram} (valid : Valid x) (inside : Family x) (rank : crossings x=85) :
    KT84.RootCurl.Curl85 x := by
  have span := (KT84.GapFloor.size valid inside).2
  have root := KT84.GapFloor.root_width
  obtain ⟨c,f,cut,inj⟩ := KT84.GapSide.present inside
  have len : c.word.length=170 := by
    obtain ⟨l,r,src,dst⟩ := cut
    have a := congrArg List.length src
    have b := congrArg List.length dst
    have raw : (decode x).length=x.visits.length := by simp only [decode,List.length_map]
    simp only [List.length_map,List.length_append] at a b
    omega
  have extra : ∃ g∈ring (decode d84), c.fill g≠[] := by
    apply Classical.byContradiction
    intro none
    have agree : ∀ e∈ring (decode d84), c.fill e=[] := fun e he =>
      Classical.byContradiction fun h => none ⟨e,he,h⟩
    have whole : c.word=decode d84 :=
      (inflate_agree (fill:=c.fill) (other:=fun _ => ([] : Word)) (decode d84) agree).trans (bare_inflate _)
    have n := congrArg List.length whole
    omega
  obtain ⟨g,hg,full⟩ := extra
  have empty : ∀ v∈([] : Word), v∈c.fill g := by
    intro v hv
    cases hv
  obtain ⟨pre,post,whole,blank⟩ := replace_word c g [] hg empty
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ full
  have inWord : ∀ v∈c.fill g, v∈c.word := by
    intro v hv
    rw [whole]
    simp [hv]
  obtain ⟨new,own⟩ := c.privateNames g hg u hu
  obtain ⟨a,ha,au⟩ := List.mem_map.mp ((KT84.Normal.cut_mem cut u).mpr (inWord u hu))
  obtain ⟨b,hb,nm,ov⟩ := twin valid ha
  have hd := hands ha hb nm
  have nameB : (renamed f b).name=u.name := by
    rw [← au]
    exact congrArg f nm
  have overB : (renamed f b).over=(!u.over) := by
    rw [← au]
    exact ov
  have handB : (renamed f b).hand=u.hand := by
    rw [← au]
    exact hd
  have inG : renamed f b∈c.fill g := by
    have place : renamed f b∈c.word := (KT84.Normal.cut_mem cut _).mp (List.mem_map.mpr ⟨b,hb,rfl⟩)
    have home := (owned place (by rw [nameB]; exact new)).1
    rw [nameB,own] at home
    exact home
  have total := congrArg List.length whole
  have low := KT84.GapFloor.width (replace c g [] empty)
  have size := congrArg List.length blank
  simp only [List.length_append,List.length_nil] at total size
  obtain ⟨p,shape⟩ := curl_block hu inG nameB overB handB (by omega)
  have two : (c.fill g).length=2 := (congrArg List.length shape).trans rfl
  have base : pre++post=decode d84 := by
    have e := KT84.GapFloor.no_extra (replace c g [] empty) (by omega)
    rw [blank] at e
    simpa only [List.append_nil] using e
  have hpre : ∀ v∈pre, v.name≤84 := fun v hv => old_bound v (by rw [← base]; exact List.mem_append.mpr (.inl hv))
  have hpost : ∀ v∈post, v.name≤84 := fun v hv => old_bound v (by rw [← base]; exact List.mem_append.mpr (.inr hv))
  obtain ⟨F,hit,stay⟩ : ∃ F : Nat → Nat, F u.name=85 ∧ ∀ k : Nat, k≠u.name → F k=k :=
    ⟨fun k => if k=u.name then 85 else k,if_pos rfl,fun _ h => if_neg h⟩
  have keep (z : Word) (small : ∀ v∈z, v.name≤84) : z.map (renamed F)=z := by
    have step : z.map (renamed F)=z.map id := by
      apply List.map_congr_left
      intro v hv
      have e : F v.name=v.name := stay _ (by have s := small v hv; omega)
      exact congrArg (fun k => ({v with name := k} : Visit)) e
    exact step.trans (by simp)
  have loop : (loopPair u.name p u.hand).map (renamed F)=loopPair (84+1) p u.hand := by
    simp [loopPair,renamed,hit]
  have kind : ∀ v∈c.word, v.name≤84 ∨ v.name=u.name := by
    intro v hv
    rw [whole,shape] at hv
    rcases List.mem_append.mp hv with left|right
    · rcases List.mem_append.mp left with before|fresh
      · exact .inl (hpre v before)
      · right
        simp only [loopPair,List.mem_cons,List.not_mem_nil,or_false] at fresh
        rcases fresh with e|e
        · have t : v.name=(⟨u.name,p,u.hand⟩ : Visit).name := congrArg Visit.name e
          exact t
        · have t : v.name=(⟨u.name,!p,u.hand⟩ : Visit).name := congrArg Visit.name e
          exact t
    · exact .inl (hpost v right)
  have injF : ∀ s∈c.word, ∀ t∈c.word, F s.name=F t.name → s.name=t.name := by
    intro s hs t ht eq
    have ks := kind s hs
    have kt := kind t ht
    by_cases x1 : s.name=u.name
    · by_cases y1 : t.name=u.name
      · exact x1.trans y1.symm
      · rw [x1,hit,stay _ y1] at eq
        omega
    · by_cases y1 : t.name=u.name
      · rw [y1,hit,stay _ x1] at eq
        omega
      · rw [stay _ x1,stay _ y1] at eq
        exact eq
  have image : c.word.map (renamed F)=addI (decode d84) 84 pre.length p u.hand := by
    rw [whole,shape,List.map_append,List.map_append,loop,keep pre hpre,keep post hpost]
    unfold addI
    rw [← base,List.take_left,List.drop_left]
  have turn : Orbit ((decode x).map (renamed f)) c.word := by
    obtain ⟨l,r,src,dst⟩ := cut
    rw [src,dst]
    exact .cut l r
  have orbit : Orbit (decode x) (addI (decode d84) 84 pre.length p u.hand) := by
    rw [← image]
    exact ((Orbit.relabel _ f inj).chain turn).chain (.relabel _ F injF)
  have view : View x (addI (decode d84) 84 pre.length p u.hand) := by
    refine ⟨orbit,?_⟩
    have s := addI_length (decode d84) 84 pre.length p u.hand
    omega
  have first : Base d84 (decode d84) := ⟨⟨.refl _,by
    have n : crossings d84=84 := rfl
    omega⟩,old_bound⟩
  obtain ⟨k,_,eq⟩ := KT84.CutMark.normalize (row:=rootCell) (parent:=rootCell) (high:=⟨x,valid⟩)
    (KT84.Kernel.same_refl _) p u.hand first view
  exact ⟨k,p,u.hand,eq⟩

#print axioms twin
#print axioms curl_block
#print axioms curl
end KT84.GapFirst
