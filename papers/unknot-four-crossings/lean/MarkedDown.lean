import Bottom09
/- Uses the ring transport and two local side witnesses of 01's Down08c,
   997cab281015bd0bec4f5c7021efa1d646c77e46e59363830d6d221db7d07a0e. Here the predicate asks about the
   particular valid destination of a guarded edge and its certified cost. -/
namespace KT84.MarkedDown
open H7.Raw H7.Raw.Local KT84.StartDown KT84.Guarded KT84.Surface
open KT84.Down08 (cutOut renamed_cut renumber)

def Wanted (rows : List Cell) (w : Word) : Prop :=
  ∀ dst : Cell, crossings dst.val < 87 → View dst.val w → kept rows dst.val

theorem view_orbit {d : Diagram} {a b : Word} (e : Orbit a b) (v : View d a) : View d b :=
  ⟨v.1.chain e,(orbit_length e).symm.trans v.2⟩

theorem equiv {w v : Word} (rows : List Cell) (e : Orbit w v) : Wanted rows w ↔ Wanted rows v :=
  ⟨fun h dst n v => h dst n (view_orbit e.sym v),fun h dst n v => h dst n (view_orbit e v)⟩

def Adequate (rows : List Cell) (w : Word) : Prop :=
  ∀ e ∈ ring w, (kink e ∨ ∃ j ∈ ring w, lens e j) → Wanted rows (cutOut e w)

theorem cut (rows : List Cell) (a b : Word) :
    Adequate rows (a ++ b) ↔ Adequate rows (b ++ a) := by
  have q (e : Arc) : Wanted rows (cutOut e (a++b)) ↔ Wanted rows (cutOut e (b++a)) := by
    unfold cutOut
    rw [List.filter_append, List.filter_append]
    exact equiv _ (.cut _ _)
  unfold Adequate
  simp only [cut_mem a b,q]

theorem ren (rows : List Cell) (w : Word) (f : Nat → Nat)
    (inj : ∀ u ∈ w, ∀ v ∈ w, f u.name = f v.name → u.name = v.name) :
    Adequate rows (w.map (renamed f)) ↔ Adequate rows w := by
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
    apply (equiv rows (renamed_cut w f inj e he)).mpr
    apply h e he
    rcases bad with one | ⟨j,hj,two⟩
    · exact .inl ((k e he).mpr one)
    · exact .inr ⟨both (renamed f) j,List.mem_map.mpr ⟨j,hj,rfl⟩,(z e j he hj).mpr two⟩
  · intro h e he bad
    apply (equiv rows (renamed_cut w f inj e he)).mp
    apply h e he
    rcases bad with one | ⟨j,hj,two⟩
    · exact .inl ((k e he).mp one)
    · obtain ⟨pre,hpre,eq⟩ := List.mem_map.mp hj
      rw [← eq] at two
      exact .inr ⟨pre,hpre,(z e pre he hpre).mp two⟩

theorem orbit {rows : List Cell} {a b : Word} (e : Orbit a b) :
    Adequate rows a ↔ Adequate rows b := by
  induction e with
  | refl => exact Iff.rfl
  | sym _ ih => exact ih.symm
  | chain _ _ ih jk => exact ih.trans jk
  | cut a b => exact cut rows a b
  | relabel w f inj => exact (ren rows w f inj).symm

theorem target {rows : List Cell} {lo : Diagram} {w : Word} {x y : Nat}
    (g : Wanted rows (w.filter (survives x y))) (valid : Valid lo)
    (small : crossings lo < 87) (dest : Base lo (erase x y w)) : kept rows lo :=
  g ⟨lo,valid⟩ small (view_orbit (renumber w x y).sym dest.1)

theorem down {rows : List Cell} {d lo : Diagram} (ad : Adequate rows (decode d))
    (small : crossings lo < 87) (step : relation.lower d lo) : kept rows lo := by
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
#print axioms orbit
#print axioms down
end KT84.MarkedDown
