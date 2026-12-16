import MarkedDown
import LiftKink
import LensAtMark

namespace KT84.AllKinkDown
open H7.Raw H7.Raw.Local KT84.Guarded KT84.StartDown KT84.Surface
open KT84.Down08 (Good cutOut)
open KT84.LensAtMark (old hi touches arcs)

abbrev Short (rows : List Cell) := ∀ x y, kept rows x → relation.birth x y → crossings y < 87 → kept rows y

theorem good_use {rows : List Cell} {w : Word} (g : Good rows w) : KT84.MarkedDown.Wanted rows w := by
  obtain ⟨d,k,v⟩ := g
  intro dst _ dest
  exact KT84.Guarded.carry k dst.property ⟨v.1.chain dest.1.sym,by have := v.2; have := dest.2; omega⟩

theorem remote {m : Nat} {u v a b : Visit} {w : Word} {e : Arc}
    (um : u.name=m) (vm : v.name=m) (unused : ¬touches m e)
    (he : e ∈ ring (hi u v a b w)) : e ∈ ring (old a b w) := by
  rw [arcs] at he
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|here|rfl
  · exact (unused (.inl um)).elim
  · exact (unused (.inl vm)).elim
  · change e ∈ trail b ((w++[a])++[b])
    rw [List.append_assoc]
    change e ∈ trail b (w++a::[b])
    rw [trail_split b a w [b]]
    exact List.mem_append.mpr (.inl here)
  · exact (unused (.inr um)).elim

theorem mark_menu {rows : List Cell} {a b : Visit} {w : Word} {m : Nat} (p h : Bool)
    (ad : KT84.Down08.Adequate rows (old a b w)) (base : Good rows (old a b w))
    (fresh : ∀ z ∈ old a b w, z.name ≠ m) (short : Short rows) :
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
    · exact good_use (KT84.LensAtMark.adequate_overlap ad fresh um vm diff he hj lensSite useMark)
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
    exact short _ _ kz (KT84.LiftKink.one (lo:=⟨z,kz.1⟩) (hi:=dst) p h small actual rem) cap

theorem ends {w : Word} (two : 2 ≤ w.length) : ∃ a b r, w = old a b r := by
  cases w with
  | nil => simp at two
  | cons b t =>
    have rest : ∃ r a, t=r++[a] := by
      induction t with
      | nil => simp at two
      | cons a t ih =>
        cases t with
        | nil => exact ⟨[],a,rfl⟩
        | cons c t =>
          obtain ⟨r,last,e⟩ := ih (by simp)
          exact ⟨a::r,last,by rw [e]; rfl⟩
    obtain ⟨r,a,tok⟩ := rest
    exact ⟨a,b,r,by simp [old,tok]⟩

/-- All downward edges, in all presentations, of every guarded RI birth
    from an 86-crossing parent with a checked deletion menu. No split
    of the high states by enumerated address is assumed. -/
theorem all {rows : List Cell} {parent high : Cell} {w : Word} {i : Nat} (p h : Bool)
    (rank : crossings parent.val=86) (parentKept : kept rows parent.val)
    (parentMenu : KT84.Down08.Adequate rows (decode parent.val)) (short : Short rows)
    (bs : Base parent.val w) (birth : View high.val (addI w (crossings parent.val) i p h)) :
    ∀ y, relation.lower high.val y → kept rows y := by
  let l := w.take i
  let r := w.drop i
  have splitW : l++r=w := List.take_append_drop _ _
  have low : View parent.val (r++l) :=
    KT84.MarkedDown.view_orbit (Orbit.cut l r) (splitW.symm ▸ bs.1)
  have size := low.2
  obtain ⟨a,b,t,word⟩ := ends (w:=r++l) (by omega)
  have m := (KT84.Down08.orbit low.1).mp parentMenu
  have inOld (z : Visit) (hz : z ∈ r++l) : z ∈ w := by
    rw [← splitW]
    exact (KT84.Normal.cut_mem (show KT84.Normal.Cut (l++r) (r++l) from ⟨l,r,rfl,rfl⟩) _).mpr hz
  have clean : ∀ z ∈ old a b t, z.name ≠ crossings parent.val+1 := by
    intro z hz
    have smaller := bs.2 z (inOld z (word.symm ▸ hz))
    omega
  let X := loopPair (crossings parent.val+1) p h
  have atHigh : Orbit (decode high.val) (X ++ (r++l)) := by
    have original : Orbit (decode high.val) (l ++ (X++r)) := by simpa [addI,X,l,r,List.append_assoc] using birth.1
    exact (List.append_assoc _ _ _ ▸ original.chain (Orbit.cut l (X++r)))
  have top := mark_menu p h (word ▸ m) ⟨_,parentKept,word ▸ low⟩ clean short
  have allH := (KT84.MarkedDown.orbit atHigh).mpr (word.symm ▸ top)
  have cost : crossings high.val=87 := by
    have n := birth.2
    have k := bs.1.2
    rw [addI_length] at n
    omega
  intro y down
  have rises := relation.rises y high.val (relation.undo _ _ down)
  exact KT84.MarkedDown.down allH (by omega) down

#print axioms mark_menu
#print axioms all
end KT84.AllKinkDown
