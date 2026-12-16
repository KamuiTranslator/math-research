import GapChart

namespace KT84.GapErase
open H7.Raw H7.Raw.Local KT84.StartDown KT84.GapChart KT84.Guarded
open KT84.Down08 (cutOut renamed_cut renumber)

/-- The root visits stay fixed up to a cyclic cut and a support renaming.
    This definition may be used for an intermediate word without assuming
    that the word itself encodes a valid diagram. -/
def FamilyWord (w : Word) : Prop := ∃ c : Chart, Orbit w c.word
def Family (d : Diagram) : Prop := FamilyWord (decode d)

theorem carry {a b : Word} (h : Orbit a b) : FamilyWord a ↔ FamilyWord b := by
  constructor
  · rintro ⟨c,eq⟩
    exact ⟨c,h.sym.chain eq⟩
  · rintro ⟨c,eq⟩
    exact ⟨c,h.chain eq⟩

def eraseChart (c : Chart) (x y : Nat) : Chart where
  fill g := (c.fill g).filter (survives x y)
  owner := c.owner
  privateNames g hg u hu := c.privateNames g hg u (List.mem_filter.mp hu).1

private theorem filter_tail (c : Chart) (x y : Nat) (origin a : Visit) (t : Word)
    (ha : survives x y a=true)
    (keep : ∀ u∈t, survives x y u=true) :
    (tailWord c.fill origin a t).filter (survives x y) =
      tailWord (eraseChart c x y).fill origin a t := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    have hb := keep b (by simp)
    have ht : ∀ u∈t, survives x y u=true := fun u hu => keep u (List.mem_cons_of_mem _ hu)
    simp [tailWord,List.filter_append,hb,ih b hb ht,eraseChart]

theorem erase (c : Chart) {x y : Nat} (hx : 84<x) (hy : 84<y) :
    c.word.filter (survives x y)=(eraseChart c x y).word := by
  have keep (u : Visit) (mem : u∈decode d84) : survives x y u=true := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    have lim := (KT84.Inventory.labels rootCell.property z hz).2
    change z.natAbs≤84 at lim
    change decide (z.natAbs≠x ∧ z.natAbs≠y)=true
    exact decide_eq_true (by omega)
  unfold Chart.word
  generalize h : decode d84 = w at *
  cases w with
  | nil => rfl
  | cons a t =>
    have ha := keep a (by simp)
    have ht : ∀ u∈t, survives x y u=true := fun u hu => keep u (List.mem_cons_of_mem _ hu)
    simp [inflate,ha,filter_tail c x y a a t ha ht]

theorem remove_new (c : Chart) {x y : Nat} (hx : 84<x) (hy : 84<y) :
    FamilyWord (H7.Raw.Local.erase x y c.word) := by
  have before : FamilyWord (c.word.filter (survives x y)) := by
    rw [erase c hx hy]
    exact ⟨eraseChart c x y,.refl _⟩
  have ren := renumber c.word x y
  exact (carry ren).mp before

/-- A lowerable arc in a word has an admissible deletion result. The word
    family is transported at its actual signed representative. -/
def Menu (w : Word) : Prop :=
  ∀ e∈ring w, (kink e ∨ ∃ j∈ring w, lens e j) → FamilyWord (cutOut e w)

theorem menu_cut (a b : Word) : Menu (a++b) ↔ Menu (b++a) := by
  have eq (e : Arc) : FamilyWord (cutOut e (a++b)) ↔ FamilyWord (cutOut e (b++a)) := by
    unfold cutOut
    rw [List.filter_append,List.filter_append]
    exact carry (.cut _ _)
  unfold Menu
  simp only [cut_mem a b,eq]

theorem menu_ren (w : Word) (f : Nat → Nat)
    (inj : ∀ u∈w, ∀ v∈w, f u.name=f v.name → u.name=v.name) :
    Menu (w.map (renamed f)) ↔ Menu w := by
  have eqv {u v : Visit} (hu : u∈w) (hv : v∈w) :
      f u.name=f v.name ↔ u.name=v.name := ⟨inj _ hu _ hv,congrArg f⟩
  have isKink (e : Arc) (he : e∈ring w) : kink (both (renamed f) e) ↔ kink e :=
    eqv (vertices he).1 (vertices he).2
  have isLens (e j : Arc) (he : e∈ring w) (hj : j∈ring w) :
      lens (both (renamed f) e) (both (renamed f) j) ↔ lens e j := by
    unfold lens both renamed
    simp only [eqv (vertices he).1 (vertices hj).1,eqv (vertices he).2 (vertices hj).2,
      eqv (vertices he).1 (vertices hj).2,eqv (vertices he).2 (vertices hj).1]
  unfold Menu
  rw [ring_map]
  simp only [List.forall_mem_map]
  constructor
  · intro pass e he bad
    apply (carry (renamed_cut w f inj e he)).mpr
    apply pass e he
    rcases bad with one|⟨j,hj,two⟩
    · exact .inl ((isKink e he).mpr one)
    · exact .inr ⟨both (renamed f) j,List.mem_map.mpr ⟨j,hj,rfl⟩,(isLens e j he hj).mpr two⟩
  · intro pass e he bad
    apply (carry (renamed_cut w f inj e he)).mp
    apply pass e he
    rcases bad with one|⟨j,hj,two⟩
    · exact .inl ((isKink e he).mp one)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
      exact .inr ⟨u,hu,(isLens e u he hu).mp two⟩

theorem menu_orbit {a b : Word} (h : Orbit a b) : Menu a ↔ Menu b := by
  induction h with
  | refl => exact Iff.rfl
  | sym _ ih => exact ih.symm
  | chain _ _ ih jk => exact ih.trans jk
  | cut a b => exact menu_cut a b
  | relabel w f inj => exact (menu_ren w f inj).symm

theorem menu_of_sites (c : Chart)
    (onlyNew : ∀ e∈ring c.word, (kink e ∨ ∃ j∈ring c.word, lens e j) → 84<e.1.name ∧ 84<e.2.name) :
    Menu c.word := by
  intro e he site
  obtain ⟨l,r⟩ := onlyNew e he site
  exact (carry (renumber c.word e.1.name e.2.name)).mpr (remove_new c l r)

theorem lower_of_menu {d lo : Diagram} (menu : Menu (decode d)) (step : relation.lower d lo) : Family lo := by
  have target {w : Word} {x y : Nat} (hit : FamilyWord (w.filter (survives x y))) (v : View lo (H7.Raw.Local.erase x y w)) :
      Family lo := (carry v.1).mpr ((carry (renumber w x y)).mp hit)
  cases step.2.2 with
  | @one a b x p h site ca cb src dst =>
    apply target _ dst.1
    let u : Visit := ⟨x,p,h⟩
    let w : Visit := ⟨x,!p,h⟩
    have he : (u,w)∈ring (a++loopPair x p h++b) := by
      simpa [u,w,loopPair,List.append_assoc] using pair_mem a b u w
    exact (menu_orbit src.1).mp menu (u,w) he (.inl rfl)
  | @two a b c x y p h k r diff site disk ca cb cc src dst =>
    have hk := (two_turns p h k r).mp disk
    subst k
    apply target _ dst.1
    let u : Visit := ⟨x,p,h⟩
    let w : Visit := ⟨y,p,!h⟩
    let s : Visit := ⟨x,!p,h⟩
    let t : Visit := ⟨y,!p,!h⟩
    have first : (u,w)∈ring (a++pair x y p h (!h)++b++mates x y p h (!h) r++c) := by
      simpa [u,w,pair,List.append_assoc] using pair_mem a (b++mates x y p h (!h) r++c) u w
    apply (menu_orbit src.1).mp menu (u,w) first
    right
    cases r with
    | false =>
      have second := pair_mem (a++pair x y p h (!h)++b) c s t
      exact ⟨(s,t),by simpa [s,t,mates,pair,List.append_assoc] using second,
        by cases p <;> cases h <;> simp [lens,u,w,s,t]⟩
    | true =>
      have second := pair_mem (a++pair x y p h (!h)++b) c t s
      exact ⟨(t,s),by simpa [s,t,mates,pair,List.append_assoc] using second,
        by cases p <;> cases h <;> simp [lens,u,w,s,t]⟩

#print axioms erase
#print axioms menu_orbit
#print axioms menu_of_sites
#print axioms lower_of_menu
end KT84.GapErase
