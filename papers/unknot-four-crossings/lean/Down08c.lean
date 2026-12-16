import Side07b
/- KT84-FULL-R1-01 Down08. Shared arc lemmas from Rows.lean
   12f4248125417a52d9cd8ff622ad2673f323f86f64bc3bc583816a5d0e3af121
   (lines 1277 through lens decidability). No combined-file reimport. -/
namespace KT84.StartDown
open H7.Raw H7.Raw.Local

abbrev Arc := Visit × Visit

def trail {α : Type} (a : α) : List α → List (α × α)
  | [] => []
  | b :: s => (a,b) :: trail b s

def ring {α : Type} : List α → List (α × α)
  | [] => []
  | a :: s => trail a (s ++ [a])

theorem trail_split {α} (a b : α) (l r : List α) :
    trail a (l ++ b :: r) = trail a (l ++ [b]) ++ trail b r := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [List.cons_append,trail,List.cons_append,ih]

theorem ring_split {α} (a b : α) (l r : List α) :
    ring (a :: l ++ b :: r) = trail a (l ++ [b]) ++ trail b (r ++ [a]) := by
  change trail a ((l ++ b :: r) ++ [a]) = _
  rw [List.append_assoc]
  exact trail_split a b l (r ++ [a])

theorem cut_mem {α} (a b : List α) (e : α × α) :
    e ∈ ring (a ++ b) ↔ e ∈ ring (b ++ a) := by
  cases a with
  | nil => simp
  | cons u a =>
    cases b with
    | nil => simp
    | cons v b =>
      have h₁ := ring_split u v a b
      have h₂ := ring_split v u b a
      rw [h₁, h₂, List.mem_append, List.mem_append]
      exact or_comm

theorem pair_mem (a b : Word) (u v : Visit) :
    (u,v) ∈ ring (a ++ u :: v :: b) := by
  apply (cut_mem a (u :: v :: b) _).mpr
  simp [ring,trail]

theorem trail_vertices {α} {a : α} {l : List α} {u v : α}
    (h : (u,v) ∈ trail a l) : u ∈ a :: l ∧ v ∈ a :: l := by
  induction l generalizing a with
  | nil => simp [trail] at h
  | cons b l ih =>
    change (u,v) ∈ (a,b) :: trail b l at h
    rcases List.mem_cons.mp h with e | e
    · cases e
      simp
    · obtain ⟨hu,hv⟩ := ih e
      exact ⟨List.mem_cons_of_mem _ hu,List.mem_cons_of_mem _ hv⟩

theorem vertices {w : Word} {u v : Visit} (h : (u,v) ∈ ring w) : u ∈ w ∧ v ∈ w := by
  cases w with
  | nil => simp [ring] at h
  | cons a l =>
    have hv := trail_vertices h
    simpa [List.mem_append, or_assoc, or_comm, or_left_comm] using hv

def both {α β} (f : α → β) (p : α × α) := (f p.1,f p.2)
theorem trail_map {α β} (f : α → β) (a : α) (l : List α) :
    trail (f a) (l.map f) = (trail a l).map (both f) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [trail,both,ih]

theorem ring_map (w : Word) (f : Visit → Visit) : ring (w.map f) = (ring w).map (both f) := by
  cases w with
  | nil => rfl
  | cons a l =>
    change trail (f a) (l.map f ++ [f a]) = (trail a (l ++ [a])).map (both f)
    rw [← trail_map]
    simp

def kink (e : Arc) := e.1.name = e.2.name
def lens (e j : Arc) : Prop :=
  e.1.over = e.2.over ∧ j.1.over = j.2.over ∧ e.1.over ≠ j.1.over ∧
  e.1.hand ≠ e.2.hand ∧
    ((e.1.name = j.1.name ∧ e.2.name = j.2.name) ∨
     (e.1.name = j.2.name ∧ e.2.name = j.1.name))

instance (e : Arc) : Decidable (kink e) := inferInstanceAs (Decidable (_ = _))
instance (e j : Arc) : Decidable (lens e j) := by unfold lens; infer_instance


end KT84.StartDown

namespace KT84.Down08
open H7.Raw H7.Raw.Local KT84.StartDown KT84.Guarded KT84.Surface

def cutOut (e : Arc) (w : Word) := w.filter (survives e.1.name e.2.name)
def Good (rows : List Cell) (w : Word) : Prop :=
  ∃ a, kept rows a ∧ View a w

theorem equiv {w v : Word} (rows : List Cell) (e : Orbit w v) :
    Good rows w ↔ Good rows v := by
  constructor
  · rintro ⟨a,ha,g,l⟩
    exact ⟨a,ha,g.chain e,(orbit_length e).symm.trans l⟩
  · rintro ⟨a,ha,g,l⟩
    exact ⟨a,ha,g.chain e.sym,(orbit_length e).trans l⟩

def Adequate (rows : List Cell) (w : Word) : Prop :=
  ∀ e ∈ ring w, (kink e ∨ ∃ j ∈ ring w, lens e j) → Good rows (cutOut e w)

theorem cut (rows : List Cell) (a b : Word) :
    Adequate rows (a ++ b) ↔ Adequate rows (b ++ a) := by
  have q (e : Arc) : Good rows (cutOut e (a++b)) ↔ Good rows (cutOut e (b++a)) := by
    unfold cutOut
    rw [List.filter_append, List.filter_append]
    exact equiv _ (.cut _ _)
  unfold Adequate
  simp only [cut_mem a b,q]

theorem renamed_cut (w : Word) (f : Nat → Nat)
    (inj : ∀ u ∈ w, ∀ v ∈ w, f u.name = f v.name → u.name = v.name)
    (e : Arc) (he : e ∈ ring w) :
    Orbit (cutOut e w) (cutOut (both (renamed f) e) (w.map (renamed f))) := by
  have ff : cutOut (both (renamed f) e) (w.map (renamed f)) =
      (cutOut e w).map (renamed f) := by
    have left := (vertices he).1
    have right := (vertices he).2
    have aux (l : Word) (sub : ∀ v ∈ l, v ∈ w) :
        cutOut (both (renamed f) e) (l.map (renamed f)) =
        (cutOut e l).map (renamed f) := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        have here := sub a (by simp)
        have la : f a.name = f e.1.name ↔ a.name = e.1.name :=
          ⟨inj _ here _ left,congrArg f⟩
        have ra : f a.name = f e.2.name ↔ a.name = e.2.name :=
          ⟨inj _ here _ right,congrArg f⟩
        have tail := ih (fun v h => sub v (List.mem_cons_of_mem _ h))
        have test : survives (f e.1.name) (f e.2.name) (renamed f a) =
            survives e.1.name e.2.name a := by
          simp [survives,renamed,ne_eq,la,ra]
        unfold cutOut at tail ⊢
        simp only [List.map_cons,List.filter_cons, both, renamed] at tail ⊢
        simp only [renamed] at test
        rw [test,tail]
        split <;> rfl
    exact aux w (fun _ h => h)
  rw [ff]
  apply Orbit.relabel
  exact fun a ha b hb => inj _ (List.mem_filter.mp ha).1 _ (List.mem_filter.mp hb).1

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

theorem renumber (w : Word) (x y : Nat) :
    Orbit (w.filter (survives x y)) (erase x y w) := by
  apply Orbit.relabel
  intro u hu v hv eq
  have a : u.name ≠ x ∧ u.name ≠ y := of_decide_eq_true (List.mem_filter.mp hu).2
  have b : v.name ≠ x ∧ v.name ≠ y := of_decide_eq_true (List.mem_filter.mp hv).2
  exact rank_injective a.1 a.2 b.1 b.2 eq

theorem target {rows : List Cell} {lo : Diagram} {w : Word} {x y : Nat}
    (g : Good rows (w.filter (survives x y))) (v : Valid lo)
    (dest : Base lo (erase x y w)) : kept rows lo := by
  obtain ⟨a,ha,av,al⟩ := (equiv rows (renumber w x y)).mp g
  exact KT84.Guarded.carry ha v ⟨av.chain dest.1.1.sym, by have := dest.1.2; omega⟩

theorem down {rows : List Cell} {d lo : Diagram} (ad : Adequate rows (decode d))
    (step : relation.lower d lo) : kept rows lo := by
  obtain ⟨_,v,edge⟩ := step
  cases edge with
  | @one a b x p h site ca cb src dst =>
    refine target ?_ v dst
    let u : Visit := ⟨x,p,h⟩
    let w : Visit := ⟨x,!p,h⟩
    have here : (u,w) ∈ ring (a ++ loopPair x p h ++ b) := by
      simpa [u,w,loopPair,List.append_assoc] using pair_mem a b u w
    exact (orbit src.1).mp ad (u,w) here (.inl rfl)
  | @two a b c x y p h k r diff site disk ca cb cc src dst =>
    have hk := (two_turns p h k r).mp disk
    subst k
    refine target ?_ v dst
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
#print axioms renamed_cut
#print axioms orbit
#print axioms down
end KT84.Down08
