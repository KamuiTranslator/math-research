import Height87

namespace KT84.GapChart
open H7.Raw H7.Raw.Local KT84.StartDown KT84.Guarded
open KT84.RootShadow (endsKey)
open KT84.ShadowEdges (names)
open KT84.FaceLabels (pair)

/-- Each old directed traversal edge receives a linear block. All visits of
    a new name share the same owner, including their signs and crossings. -/
structure Chart where
  fill : Arc → Word
  owner : Nat → Arc
  privateNames : ∀ g∈ring (decode d84), ∀ u∈fill g, 84<u.name ∧ owner u.name=g

def tailWord (fill : Arc → Word) (origin a : Visit) : Word → Word
  | [] => fill (a,origin)
  | b::t => fill (a,b) ++ b :: tailWord fill origin b t

def inflate (fill : Arc → Word) : Word → Word
  | [] => []
  | a::t => a :: tailWord fill a a t

def Chart.word (c : Chart) := inflate c.fill (decode d84)

theorem path_edges (fill : Arc → Word) (origin a : Visit) (t : Word) :
    trail a (tailWord fill origin a t ++ [origin]) =
      (trail a (t++[origin])).flatMap (fun g => trail g.1 (fill g ++ [g.2])) := by
  induction t generalizing a with
  | nil => simp [tailWord,trail]
  | cons b t ih =>
    simp only [tailWord,List.cons_append,trail,List.flatMap_cons]
    rw [List.append_assoc,List.cons_append,trail_split,ih]

theorem edges (c : Chart) {e : Arc} (he : e∈ring c.word) :
    ∃ g∈ring (decode d84), e∈trail g.1 (c.fill g ++ [g.2]) := by
  have all (w : Word) : ring (inflate c.fill w) =
      (ring w).flatMap (fun g => trail g.1 (c.fill g ++ [g.2])) := by
    cases w with
    | nil => rfl
    | cons a t => exact path_edges c.fill a a t
  change e∈ring (inflate c.fill (decode d84)) at he
  rw [all] at he
  exact List.mem_flatMap.mp he

def last (a : Visit) : Word → Visit
  | [] => a
  | u::s => last u s

inductive Piece (a b : Visit) (w : Word) (e : Arc) : Prop where
  | empty : w=[] → e=(a,b) → Piece a b w e
  | left (u : Visit) : w.head?=some u → e=(a,u) → Piece a b w e
  | right (u : Visit) : u∈w → last a w=u → e=(u,b) → Piece a b w e
  | inner : e.1∈w → e.2∈w → Piece a b w e

theorem head_mem {w : Word} {v : Visit} (head : w.head?=some v) : v∈w := by
  cases w with
  | nil => cases head
  | cons u t =>
    have eq : u=v := Option.some.inj head
    simp [eq]

theorem piece (a b : Visit) (w : Word) {e : Arc} (h : e∈trail a (w++[b])) : Piece a b w e := by
  induction w generalizing a with
  | nil => exact .empty rfl (by simpa [trail] using h)
  | cons u t ih =>
    rcases List.mem_cons.mp h with edge|rest
    · exact .left u rfl edge
    rcases ih u rest with ⟨empty,idn⟩|⟨v,head,idn⟩|⟨v,mem,endAt,idn⟩|⟨l,r⟩
    · subst t
      exact .right u (by simp) rfl idn
    · have mem := head_mem head
      rw [idn]
      exact .inner (by simp) (List.mem_cons_of_mem _ mem)
    · exact .right v (List.mem_cons_of_mem _ mem) endAt idn
    · exact .inner (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ r)

theorem old_names {g : Arc} (h : g∈ring (decode d84)) :
    g.1.name≤84 ∧ g.2.name≤84 ∧ g.1.name≠g.2.name := by
  have bound (v : Visit) (mem : v∈decode d84) : v.name≤84 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact (KT84.Inventory.labels rootCell.property i hi).2
  exact ⟨bound _ (vertices h).1,bound _ (vertices h).2,
    fun eq => KT84.RootSites.root_forbidden _ h (.inl eq)⟩

theorem old_edge {c : Chart} {e : Arc} (he : e∈ring c.word)
    (l : e.1.name≤84) (r : e.2.name≤84) : e∈ring (decode d84) ∧ c.fill e=[] := by
  obtain ⟨g,hg,part⟩ := edges c he
  rcases piece _ _ _ part with ⟨nil,eq⟩|⟨u,hu,eq⟩|⟨u,hu,_,eq⟩|⟨hl,_⟩
  · have idn : e=g := eq
    exact idn.symm ▸ ⟨hg,nil⟩
  · have fresh := (c.privateNames _ hg u (head_mem hu)).1
    rw [eq] at r
    exact (Nat.not_lt_of_ge r fresh).elim
  · have fresh := (c.privateNames _ hg u hu).1
    rw [eq] at l
    exact (Nat.not_lt_of_ge l fresh).elim
  · exact (Nat.not_lt_of_ge l (c.privateNames _ hg _ hl).1).elim

theorem inner_edge {c : Chart} {e : Arc} (he : e∈ring c.word)
    (l : 84<e.1.name) (r : 84<e.2.name) : c.owner e.1.name=c.owner e.2.name := by
  obtain ⟨g,hg,part⟩ := edges c he
  have old := old_names hg
  rcases piece _ _ _ part with ⟨_,eq⟩|⟨u,_,eq⟩|⟨u,_,_,eq⟩|⟨hl,hr⟩
  · rw [eq] at l
    exact (Nat.not_lt_of_ge old.1 l).elim
  · rw [eq] at l
    exact (Nat.not_lt_of_ge old.1 l).elim
  · rw [eq] at r
    exact (Nat.not_lt_of_ge old.2.1 r).elim
  · exact (c.privateNames _ hg _ hl).2.trans (c.privateNames _ hg _ hr).2.symm

def boundary (c : Chart) (g : Arc) (x : Nat) : Arc :=
  if x=g.1.name then (g.1,(c.fill g).headD g.2) else (last g.1 (c.fill g),g.2)

/-- At each old endpoint the occupied gap has exactly one boundary edge. -/
theorem mixed {c : Chart} {e : Arc} {x n : Nat} (he : e∈ring c.word)
    (old : x≤84) (fresh : 84<n) (labels : pair (names e) x n) :
    let g := c.owner n
    g∈ring (decode d84) ∧ c.fill g≠[] ∧ (x=g.1.name ∨ x=g.2.name) ∧ e=boundary c g x := by
  obtain ⟨g,hg,part⟩ := edges c he
  have call := old_names hg
  rcases piece _ _ _ part with ⟨_,eq⟩|⟨u,hu,eq⟩|⟨u,hu,endAt,eq⟩|⟨hl,hr⟩
  · rw [eq] at labels
    rcases labels with h|h <;> exfalso <;> grind [names]
  · obtain ⟨big,owner⟩ := c.privateNames _ hg u (head_mem hu)
    rw [eq] at labels
    have idn : x=g.1.name ∧ n=u.name := by rcases labels with h|h <;> grind [names]
    rw [idn.1,idn.2,owner]
    refine ⟨hg,by intro nil; simp [nil] at hu,.inl rfl,?_⟩
    cases hs : c.fill g with
    | nil => simp [hs] at hu
    | cons v vs =>
      have vu : v=u := by simpa [hs] using hu
      simpa [boundary,hs,vu] using eq
  · obtain ⟨big,owner⟩ := c.privateNames _ hg u hu
    rw [eq] at labels
    have idn : x=g.2.name ∧ n=u.name := by rcases labels with h|h <;> grind [names]
    rw [idn.1,idn.2,owner]
    exact ⟨hg,by intro nil; simp [nil] at hu,.inr rfl,by simpa [boundary,Ne.symm call.2.2,endAt] using eq⟩
  · have l := (c.privateNames _ hg _ hl).1
    have r := (c.privateNames _ hg _ hr).1
    rcases labels with h|h <;> exfalso <;> grind [names]

#print axioms edges
#print axioms old_edge
#print axioms inner_edge
#print axioms mixed
end KT84.GapChart
