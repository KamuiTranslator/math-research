import GapChart

namespace KT84.GapBlock
open H7.Raw H7.Raw.Local KT84.StartDown KT84.GapChart

/-- Replace the word in a single directed gap. Its visits still carry
    the same owners as before. -/
def replace (c : Chart) (g : Arc) (w : Word) (safe : ∀ v∈w, v∈c.fill g) : Chart where
  fill a := if a=g then w else c.fill a
  owner := c.owner
  privateNames a ha v hv := by
    change v∈(if a=g then w else c.fill a) at hv
    by_cases same : a=g
    · subst a
      exact c.privateNames g ha v (safe v (by simpa using hv))
    · exact c.privateNames a ha v (by simpa [same] using hv)

theorem nodup_of_map {α β : Type} (f : α → β) (s : List α) (h : (s.map f).Nodup) :
    s.Nodup := by
  induction s with
  | nil => exact List.nodup_nil
  | cons a s ih =>
    have flat : (f a :: s.map f).Nodup := h
    have checked := List.nodup_cons.mp flat
    exact List.nodup_cons.mpr ⟨fun mem => checked.1 (List.mem_map_of_mem mem),ih checked.2⟩

theorem root_nodup : (ring (decode d84)).Nodup :=
  nodup_of_map KT84.RootShadow.endsKey _ KT84.RootShadow.root_simple

private theorem tail_same {fill other : Arc → Word} {o a : Visit} {u : Word}
    (agree : ∀ e∈trail a (u++[o]), fill e=other e) :
    tailWord fill o a u=tailWord other o a u := by
  induction u generalizing a with
  | nil => exact agree (a,o) (by simp [trail])
  | cons b u ih =>
    have first := agree (a,b) (by simp [trail])
    have rest := ih (a:=b) (fun e he => agree e (by simp [trail,he]))
    simp [tailWord,first,rest]

private theorem tail_patch (fill : Arc → Word) (g : Arc) {o a : Visit} {u : Word}
    (uniq : (trail a (u++[o])).Nodup) (mem : g∈trail a (u++[o])) :
    ∃ pre post : Word, ∀ w : Word,
      tailWord (fun e => if e=g then w else fill e) o a u=pre++w++post := by
  induction u generalizing a with
  | nil =>
    have same : g=(a,o) := by simpa [trail] using mem
    subst g
    exact ⟨[],[],by intro w; simp [tailWord]⟩
  | cons b u ih =>
    change ((a,b)::trail b (u++[o])).Nodup at uniq
    change g∈(a,b)::trail b (u++[o]) at mem
    obtain ⟨notFirst,once⟩ := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp mem with h|h
    · subst g
      refine ⟨[],b::tailWord fill o b u,?_⟩
      intro w
      have rest : tailWord (fun e => if e=(a,b) then w else fill e) o b u=tailWord fill o b u := by
        apply tail_same
        intro e he
        have out : e≠(a,b) := by intro same; exact notFirst (same ▸ he)
        simp [out]
      simp [tailWord,rest]
    · have other : (a,b)≠g := by intro eq; exact notFirst (eq.symm ▸ h)
      obtain ⟨pre,post,all⟩ := ih once h
      refine ⟨fill (a,b)++[b]++pre,post,?_⟩
      intro w
      simp only [tailWord,other,ite_false,all,List.append_assoc,List.cons_append,List.nil_append]

/-- One prefix and one suffix serve every replacement of the same gap. -/
theorem patch (c : Chart) (g : Arc) (hg : g∈ring (decode d84)) :
    ∃ pre post : Word, c.word=pre++c.fill g++post ∧
      ∀ w : Word, inflate (fun a => if a=g then w else c.fill a) (decode d84)=pre++w++post := by
  have once := root_nodup
  unfold Chart.word
  generalize h : decode d84 = source at *
  cases source with
  | nil => cases hg
  | cons a u =>
    obtain ⟨pre,post,all⟩ := tail_patch c.fill g once hg
    refine ⟨a::pre,post,?_,?_⟩
    · have fn : (fun e => if e=g then c.fill g else c.fill e)=c.fill := by
        funext e
        by_cases eq : e=g
        · subst e
          simp
        · simp [eq]
      have old := all (c.fill g)
      rw [fn] at old
      simp [inflate,old]
    · intro w
      first
      | simp [inflate,all]
      | exact (congrArg (List.cons a) (all w)).trans (by simp)

theorem replace_word (c : Chart) (g : Arc) (w : Word)
    (hg : g∈ring (decode d84)) (kept : ∀ v∈w, v∈c.fill g) :
    ∃ pre post : Word, c.word=pre++c.fill g++post ∧
      (replace c g w kept).word=pre++w++post := by
  obtain ⟨pre,post,old,all⟩ := patch c g hg
  exact ⟨pre,post,old,all w⟩

theorem tail_mem {c : Chart} {o a : Visit} {u : Word} {v : Visit}
    (h : v∈tailWord c.fill o a u) :
    v∈u ∨ ∃ g∈trail a (u++[o]), v∈c.fill g := by
  induction u generalizing a with
  | nil => exact .inr ⟨(a,o),by simp [trail],h⟩
  | cons b u ih =>
    rcases List.mem_append.mp h with new|old
    · exact .inr ⟨(a,b),by simp [trail],new⟩
    · rcases List.mem_cons.mp old with rfl|rest
      · exact .inl (by simp)
      · rcases ih rest with inside|⟨g,hg,mem⟩
        · exact .inl (List.mem_cons_of_mem _ inside)
        · exact .inr ⟨g,by simp [trail,hg],mem⟩

theorem vertex {c : Chart} {v : Visit} (h : v∈c.word) :
    v∈decode d84 ∨ ∃ g∈ring (decode d84), v∈c.fill g := by
  unfold Chart.word at h
  generalize hroot : decode d84 = w at *
  cases w with
  | nil => cases h
  | cons a u =>
    rcases List.mem_cons.mp h with rfl|rest
    · exact .inl (by simp)
    · rcases tail_mem (c:=c) rest with old|new
      · exact .inl (by simp [old])
      · exact .inr new

theorem owned {c : Chart} {v : Visit} (h : v∈c.word) (fresh : 84<v.name) :
    v∈c.fill (c.owner v.name) ∧ c.owner v.name∈ring (decode d84) := by
  rcases vertex h with old|⟨g,hg,new⟩
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp old
    exact (Nat.not_lt_of_ge (KT84.Inventory.labels KT84.Guarded.rootCell.property n hn).2 fresh).elim
  · have eq := (c.privateNames g hg v new).2
    rw [eq]
    exact ⟨new,hg⟩

#print axioms patch
#print axioms replace_word
#print axioms vertex
#print axioms owned
end KT84.GapBlock
