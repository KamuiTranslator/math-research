import Segment

namespace KT84.Normal
open H7.Raw H7.Raw.Local

def Cut (u v : Word) : Prop := ∃ a b, u = a ++ b ∧ v = b ++ a
def Names (u v : Word) : Prop :=
  ∃ f g : Nat → Nat, v = u.map (renamed f) ∧ ∀ t ∈ u, g (f t.name) = t.name
def Form (u v : Word) : Prop := ∃ t, Cut u t ∧ Names t v

theorem cut_refl (w : Word) : Cut w w := ⟨[],w,rfl,by simp⟩
theorem cut_sym {u v} (h : Cut u v) : Cut v u := by
  obtain ⟨a,b,hu,hv⟩ := h
  exact ⟨b,a,hv,hu⟩
theorem cut_mem {u v : Word} (h : Cut u v) (t : Visit) : t ∈ u ↔ t ∈ v := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  simp only [List.mem_append]
  exact or_comm

theorem align {α : Type} (a b c d : List α) (h : a++b = c++d) :
    (∃ l, c = a++l ∧ b = l++d) ∨ (∃ l, a = c++l ∧ d = l++b) := by
  induction a generalizing c with
  | nil => exact .inl ⟨c,rfl,h⟩
  | cons x a ih =>
    cases c with
    | nil => exact .inr ⟨x::a,rfl,h.symm⟩
    | cons y c =>
      change x::(a++b) = y::(c++d) at h
      obtain ⟨rfl,tail⟩ := List.cons.inj h
      rcases ih c tail with ⟨l,rfl,eq⟩ | ⟨l,rfl,eq⟩
      · exact .inl ⟨l,rfl,eq⟩
      · exact .inr ⟨l,rfl,eq⟩

theorem cut_trans {u v w : Word} (h : Cut u v) (k : Cut v w) : Cut u w := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,eq,rfl⟩ := k
  rcases align b a c d eq with ⟨l,rfl,rfl⟩ | ⟨l,rfl,rfl⟩
  · exact ⟨l,d++b,by simp [List.append_assoc],by simp [List.append_assoc]⟩
  · exact ⟨a++c,l,by simp [List.append_assoc],by simp [List.append_assoc]⟩

theorem rename_id (w : Word) : w.map (renamed id) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih,renamed]
theorem names_refl (w : Word) : Names w w := ⟨id,id,(rename_id w).symm,fun _ _ => rfl⟩

theorem names_sym {a b : Word} (eq : Names a b) : Names b a := by
  obtain ⟨f,g,rfl,left⟩ := eq
  refine ⟨g,f,?_,?_⟩
  · rw [List.map_map]
    calc
      a = a.map (renamed id) := (rename_id a).symm
      _ = _ := by
        apply List.map_congr_left
        intro t ht
        simp [renamed,left t ht]
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    change f (g (f v.name)) = f v.name
    rw [left v hv]

theorem names_trans {a b c : Word} (e : Names a b) (j : Names b c) : Names a c := by
  obtain ⟨f,g,rfl,fg⟩ := e
  obtain ⟨s,t,rfl,st⟩ := j
  refine ⟨s ∘ f,g ∘ t,?_,?_⟩
  · rw [List.map_map]
    rfl
  · intro v hv
    have eq := st (renamed f v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
    exact (congrArg g eq).trans (fg v hv)

theorem split_map (f : Nat → Nat) (w a b : Word) (eq : w.map (renamed f) = a++b) :
    ∃ l r, w = l++r ∧ a = l.map (renamed f) ∧ b = r.map (renamed f) := by
  induction a generalizing w with
  | nil => exact ⟨[],w,rfl,rfl,eq.symm⟩
  | cons x a ih =>
    cases w with
    | nil => simp at eq
    | cons y w =>
      change renamed f y :: w.map (renamed f) = x :: (a++b) at eq
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨l,r,rfl,rfl,rfl⟩ := ih w tail
      exact ⟨y::l,r,rfl,rfl,rfl⟩

theorem commute {a b c : Word} (ren : Names a b) (cut : Cut b c) : Form a c := by
  obtain ⟨f,g,rfl,back⟩ := ren
  obtain ⟨u,v,eq,rfl⟩ := cut
  obtain ⟨l,r,rfl,rfl,rfl⟩ := split_map f a u v eq
  have rr : Cut (l++r) (r++l) := ⟨l,r,rfl,rfl⟩
  exact ⟨r++l,rr,f,g,(List.map_append ..).symm,fun t ht => back t ((cut_mem rr t).mpr ht)⟩

theorem form_trans {a b c : Word} (ab : Form a b) (bc : Form b c) : Form a c := by
  obtain ⟨x,ax,xb⟩ := ab
  obtain ⟨y,by',yc⟩ := bc
  obtain ⟨z,xz,zy⟩ := commute xb by'
  exact ⟨z,cut_trans ax xz,names_trans zy yc⟩

theorem naming (w : Word) (f : Nat → Nat)
    (inj : ∀ u ∈ w, ∀ v ∈ w, f u.name = f v.name → u.name = v.name) : Names w (w.map (renamed f)) := by
  classical
  let back (i : Nat) := if h : ∃ u ∈ w, f u.name = i then (Classical.choose h).name else 0
  refine ⟨f,back,rfl,?_⟩
  intro u hu
  have witness : ∃ v ∈ w, f v.name = f u.name := ⟨u,hu,rfl⟩
  dsimp only [back]
  rw [dif_pos witness]
  have chosen := Classical.choose_spec witness
  exact inj _ chosen.1 u hu chosen.2

/-- No realization or Valid property is ever required of an intermediate
    word of the inductive Orbit proof. Only a single cyclic offset and a
    single injection with an inverse on the visited names survive. -/
theorem single_cut {a b : Word} (h : Orbit a b) : Form a b := by
  induction h with
  | refl w => exact ⟨w,cut_refl _,names_refl _⟩
  | sym e ih =>
    obtain ⟨t,cut,ren⟩ := ih
    exact commute (names_sym ren) (cut_sym cut)
  | chain e j ih jh => exact form_trans ih jh
  | cut a b => exact ⟨b++a,⟨a,b,rfl,rfl⟩,names_refl _⟩
  | relabel w f inj => exact ⟨w,cut_refl _,naming w f inj⟩

theorem same_presentation {a b : Diagram} (eq : Same a b) :
    ∃ (l r : Word) (f g : Nat → Nat), decode a = l++r ∧ decode b = (r++l).map (renamed f) ∧
      (∀ t ∈ r++l, g (f t.name) = t.name) ∧ crossings a = crossings b := by
  obtain ⟨t,⟨l,r,src,rfl⟩,f,g,dst,inv⟩ := single_cut eq.1
  exact ⟨l,r,f,g,src,dst,inv,eq.2⟩

#print axioms names_sym
#print axioms commute
#print axioms single_cut
#print axioms same_presentation
end KT84.Normal
