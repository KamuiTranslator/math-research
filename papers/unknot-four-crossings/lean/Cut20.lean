import Ports19

/- KT84-FULL 01-20. A hitting set of darts for any putative high table.
   Per old face we pay one dart even when one outgoing arrow is cut. -/
namespace KT84.Cut20
open KamuiKnot.Sphere KT84.Reject16
set_option maxHeartbeats 4000000

def Propagates (f : Nat → Option Nat) (P : Nat → Prop) (cut : Nat) (w : List Nat) :=
  ∀ x ∈ w, x ≠ cut → ∀ y, f x = some y → P x → P y

theorem sweep {f a p xs} (cycle : Closes f a p xs) (P : Nat → Prop)
    (cut : Nat) (step : Propagates f P cut (p::xs)) (x : Nat) (hx : x ∈ p::xs)
    (on : P x) : (cut ∈ p::xs ∧ P cut) ∨ P a := by
  induction cycle generalizing x with
  | @last p edge =>
    have eq : x = p := List.mem_singleton.mp hx
    subst x
    by_cases h : p = cut
    · exact .inl ⟨by simp [h], h ▸ on⟩
    · exact .inr (step p (by simp) h _ edge on)
  | @step p y ys edge _ ih =>
    have tail : Propagates f P cut (y::ys) :=
      fun z hz => step z (List.mem_cons_of_mem _ hz)
    have pull : ((cut ∈ y::ys ∧ P cut) ∨ P a) →
        ((cut ∈ p::y::ys ∧ P cut) ∨ P a) :=
      fun v => v.imp_left fun k => ⟨List.mem_cons_of_mem _ k.1,k.2⟩
    rcases List.mem_cons.mp hx with rfl | h
    · by_cases e : x = cut
      · exact .inl ⟨by simp [e],e ▸ on⟩
      · exact pull (ih tail y (by simp) (step x (by simp) e y edge on))
    · exact pull (ih tail x h on)

theorem to_cut {f a p xs} (cy : Closes f a p xs) (P : Nat → Prop)
    (cut : Nat) (step : Propagates f P cut (p::xs))
    (hp : P p) (hc : cut ∈ p::xs) : P cut := by
  induction cy with
  | last _ => exact (List.mem_singleton.mp hc).symm ▸ hp
  | @step p y ys edge _ ih =>
    by_cases h : p = cut
    · exact h ▸ hp
    · exact ih (fun z hz => step z (List.mem_cons_of_mem _ hz))
        (step _ (by simp) h _ edge hp) ((List.mem_cons.mp hc).resolve_left (Ne.symm h))

def pick (a b : Nat) (w : List Nat) :=
  if a ∈ w then a else if b ∈ w then b else w.headD 0

theorem one_hit {f w} (loop : ∃ x xs, w=x::xs ∧ Closes f x x xs)
    (P : Nat → Prop) (a b : Nat) (sep : a ∈ w → b ∉ w)
    (pass : ∀ x ∈ w, x ≠ a → x ≠ b → ∀ y, f x = some y → P x → P y)
    (z : Nat) (hz : z ∈ w) (pos : P z) : P (pick a b w) := by
  obtain ⟨x,xs,rfl,cy⟩ := loop
  let k := pick a b (x::xs)
  have mem : k ∈ x::xs := by
    unfold k pick
    split
    · assumption
    · split
      · assumption
      · simp
  have ste : Propagates f P k (x::xs) := by
    intro y hy hne
    apply pass y hy
    · intro e
      subst y
      exact hne (by simp [k,pick,hy])
    · intro e
      subst y
      have no : a ∉ x::xs := fun q => sep q hy
      exact hne (by simp [k,pick,no,hy])
  rcases sweep cy P k ste z hz pos with t | t
  · exact t.2
  · exact to_cut cy P k ste t mem

theorem budget {f t} (valid : FaceCycles f t)
    (uniq : ∀ x, x ∈ t.flatten → t.flatten.count x = 1)
    (s : List Nat) (hit : ∀ w ∈ t, ∃ x ∈ w, x ∈ s) : t.length ≤ s.length := by
  induction valid generalizing s with
  | empty => simp
  | @add a more rest c others ih =>
    obtain ⟨x,hx,yes⟩ := hit (a::more) (by simp)
    rw [List.flatten_cons] at uniq
    have small : ∀ y, y ∈ rest.flatten → rest.flatten.count y = 1 := by
      intro y hy
      have u := uniq y (List.mem_append_right _ hy)
      rw [List.count_append] at u
      have v := List.count_pos_iff.mpr hy
      omega
    have rem : ∀ w ∈ rest, ∃ y ∈ w, y ∈ s.erase x := by
      intro w hw
      obtain ⟨y,hy,ok⟩ := hit w (List.mem_cons_of_mem _ hw)
      refine ⟨y,hy,(List.mem_erase_of_ne ?_).mpr ok⟩
      intro e
      subst y
      have h := List.mem_flatten.mpr ⟨w,hw,hy⟩
      have v := uniq x (List.mem_append_right _ h)
      rw [List.count_append] at v
      have l := List.count_pos_iff.mpr hx
      have r := List.count_pos_iff.mpr h
      omega
    have h := ih small _ rem
    rw [List.length_erase_of_mem yes] at h
    have e := List.length_pos_of_mem yes
    simp only [List.length_cons]
    omega

#print axioms sweep
#print axioms to_cut
#print axioms one_hit
#print axioms budget
end KT84.Cut20
