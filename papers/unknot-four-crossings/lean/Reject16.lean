import Lean
import Segment

/- KT84-FULL 01-16. Reference only the actual private counting definition
   in the pinned Segment.olean as in I14b. The alias adds no declaration. -/
open Lean Elab Command in
run_cmd do
  let name := ((((Name.num `_private.Segment 0).str "KamuiKnot").str "Sphere").str "occurrences")
  unless (← getEnv).contains name do throwError "wrong Segment module"
  modifyEnv fun env => addAlias env `count16Aux name

namespace KT84.Reject16
open KamuiKnot.Sphere
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def Closed (f : Nat → Option Nat) (w : List Nat) :=
  ∀ p ∈ w, ∃ q ∈ w, f p = some q

theorem follow {f : Nat → Option Nat} {a p : Nat} {xs : List Nat}
    (c : Closes f a p xs) (x : Nat) (hx : x ∈ p::xs) :
    ∃ q ∈ a::xs, f x = some q := by
  induction c with
  | last link =>
    have eq : x = _ := List.mem_singleton.mp hx
    subst x
    exact ⟨a,by simp,link⟩
  | @step p t rest link _ ih =>
    rcases List.mem_cons.mp hx with hp|ht
    · subst x; exact ⟨t,by simp,link⟩
    · obtain ⟨q,hq,e⟩ := ih ht
      exact ⟨q,by rcases List.mem_cons.mp hq with rfl|hr; simp; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr),e⟩

theorem go {f : Nat → Option Nat} {a b} {w : List Nat}
    (cl : Closed f w) (h : a ∈ w) (e : f a = some b) : b ∈ w := by
  obtain ⟨q,hq,eq⟩ := cl a h
  exact (Option.some.inj (eq.symm.trans e)) ▸ hq

theorem to_end {f : Nat → Option Nat} {a p : Nat} {xs w : List Nat}
    (c : Closes f a p xs) (cl : Closed f w) (x : Nat) (hx : x ∈ p::xs)
    (h : x ∈ w) : a ∈ w := by
  induction c generalizing x with
  | last link =>
    have eq : x = _ := List.mem_singleton.mp hx
    subst x
    exact go cl h link
  | @step p t rest link _ ih =>
    rcases List.mem_cons.mp hx with hp|ht
    · subst x; exact ih t (by simp) (go cl h link)
    · exact ih x ht h

theorem from_start {f : Nat → Option Nat} {a p : Nat} {xs w : List Nat}
    (c : Closes f a p xs) (cl : Closed f w) (h : p ∈ w) : p::xs ⊆ w := by
  induction c with
  | last link => simpa using h
  | step link _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|ht
    · exact h
    · exact ih (go cl h link) ht

def Circuits (f : Nat → Option Nat) (t : FaceTable) :=
  ∀ w ∈ t, ∃ a l, w=a::l ∧ Closes f a a l

theorem project {f t} (h : FaceCycles f t) : Circuits f t := by
  induction h with
  | empty => intro w hw; simp at hw
  | add c _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hr
    · exact ⟨_,_,rfl,c⟩
    · exact ih w hr

theorem disjoint_budget {f t} (valid : FaceCycles f t)
    (uniq : ∀ x, x ∈ t.flatten → t.flatten.count x = 1)
    {s : FaceTable} (walks : Circuits f s) (cover : t.flatten ⊆ s.flatten) :
    t.length ≤ s.length := by
  induction valid generalizing s with
  | empty => simp
  | @add a more rest c others ih =>
    have closed : Closed f (a::more) := follow c
    rw [List.flatten_cons] at uniq cover
    obtain ⟨w,hw,ha⟩ := List.mem_flatten.mp (cover (by simp : a ∈ (a::more) ++ rest.flatten))
    obtain ⟨p,l,rfl,walk⟩ := walks w hw
    have inc := from_start walk closed (to_end walk closed a ha (by simp))
    have separated (x : Nat) (hx : x ∈ rest.flatten) : x ∉ a::more := by
      intro bad
      have v := uniq x (List.mem_append_right _ hx)
      rw [List.count_append] at v
      have b := List.count_pos_iff.mpr bad
      have k := List.count_pos_iff.mpr hx
      omega
    have small : ∀ x, x ∈ rest.flatten → rest.flatten.count x = 1 := by
      intro x hx
      have v := uniq x (List.mem_append_right _ hx)
      rw [List.count_append] at v
      have k := List.count_pos_iff.mpr hx
      omega
    have remaining : rest.flatten ⊆ (s.erase (p::l)).flatten := by
      intro x hx
      obtain ⟨j,hj,hxj⟩ := List.mem_flatten.mp (cover (List.mem_append_right _ hx))
      have ne : j ≠ p::l := fun eq => separated x hx (inc (eq ▸ hxj))
      exact List.mem_flatten.mpr ⟨j,(List.mem_erase_of_ne ne).mpr hj,hxj⟩
    have le := ih small (s:=s.erase (p::l))
      (fun j hj => walks j (List.mem_of_mem_erase hj)) remaining
    rw [List.length_erase_of_mem hw] at le
    have pos := List.length_pos_of_mem hw
    simp only [List.length_cons]
    omega

theorem tally (x : Nat) (w : List Nat) :
    count16Aux (fun q => q == x) w = w.count x := by
  induction w with
  | nil => simp [count16Aux]
  | cons a w ih => simp only [count16Aux,ih,List.count_cons,Nat.add_comm]

theorem flattenEq (s : FaceTable) :
    s.foldr (fun w t => w ++ t) [] = s.flatten := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem few {g : Diagram} {s : FaceTable} (nz : g.cw.length ≠ 0)
    (tr : checkFaces (faceNext g) s = true)
    (all : List.range (4*g.cw.length) ⊆ s.flatten)
    (lt : s.length < g.cw.length + 2) {t : FaceTable} : check g t ≠ true := by
  intro h
  obtain ⟨v,c⟩ := check_sound _ _ h
  simp [incidenceOK,nz,flattenEq,tally] at v
  have cap (x : Nat) (hx : x ∈ t.flatten) : x < 4*g.cw.length := by
    obtain ⟨w,hw,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨_,_,rfl,cy⟩ := project c w hw
    obtain ⟨_,_,q⟩ := follow cy x hx
    have len := v.1.1.1.1
    apply Nat.lt_of_not_ge
    intro bad
    have large : x ≥ 2*g.visits.length := by omega
    simp [faceNext,large] at q
  have le := disjoint_budget c (fun x hx => v.2 x (cap x hx))
    (project (faces_sound _ _ tr)) (fun {x} hx => all (List.mem_range.mpr (cap x hx)))
  exact (Nat.not_le_of_lt lt) (v.1.1.2 ▸ le)

#print axioms disjoint_budget
#print axioms few
end KT84.Reject16
