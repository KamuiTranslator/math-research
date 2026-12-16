import Cut20
/- KT84-FULL 01-21. Two changed successors in distinct old faces
   force a strict Euler deficit whenever the residual insert has just
   one internal trap. No uniqueness of the proposed old cycles needed. -/
namespace KT84.Deficit21
open KamuiKnot.Sphere KT84.Reject16 KT84.Cut20
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

structure Cut (f : Nat → Option Nat) (s : FaceTable) (g : Diagram)
    (T : Nat → Nat) (a b trap : Nat) : Prop where
  old : FaceCycles f s
  apart : ∀ w ∈ s, a ∈ w → b ∉ w
  pass : ∀ w, Closed (faceNext g) w → ∀ x ∈ s.flatten, x≠a → x≠b →
    ∀ y, f x = some y → T x ∈ w → T y ∈ w
  reaches : ∀ w, Closed (faceNext g) w → ∀ x ∈ w, x < 4*g.cw.length →
    trap ∈ w ∨ ∃ i ∈ s.flatten, T i ∈ w

theorem hits {f s g T a b trap} (d : Cut f s g T a b trap)
    {w : List Nat} (cl : Closed (faceNext g) w) (x : Nat) (hx : x ∈ w) (cap : x<4*g.cw.length) :
    ∃ y ∈ w, y ∈ trap::(s.map (fun l => T (pick a b l))) := by
  rcases d.reaches w cl x hx cap with h|⟨i,hi,hw⟩
  · exact ⟨trap,h,by simp⟩
  obtain ⟨l,hl,il⟩ := List.mem_flatten.mp hi
  have choose := one_hit (project d.old l hl) (fun j => T j ∈ w) a b (d.apart l hl)
    (fun j hj => d.pass w cl j (List.mem_flatten.mpr ⟨l,hl,hj⟩)) i il hw
  exact ⟨_,choose,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l,hl,rfl⟩)⟩

theorem deficit {f s g T a b trap} (d : Cut f s g T a b trap)
    (sz : s.length ≤ g.cw.length) (positive : 0 < g.cw.length) {t : FaceTable} :
    check g t ≠ true := by
  intro ok
  obtain ⟨v,cy⟩ := check_sound _ _ ok
  have nz : g.cw.length ≠ 0 := by omega
  simp [incidenceOK,nz,flattenEq,tally] at v
  have cap (x : Nat) (hx : x ∈ t.flatten) : x < 4*g.cw.length := by
    obtain ⟨w,hw,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨_,_,rfl,c⟩ := project cy w hw
    obtain ⟨_,_,q⟩ := follow c x hx
    have len := v.1.1.1.1
    apply Nat.lt_of_not_ge
    intro no
    have large : x ≥ 2*g.visits.length := by omega
    simp [faceNext,large] at q
  have bnd := budget cy (fun x hx => v.2 x (cap x hx))
    (trap::s.map (fun l => T (pick a b l))) (by
      intro w hw
      obtain ⟨x,l,rfl,wc⟩ := project cy w hw
      exact hits d (follow wc) x (by simp)
        (cap _ (List.mem_flatten.mpr ⟨_,hw,by simp⟩)))
  simp only [List.length_map,List.length_cons] at bnd
  have len := v.1.1.2
  omega

open KT84.Ports19

theorem invariant {p h r same : Bool} {C D : Nat → Nat}
    (step : ∀ i < 12, C i = if next p h r same i < 4 then D (next p h r same i) else C (next p h r same i))
    (no : ¬ (same && r) = true) :
    (∀ i < ports same, i ≠ u p h r same → i ≠ v p h r same → C i = D i) ∧
    (∀ i < 8, C (4+i) = C (lensA p h r) ∨ ∃ j < ports same, C (4+i) = D j) := by
  have pass := boundary p h r same
  simp only [contract,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,decide_eq_true_eq] at pass
  have n : ports same ≤ 4 := by cases same <;> decide
  constructor
  · intro i hi ia ib
    have e := pass.1.1.2 i hi
    simp only [exch,ite_eq_right ia,ite_eq_right ib] at e
    have q := trace (s:=[]) step pass.2 10 i (by omega) (by rw [e];omega)
    rwa [e,ite_eq_left (show i < 4 by omega)] at q
  · intro i hi
    have k := pass.1.2 i hi
    have one : stops p h r same = [lensA p h r] := by simp [stops,no]
    have lim : 4 ≤ lensA p h r ∧ lensA p h r < 12 := by unfold lensA;split <;> omega
    rw [one] at k
    simp only [List.mem_singleton] at k
    have z := trace (s:=[lensA p h r]) step pass.2 10 (4+i) (by omega) (by omega)
    rcases k with left|right
    · exact .inr ⟨_,left,by rw [z,ite_eq_left (Nat.lt_of_lt_of_le left n)]⟩
    · exact .inl (by rw [z,right,ite_eq_right (Nat.not_lt.mpr lim.1)])

#print axioms hits
#print axioms deficit
#print axioms invariant
end KT84.Deficit21
