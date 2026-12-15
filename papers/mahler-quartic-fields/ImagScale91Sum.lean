import ImagScale91Pairs

/-! Mahler R3 §§4–5, S91 R1. Transfer counts through the field map
on the disjoint union of the admissible fibres supplied for each B. -/
open Finset
namespace K91
noncomputable section
set_option maxHeartbeats 1500000

theorem cySigma91 {κ : Type*} {P : κ → Prop} {D M : κ → ℝ} {i : Bool}
    {S : Finset ℕ} {A C E H Y W t : ℝ} (h : CyBound P D M i)
    (Yc : Y ≤ 96*(S.card:ℝ)) (bs : ∀ b ∈ S, 1 ≤ b ∧ OKB b)
    (hc2 : 96*C ≤ A) (H0 : 0 ≤ H) (E0 : E ≤ Y*H)
    (qs : ∀ b ∈ S, ∃ Q : Finset ℕ, H ≤ C*(Q.card:ℝ) ∧ ∀ q ∈ Q,
      OKq b q ∧ Fit P D M A W t (h.field (b,q))) :
    ∃ F : Finset κ, E ≤ A*(F.card:ℝ) ∧ ∀ x ∈ F, Fit P D M A W t x := by
  classical
  have ex (b : ℕ) : ∃ Q : Finset ℕ, b ∈ S → H ≤ C*(Q.card:ℝ) ∧ ∀ q ∈ Q,
      OKq b q ∧ Fit P D M A W t (h.field (b,q)) := by
    by_cases hb : b ∈ S
    · obtain ⟨Q,ok⟩ := qs b hb
      exact ⟨Q,fun _ => ok⟩
    · exact ⟨∅,fun he => (hb he).elim⟩
  let Q := fun b => Classical.choose (ex b)
  have chosen (b : ℕ) (hb : b ∈ S) : H ≤ C*((Q b).card:ℝ) ∧ ∀ q ∈ Q b,
      OKq b q ∧ Fit P D M A W t (h.field (b,q)) := Classical.choose_spec (ex b) hb
  let U : Finset (Σ _ : ℕ, ℕ) := S.sigma Q
  let f := fun x : (Σ _ : ℕ, ℕ) => h.field (x.1,x.2)
  have inj : Set.InjOn f ↑U := by
    rintro ⟨b,q⟩ hx ⟨a,r⟩ hy eq
    obtain ⟨hb,hq⟩ : b ∈ S ∧ q ∈ Q b := mem_sigma.mp hx
    obtain ⟨ha,hr⟩ : a ∈ S ∧ r ∈ Q a := mem_sigma.mp hy
    have same := h.inj b q a r (bs b hb).1 (bs b hb).2 ((chosen b hb).2 q hq).1
      (bs a ha).1 (bs a ha).2 ((chosen a ha).2 r hr).1 eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rfl
  refine ⟨U.image f,?_,?_⟩
  · rw [card_image_of_injOn inj]
    have sum : (S.card:ℝ)*H ≤ C*(U.card:ℝ) := by
      have hcQ := sum_le_sum (s:=S) (f:=fun _ => H) (g:=fun b => C*((Q b).card:ℝ))
        (fun b hb => (chosen b hb).1)
      rw [sum_const,nsmul_eq_mul,←mul_sum,←Nat.cast_sum,←card_sigma] at hcQ
      exact hcQ
    calc
      E ≤ Y*H := E0
      _ ≤ 96*S.card*H := mul_le_mul_of_nonneg_right Yc H0
      _ = 96*((S.card:ℝ)*H) := mul_assoc _ _ _
      _ ≤ 96*(C*(U.card:ℝ)) := mul_le_mul_of_nonneg_left sum (by norm_num)
      _ = 96*C*(U.card:ℝ) := (mul_assoc _ _ _).symm
      _ ≤ A*(U.card:ℝ) := mul_le_mul_of_nonneg_right hc2 (by positivity)
  · intro x hx
    obtain ⟨⟨b,q⟩,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hb,hq⟩ : b ∈ S ∧ q ∈ Q b := mem_sigma.mp hi
    exact ((chosen b hb).2 q hq).2

#print axioms cySigma91
end
end K91
