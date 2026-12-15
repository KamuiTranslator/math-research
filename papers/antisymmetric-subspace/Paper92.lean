import Upper92
import Lower92
import Equality92
open Matrix
noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]

def distance (P : Op A) : ℝ :=
  sInf {d : ℝ | ∃ U : Matrix A A ℂ, unit U ∧ d = hs (P - orbit U)}

theorem distance_eq {P : Op A} {U : Matrix A A ℂ} (hu : unit U)
    (h : ∀ V : Matrix A A ℂ, unit V → hs (P - orbit U) ≤ hs (P - orbit V)) :
    distance P = hs (P - orbit U) := by
  unfold distance
  apply IsLeast.csInf_eq
  refine ⟨⟨U,hu,rfl⟩,?_⟩
  rintro _ ⟨V,hv,rfl⟩
  exact h V hv

def valid (A : Type) [Fintype A] [DecidableEq A] (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ r : ℝ, 0 < r ∧ ∀ P : Op A, proj P → distance P < r →
    ∀ e : ℝ, excess P e → distance P ≤ L * e

theorem valid_iff {L : ℝ} : valid A L ↔ localBound A L := by
  constructor
  · rintro ⟨hl,r,hr,h⟩
    refine ⟨hl,r,hr,?_⟩
    intro P hp hn hd e he
    have d : distance P = hs (P - p0 A) := by
      have d' := distance_eq (P:=P) (U:=1) (by simp [unit]) (by rw [orbit_one]; exact hn)
      rwa [orbit_one] at d'
    rw [← d] at hd ⊢
    exact h P hp hd e he
  · rintro ⟨hl,r,hr,h⟩
    refine ⟨hl,r,hr,?_⟩
    intro P hp hd e he
    obtain ⟨Q,hq,nq,eq,U,hu,d,minU⟩ := align hp he
    rw [distance_eq hu minU, ← d] at hd ⊢
    exact h Q hq nq hd e eq

def localConstant (m : ℕ) := sInf {L : ℝ | valid (Fin m) L}

theorem stability {m : ℕ} (hm : 8 ≤ m) (w : Wick (Fin m)) {C : ℝ} (cp : 0<C) (k : KSZ C) :
    (m:ℝ) * Real.sqrt m / (2048*C) ≤ localConstant m ∧
    localConstant m ≤ 2 * (m:ℝ) * Real.sqrt m := by
  have u := upper w (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at u
  have hu := valid_iff.mpr u
  unfold localConstant
  exact ⟨le_csInf ⟨_, hu⟩ (fun L h => lower hm cp k (valid_iff.mp h)),
    csInf_le ⟨0, fun L h => h.1⟩ hu⟩

#check conjecture12
#check conjecture13
#check moment
#check stability
#print axioms conjecture12
#print axioms conjecture13
#print axioms moment
#print axioms stability
#print valid
#print distance
#print excess
#print localConstant
#print KSZ
#print Wick
#print normal
end SC92
end
