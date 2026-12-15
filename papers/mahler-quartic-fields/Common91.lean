import Table90
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter
noncomputable section
namespace K91
variable {κ : Type*}

def Fit (P : κ → Prop) (D M : κ → ℝ) (A W t : ℝ) (x : κ) : Prop :=
  P x ∧ W ≤ A * D x ∧ D x ≤ A * W ∧ W^t ≤ A * M x ∧ M x ≤ A * W^t

def Scale (P : κ → Prop) (D M : κ → ℝ) (t e A : ℝ) : Prop :=
  ∀ᶠ W : ℝ in atTop, ∃ S : Finset κ, W^e ≤ A * (S.card : ℝ) ∧ ∀ x ∈ S, Fit P D M A W t x

def Hit (P : κ → Prop) (D M : κ → ℝ) (t e A : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ Z : ℝ in atTop, ∃ S : Finset κ,
    c * Z^e ≤ (S.card : ℝ) ∧ ∀ x ∈ S, P x ∧ D x ≤ Z ∧ D x ^ t ≤ A*M x ∧ M x ≤ A*D x ^ t

def OKB (B : ℕ) : Prop :=
  Box90.free (B^2+1) ∧ (∑ p ∈ (B^2+1).primeFactors.filter (fun p => 3 ≤ p), 1/((p : ℕ) : ℝ)) ≤ 1/2

def OKq (B q : ℕ) : Prop :=
  0 < q ∧ Odd q ∧ Nat.Coprime q (B^2+1) ∧ Box90.free q

def InWindow (R : ℝ) (T q : ℕ) : Prop :=
  ∃ b : ℕ, T ≤ b ∧ b ≤ 2*T ∧ 2*R/(R+1)*(b:ℝ)^2 < (q:ℝ) ∧
  (q:ℝ) ≤ 2*R/(R+1)*(b:ℝ)^2 + T/(100*R)

def BiOK (l v : ℕ) : Prop :=
  3 ≤ l ∧ 2 ≤ v ∧ l%2=1 ∧ 2∣v ∧ Box90.free l ∧ Box90.free (l*v^2+1) ∧
  Box90.free (l*v^2+2) ∧ Nat.Coprime l (l*v^2+1) ∧ Nat.Coprime l (l*v^2+2) ∧
  Nat.Coprime (l*v^2+1) (l*v^2+2)
end K91

