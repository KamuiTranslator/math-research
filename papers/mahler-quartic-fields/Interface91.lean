import Common91
noncomputable section
namespace K91
variable {κ : Type*}

structure CyBound (P : κ → Prop) (D M : κ → ℝ) (imag : Bool) where
  field : ℕ × ℕ → κ
  kind : ∀ B q, 1 ≤ B → OKB B → OKq B q → P (field (B,q))
  inj : ∀ B q b r, 1 ≤ B → OKB B → OKq B q → 1 ≤ b → OKB b → OKq b r →
      field (B,q) = field (b,r) → (B,q) = (b,r)
  disc : ∀ B q, 1 ≤ B → OKB B → OKq B q →
    (q:ℝ)^2*((B:ℝ)^2+1)^3 ≤ 256 * D (field (B,q)) ∧
    D (field (B,q)) ≤ 256 * (q:ℝ)^2*((B:ℝ)^2+1)^3
  realH : imag = false → ∀ B q T : ℕ, 1 ≤ B → OKB B → OKq B q → 1 ≤ T →
    InWindow (Real.sqrt ((B:ℝ)^2+1)) T q →
    (q:ℝ)*Real.sqrt ((B:ℝ)^2+1) ≤ 16*M (field (B,q)) ∧
    M (field (B,q)) ≤ 1000000 * q * Real.sqrt ((B:ℝ)^2+1)
  imagH : imag = true → ∀ B q, 1 ≤ B → OKB B → OKq B q →
    (q:ℝ)^2*((B:ℝ)^2+1) ≤ 256*M (field (B,q)) ∧
    M (field (B,q)) ≤ 2*(q:ℝ)^2*((B:ℝ)^2+1)

inductive Shape | low | high | neg | mixed deriving DecidableEq

def multi (s : Shape) (l m : ℝ) := if s = .low then l*m*(m+1) else l*m
def amount (s : Shape) (m : ℝ) := if s = .mixed then m^2 else m
structure BiBound (P : κ → Prop) (D M : κ → ℝ) (s : Shape) where
  field : ℕ × ℕ → κ
  kind : ∀ l v, BiOK l v → P (field (l,v))
  inj : ∀ l v a b, BiOK l v → BiOK a b → field (l,v) = field (a,b) → (l,v) = (a,b)
  disc : ∀ l v, BiOK l v →
    let m := (l:ℝ)*v^2+1
    (multi s l m)^2 ≤ 256 * D (field (l,v)) ∧ D (field (l,v)) ≤ 256 * (multi s l m)^2
  height : ∀ l v, BiOK l v →
    let m := (l:ℝ)*v^2+1
    amount s m ≤ 256 * M (field (l,v)) ∧ M (field (l,v)) ≤ 256 * amount s m
end K91
