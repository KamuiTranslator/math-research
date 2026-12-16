import UndoSwap
import Ports

namespace KT84.Endpoints
open H7.Raw KT84.Kernel KT84.Surface KT84.Ports KT84.UndoSwap

def E (p : Nat) := 2*(p/2)+(1-p%2)
def lift (f : Nat → Nat) (p : Nat) := 2*f (p/2)+p%2

theorem e_twice (p : Nat) : E (E p) = p := by unfold E; omega
theorem e_half (p : Nat) : E p / 2 = p/2 := by unfold E; omega
theorem e_bit (p : Nat) : E p % 2 = 1-p%2 := by unfold E; omega
theorem lift_e (f : Nat → Nat) (p : Nat) : lift f (E p) = E (lift f p) := by
  have a : lift f p / 2 = f (p/2) := by unfold lift; omega
  have b : lift f p % 2 = p%2 := by unfold lift; omega
  change 2*f (E p / 2)+E p % 2 = 2*(lift f p / 2)+(1-lift f p % 2)
  rw [e_half,e_bit,a,b]

theorem j_bit {d : Diagram} (p : Port d) : (j p).val%2 = 1-p.val%2 := by
  change KT84.Reverse.J d p.val % 2 = _
  rw [j_formula]
  have h := p.isLt
  unfold adjacent
  repeat' split
  all_goals omega

theorem succ_formula {n i : Nat} (h : i<n) : (i+1)%n = if i+1=n then 0 else i+1 := by
  by_cases s : i+1=n
  · simp [s]
  · have cap : i+1<n := by omega
    simp [s,Nat.mod_eq_of_lt cap]

theorem at_ends {d : Diagram} (p : Port d) :
    let e := edgeAt d.visits.length p.val
    (p.val/2=e ∧ (j p).val/2=after d e) ∨ ((j p).val/2=e ∧ p.val/2=after d e) := by
  dsimp only
  unfold after
  rw [succ_formula (edge_bound p.isLt),edge_formula p.isLt]
  change (_ ∧ KT84.Reverse.J d p.val / 2 = _) ∨ (KT84.Reverse.J d p.val / 2 = _ ∧ _)
  rw [j_formula]
  have h := p.isLt
  unfold edgeIndex adjacent
  repeat' split
  all_goals omega

theorem exchanges {d : Diagram} {a b c t : Nat} (h : (six d a b c).Nodup)
    (s : t ∈ [a,b,c]) :
    σ d a b c t = after d t ∧ σ d a b c (after d t) = t := by
  simp [six] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at s
  rcases s with rfl|rfl|rfl <;> unfold σ exch <;> grind (splits := 24)

theorem swallows {d : Diagram} {a b c : Nat} (p : Port d) (free : (six d a b c).Nodup)
    (used : edgeAt d.visits.length p.val ∈ [a,b,c]) :
    σ d a b c (p.val/2) = (j p).val/2 ∧ σ d a b c ((j p).val/2) = p.val/2 := by
  have s := exchanges free used
  rcases at_ends p with ⟨hp,hj⟩|⟨hj,hp⟩
  · rw [hp,hj]; exact s
  · rw [hp,hj]; exact ⟨s.2,s.1⟩

theorem active_ports {d : Diagram} {a b c : Nat} (p : Port d) (free : (six d a b c).Nodup)
    (used : edgeAt d.visits.length p.val ∈ [a,b,c]) :
    lift (σ d a b c) p.val = E (j p).val ∧ lift (σ d a b c) (j p).val = E p.val := by
  obtain ⟨s,t⟩ := swallows p free used
  constructor
  · change 2*σ d a b c (p.val/2)+p.val%2 = 2*((j p).val/2)+(1-(j p).val%2)
    rw [s,j_bit]
    omega
  · change 2*σ d a b c ((j p).val/2)+(j p).val%2 = 2*(p.val/2)+(1-p.val%2)
    rw [t,j_bit]

theorem undo_output {d : Diagram} (p q r : Port d) (ok : triangle d p q r = true) :
    output (output d p q r) (j p) (j q) (j r) = d := by
  have len : (output d p q r).visits.length = d.visits.length := by simp [output,flip3]
  change flip3 (output d p q r) _ _ _ = d
  rw [len,same_edge p,same_edge q,same_edge r]
  exact triangle_restore ok

#print axioms at_ends
#print axioms active_ports
#print axioms lift_e
#print axioms undo_output
end KT84.Endpoints
