-- No hypotheses about unequal areas of Y sectors.
import Mirrors
namespace Four
set_option autoImplicit false

-- Necessary conditions of the coordinate description of the outer pair.
-- Pairwise noncongruence rules out this specific reflection.
def OuterPair (n a b : Int) : Prop :=
  ∃ p q k : Int, 1 ≤ k ∧
    1 ≤ n+p ∧ 1 ≤ n+p+q ∧ 1 ≤ n-p-k ∧ 1 ≤ n-p-q-k ∧
    a = phi n (n+p) (n+p+q) ∧ b = phi n (n-p-k) (n-p-q-k) ∧
    ¬ MatchBy n swapXZ (outerL n p q) (outerR n p q k)

-- Unsplit sectors, indexed in the order 1,3,2 in the closed normal chamber.
def SectorPair (n a b : Int) : Prop :=
  ∃ p q : Int, 0 ≤ p ∧ 0 ≤ q ∧ p+q<n ∧
    ((a=F n q (-(p+q)) ∧ b=F n p q ∧ ¬ MatchBy n mirrorY (W1 n p q) (W3 n p q)) ∨
     (a=F n p q ∧ b=F n (-(p+q)) p ∧ ¬ MatchBy n mirrorX (W3 n p q) (W2 n p q)) ∨
     (a=F n q (-(p+q)) ∧ b=F n (-(p+q)) p ∧ ¬ MatchBy n mirrorZ (W1 n p q) (W2 n p q)))

def GeometricThreeCases : Prop :=
  ∀ n a b c d : Int, 2 ≤ n → DefectOne n a b c d →
  ¬ (Chord n a b ∨ OuterPair n a b ∨ SectorPair n a b)

theorem exclude_geometric_three : GeometricThreeCases := by
  intro n a b c d hn hd cases
  obtain ⟨_,ha,hb,_,_,hc⟩ := two_levels n a b c d hd
  rcases cases with chord|ou|sec
  · exact chord_out n a b hn ha hb chord
  · obtain ⟨p,q,k,hk,hx,hy,hu,hv,rfl,rfl,ne⟩ := ou
    exact ne (outer_reflection n p q k (by omega) hk hx hy hu hv hc)
  · obtain ⟨p,q,hp,hq,hpq,alts⟩ := sec
    obtain ⟨a13,a32,a12⟩ := sector_reflections n p q hp hq hpq
    rcases alts with ⟨rfl,rfl,ne⟩ | ⟨rfl,rfl,ne⟩ | ⟨rfl,rfl,ne⟩
    · exact ne (a13 hc)
    · exact ne (a32 hc)
    · exact ne (a12 hc)

example : GeometricThreeCases := exclude_geometric_three
#print Four.GeometricThreeCases
#print axioms Four.exclude_geometric_three
end Four
