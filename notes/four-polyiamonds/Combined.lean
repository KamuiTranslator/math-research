import FourCases
import Geometry
namespace Four
def GeometricForms (n a b c d : Int) : Prop :=
  Chord n a b ∨ OuterPair n a b ∨ SectorPair n a b ∨ Pinwheel n a b c d

theorem exclude_all_forms (n a b c d : Int) (hn : 1 ≤ n)
    (hu : NoTwoUnits a b c d) (f : GeometricForms n a b c d) :
    ¬ DefectOne n a b c d := by
  intro h
  by_cases ht : n = 1
  · subst n
    exact hu (order_one a b c d h)
  have hg := exclude_geometric_three n a b c d (by omega) h
  rcases f with j|k|l|t
  · exact hg (Or.inl j)
  · exact hg (Or.inr (Or.inl k))
  · exact hg (Or.inr (Or.inr l))
  · exact no_defect_one n a b c d hn hu (Or.inr (Or.inr (Or.inr t))) h
#print axioms Four.exclude_all_forms
end Four
