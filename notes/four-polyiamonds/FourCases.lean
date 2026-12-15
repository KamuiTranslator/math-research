import CheckThree
import Pinwheel
namespace Four
set_option autoImplicit false

-- The indexing of wings uses one orientation. Reversing the order of the
-- coordinates gives the other. The first area here belongs to the core.
def Pinwheel (n A B C D : Int) : Prop :=
  ∃ s a b c : Int, 0 < s ∧ a+b+c=s ∧ s-n < a ∧ s-n < b ∧ s-n < c ∧
    a<n ∧ b<n ∧ c<n ∧ A=s*s ∧ B=wing n s a c ∧ C=wing n s b a ∧ D=wing n s c b

-- A necessary area condition for pairwise noncongruence.
def NoTwoUnits (a b c d : Int) : Prop :=
  ¬ ((a=1 ∧ b=1) ∨ (a=1 ∧ c=1) ∨ (a=1 ∧ d=1) ∨
     (b=1 ∧ c=1) ∨ (b=1 ∧ d=1) ∨ (c=1 ∧ d=1))

-- The reduction from geometric partitions to this arithmetic interface is
-- in README.md. A case may relabel the four pieces before supplying it.
def FourForms (n a b c d : Int) : Prop :=
  Chord n a b ∨ TwoY n a b ∨ YT n a b ∨ Pinwheel n a b c d

theorem convertNear {n a : Int} (h : Near n a) : near n a := by
  unfold Near at h
  unfold near
  rw [Int.mul_assoc]
  exact h

theorem no_defect_one (n a b c d : Int) (hn : 1 ≤ n)
    (hu : NoTwoUnits a b c d) (forms : FourForms n a b c d) :
    ¬ DefectOne n a b c d := by
  intro h
  by_cases ht : n = 1
  · subst n
    exact hu (order_one a b c d h)
  have h3 := exclude_three n a b c d (by omega) h
  rcases forms with h1 | h2 | h3' | hw
  · exact h3 (Or.inl h1)
  · exact h3 (Or.inr (Or.inl h2))
  · exact h3 (Or.inr (Or.inr h3'))
  · rcases hw with ⟨s,x,y,z,hp,sum,l,m,r,_,_,_,rfl,rfl,rfl,rfl⟩
    obtain ⟨_,i,j,k,t,_⟩ := two_levels _ _ _ _ _ h
    exact no_pinwheel n s x y z hn hp sum l m r
      (convertNear i) (convertNear j) (convertNear k) (convertNear t)

#print Four.no_defect_one
#print axioms Four.no_defect_one
end Four

