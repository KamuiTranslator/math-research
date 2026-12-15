import Schmidt92
import Thirteen92
import Twelve92
import Marc92

noncomputable section
namespace SC92
variable {A : Type} [Fintype A] [DecidableEq A]

theorem conjecture13 (mc : Marciniak A) (hm : 2 ≤ Fintype.card A)
    (P : Op A) (hh : P.IsHermitian) (hi : P * P = P)
    (hr : P.rank = Fintype.card A * (Fintype.card A - 1) / 2)
    (hs : schmidtBound P) : rotatedSkew P := by
  have hp := proj_of_rank hh hi hr
  exact rotatedSkew_of_anti (thirteen hm (rigidity_of_marc mc) hp (prodBound_of_schmidt hp hs))

theorem conjecture12 (mc : Marciniak A) (W : Op A) (h : bp W)
    (tr : W.trace = 1) (nd : ¬ decomposable W) :
    negativity W h.1 < ((Fintype.card A : ℝ) - 1) / 2 :=
  twelve (rigidity_of_marc mc) W h tr nd

#check conjecture13
#check conjecture12
#print axioms conjecture13
#print axioms conjecture12
#print Marciniak
#print schmidtBound
#print rotatedSkew
#print bp
#print decomposable
#print negativity
end SC92
end
