import Table91
import BiAttain91

noncomputable section
namespace K91
variable {κ : Type*} {P Q U V : κ → Prop} {D : κ → ℝ} {H : κ → Set ℝ}

def biFinal {s : Shape} (z : BiPPW P D H s) :
    BiBound (attained H P) D (fun i => sInf (H i)) s :=
  {biBoundOfPPW z with kind := fun l v h =>
    ⟨(biBoundOfPPW z).kind l v h, biAttained91 z l v h⟩}

theorem theorem1 (z : Literature P Q U V D H) : Table P Q U V D H :=
  allRows z (biFinal z.realB₁) (biFinal z.realB₂) (biFinal z.imagB₁) (biFinal z.imagB₂)

#print axioms theorem1
#check theorem1
end K91
end
