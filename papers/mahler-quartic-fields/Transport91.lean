import Compat91

noncomputable section
namespace K91
set_option maxHeartbeats 1000000
variable {K L : Type} [Field K] [Field L]

def pull (e : K ≃+* L) : (K →+* ℂ) ≃ (L →+* ℂ) where
  toFun f := f.comp e.symm.toRingHom
  invFun f := f.comp e.toRingHom
  left_inv f := by ext; simp
  right_inv f := by ext; simp

theorem map_first (e : K ≃+* L) : firstValues K ⊆ firstValues L := by
  rintro h ⟨z,⟨n,hn,u,p⟩,g,t,rfl⟩
  refine ⟨e z,⟨n,hn,u,?_⟩,?_,Fintype.ofEquiv _ (pull e),?_⟩
  · simpa only [map_add,map_pow,map_sum,map_mul,map_intCast,map_zero] using congrArg e p
  · intro S hz x
    have m := g (S.comap e.toRingHom) hz (e.symm x)
    change e (e.symm x) ∈ S at m
    simpa using m
  · let _ := Fintype.ofEquiv _ (pull e)
    symm
    apply Fintype.prod_equiv (pull e)
    intro f
    simp [pull]

theorem iso_first (e : K ≃+* L) : firstValues K = firstValues L :=
  Set.Subset.antisymm (map_first e) (map_first e.symm)

theorem first_agrees [CharZero K] [Algebra ℚ K] [Fintype (K →+* ℂ)] :
    firstValues K = {h | ∃ z : K, IsIntegral ℤ z ∧
       IntermediateField.adjoin ℚ ({z} : Set K) = ⊤ ∧
       h = ∏ f : K →+* ℂ, max 1 ‖f z‖} := by
  rw [firstValues_eq]
  ext h
  simp only [Nine91.measures,Set.mem_ofPred_eq,integralCompat,generatesCompat,Nine91.mahler,eq_comm (a := h)]

theorem cy_agrees {B q : ℕ} {i : Bool} {H : Set ℝ}
    (s : PPWChart91 B q i H) (e : s.K ≃+* L) : firstValues L = H := by
  let _ := cyPlaces91 s
  let _ : CharZero s.K := ⟨fun {a b} h => by
    have x := congrArg s.E h
    simpa only [map_natCast,Nat.cast_inj] using x⟩
  exact (iso_first e).symm.trans (first_agrees.trans (cyFullHeights91 s).symm)

theorem bi_agrees [CharZero K] {A B C : ℕ} {s : Shape}
    (F : BiFrame K) (p : F.Placed s A B C) (ha : 1 < A) (ab : A < B) (bc : B < C) :
    firstValues K = F.values := by
  let _ := BiFrame.placesFintype p ha ab
  rw [firstValues_eq, BiFrame.values_eq_prod p ha ab bc]
  ext h
  simp only [Nine91.measures,Set.mem_ofPred_eq,integralCompat,Nine91.mahler,biGenerates,Nine91.Generates,
    eq_comm (a := h)]

#print axioms iso_first
#print axioms first_agrees
#print axioms cy_agrees
#print axioms bi_agrees
end K91
end
