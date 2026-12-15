import CyLink91

/-! KAMUI-MAHLER-FULL-20261215-S91-R1, R3 §§2,4,5.
    The PPW coordinates determine every complex embedding, including for A<0.
    This construction needs no input enumeration or degree hypothesis. -/
noncomputable section
namespace K91
variable {B q : ℕ} {imag : Bool} {H : Set ℝ}
set_option maxHeartbeats 1500000

/-- The four maps supplied by the cyclic action. -/
def cyEmb91 (s : PPWChart91 B q imag H) (i : Fin 4) : s.K →+* ℂ :=
  let e := s.E.toRingHom
  let v := s.tau.toAlgHom.toRingHom
  if i=0 then e else if i=1 then e.comp v else
    if i=2 then (e.comp v).comp v else ((e.comp v).comp v).comp v

/-- Test on the single coordinate representing ρ. The four images are
    distinct by injectivity of the coordinates and of the given embedding. -/
theorem cyEmbInj91 (s : PPWChart91 B q imag H) : Function.Injective (cyEmb91 s) := by
  let p := s.coord (0,0,4,0)
  let v : Fin 4 → CyVec91 := fun i =>
    if i=0 then (0,0,4,0) else if i=1 then (0,0,0,4) else
      if i=2 then (0,0,-4,0) else (0,0,0,-4)
  have atP (i : Fin 4) : cyEmb91 s i p = s.E (s.coord (v i)) := by
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · rfl
    · change s.E (s.tau (s.coord (0,0,4,0))) = _
      simp [s.action,cyMove91,v]
    · change s.E (s.tau (s.tau (s.coord (0,0,4,0)))) = _
      simp [s.action,cyMove91,v]
    · change s.E (s.tau (s.tau (s.tau (s.coord (0,0,4,0))))) = _
      simp [s.action,cyMove91,v]
  have inj : ∀ i j, v i = v j → i=j := by unfold v; decide
  intro i j e
  have a : cyEmb91 s i p = cyEmb91 s j p := by rw [e]
  rw [atP,atP] at a
  exact inj i j (s.unique (s.E.injective a))

private theorem cyEmbExt91 (s : PPWChart91 B q imag H) (f g : s.K →+* ℂ)
    (eq : f (s.coord (0,0,4,0)) = g (s.coord (0,0,4,0))) : f = g := by
  have rat : ∀ a : ℚ, algebraMap ℚ s.K a ∈ f.eqLocusField g := by
    intro a
    change f (algebraMap ℚ s.K a) = g (algebraMap ℚ s.K a)
    rw [show algebraMap ℚ s.K a = (a : s.K) by simp,
      map_ratCast,map_ratCast]
  let L : IntermediateField ℚ s.K := (f.eqLocusField g).toIntermediateField rat
  have le : IntermediateField.adjoin ℚ ({s.coord (0,0,4,0)} : Set s.K) ≤ L :=
    IntermediateField.adjoin_simple_le_iff.mpr eq
  rw [(cyPrimitive91 s 0 0 4 0).mpr (by norm_num)] at le
  apply RingHom.ext
  intro z
  exact le (show z ∈ (⊤ : IntermediateField ℚ s.K) by simp)

private theorem cySquares91 (s : PPWChart91 B q imag H) :
    let r := s.coord (0,4,0,0)
    let p := s.coord (0,0,4,0)
    let A := cyA91 imag q
    r^2 = (B:s.K)^2+1 ∧
    p^2 = (A:s.K)*(r^2+B*r) ∧
    s.E (s.tau p)^2 = (A:ℂ)*(s.E r^2-B*s.E r) ∧
    s.E (s.tau (s.tau p)) = -s.E p ∧
    s.E (s.tau (s.tau (s.tau p))) = -s.E (s.tau p) := by
  have rr : cyR91 B ^ 2 = (B:ℝ)^2+1 := Real.sq_sqrt (by positivity)
  have rp : 0 ≤ cyR91 B := Real.sqrt_nonneg _
  have br : (B:ℝ) ≤ cyR91 B := by nlinarith [Nat.cast_nonneg (α:=ℝ) B]
  have xp : cyX91 B q ^ 2 = (q:ℝ)*(cyR91 B ^ 2 + B * cyR91 B) :=
    Real.sq_sqrt (by positivity)
  have yp : cyY91 B q ^ 2 = (q:ℝ)*(cyR91 B ^ 2 - B * cyR91 B) :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg q)
      (by nlinarith only [mul_le_mul_of_nonneg_right br rp]))
  have rE : s.E (s.coord (0,4,0,0)) = (cyR91 B : ℂ) := by
    cases imag <;> apply Complex.ext <;> simp [s.embedding,cyEmbed91]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply s.E.injective
    change s.E ((s.coord (0,4,0,0))^2) = s.E ((B:s.K)^2+1)
    rw [map_pow,map_add,map_pow,map_natCast,map_one,rE]
    exact_mod_cast rr
  · apply s.E.injective
    simp only [map_pow,map_mul,map_add,map_intCast,map_natCast]
    cases imag <;> apply Complex.ext <;>
      norm_num [s.embedding,cyEmbed91,cyA91, pow_two,Complex.mul_re,Complex.mul_im] <;>
      linarith only [xp]
  · rw [rE]
    cases imag <;> apply Complex.ext <;>
      norm_num [s.action,cyMove91,s.embedding,cyEmbed91,cyA91,pow_two,Complex.mul_re,Complex.mul_im] <;>
      linarith only [yp]
  · cases imag <;> apply Complex.ext <;> simp [s.action,cyMove91,s.embedding,cyEmbed91] <;> ring
  · cases imag <;> apply Complex.ext <;> simp [s.action,cyMove91,s.embedding,cyEmbed91] <;> ring

/-- Each complex embedding sends r to ±E(r). Its value on ρ therefore
    agrees with one of the four listed values. As ρ generates, this suffices. -/
theorem cyEmbSurj91 (s : PPWChart91 B q imag H) : Function.Surjective (cyEmb91 s) := by
  intro f
  let p := s.coord (0,0,4,0)
  obtain ⟨rr,pp,ss,n1,n2⟩ := cySquares91 s
  have rf := congrArg f rr
  have re := congrArg s.E rr
  have pf := congrArg f pp
  have pe := congrArg s.E pp
  simp only [map_pow,map_add,map_mul,map_intCast,map_natCast,map_one] at rf re pf pe
  have aux (i : Fin 4) (a : f p = cyEmb91 s i p) : ∃ j, cyEmb91 s j = f :=
    ⟨i,cyEmbExt91 s _ _ a.symm⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (rf.trans re.symm) with pos|neg
  · have u : f p ^ 2 = s.E p ^ 2 := by rw [pf,pos,←pe]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp u with h|h
    · exact aux 0 h
    · exact aux 2 (h.trans n1.symm)
  · have u : f p ^ 2 = s.E (s.tau p) ^ 2 := by
      rw [pf,neg,neg_sq,mul_neg,←sub_eq_add_neg,←ss]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp u with h|h
    · exact aux 1 h
    · exact aux 3 (h.trans n2.symm)

def cyEmbEquiv91 (s : PPWChart91 B q imag H) : Fin 4 ≃ (s.K →+* ℂ) :=
  Equiv.ofBijective (cyEmb91 s) ⟨cyEmbInj91 s, cyEmbSurj91 s⟩

abbrev cyPlaces91 (s : PPWChart91 B q imag H) : Fintype (s.K →+* ℂ) :=
  Fintype.ofEquiv (Fin 4) (cyEmbEquiv91 s)

theorem cyEmbCard91 (s : PPWChart91 B q imag H) [Fintype (s.K →+* ℂ)] :
    Fintype.card (s.K →+* ℂ) = 4 :=
  (Fintype.card_congr (cyEmbEquiv91 s)).symm.trans (Fintype.card_fin _)

theorem cyFullProduct91 (s : PPWChart91 B q imag H) [Fintype (s.K →+* ℂ)] (z : s.K) :
    cyOrbit91 s.E s.tau z = ∏ f : s.K →+* ℂ, max 1 ‖f z‖ := by
  have eq : (∏ i : Fin 4, max 1 ‖cyEmb91 s i z‖) = ∏ f : s.K →+* ℂ, max 1 ‖f z‖ :=
    Fintype.prod_equiv (cyEmbEquiv91 s) _ _ (fun _ => rfl)
  rw [Fin.prod_univ_four] at eq
  exact eq

/-- This is independent of the chosen Fintype. A canonical one is cyPlaces91 s. -/
theorem cyFullHeights91 (s : PPWChart91 B q imag H) [Fintype (s.K →+* ℂ)] :
    H = {h | ∃ z : s.K, IsIntegral ℤ z ∧
      IntermediateField.adjoin ℚ ({z} : Set s.K) = ⊤ ∧
      h = ∏ f : s.K →+* ℂ, max 1 ‖f z‖} := by
  exact s.heightDef.trans (by simp only [cyFullProduct91 s])

/-- No additional input on cardinality or finiteness of embeddings is required. -/
theorem cyHeights91 (s : PPWChart91 B q imag H) :
    letI := cyPlaces91 s
    H = {h | ∃ z : s.K, IsIntegral ℤ z ∧
      IntermediateField.adjoin ℚ ({z} : Set s.K) = ⊤ ∧
      h = ∏ f : s.K →+* ℂ, max 1 ‖f z‖} := by
  let _ := cyPlaces91 s
  exact cyFullHeights91 s

#print axioms cyHeights91
#print axioms cyEmbInj91
#print axioms cyEmbSurj91
#print axioms cyEmbCard91
#print axioms cyFullProduct91
#print axioms cyFullHeights91
end K91
