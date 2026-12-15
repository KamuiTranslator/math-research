import BiLink91

/-! S91 R1, Mahler R3 §6. Identity of the four signed factors and the full
product over complex embeddings. The number of embeddings follows from the
fixed-field property of the frame and the placed radicals. -/

noncomputable section
open scoped Classical
namespace K91.BiFrame
variable {K : Type} [Field K] [CharZero K]
variable {F : BiFrame K} {s : Shape} {A B C : ℕ}

/-- Once the first two radicals agree, the equalizer cannot be a proper field. -/
private theorem places_ext (hx : F.x ≠ 0) (hy : F.y ≠ 0) {f g : K →+* ℂ}
    (ex : f F.x = g F.x) (ey : f F.y = g F.y) : f = g := by
  apply RingHom.ext
  intro t
  by_contra ne
  rcases F.proper (f.eqLocusField g) ⟨t,ne⟩ with hX|hY|hZ
  · exact hy (neg_eq_self.mp (F.Xy.symm.trans (hX _ ey)))
  · exact hx (neg_eq_self.mp (F.Yx.symm.trans (hY _ ex)))
  · exact hx (neg_eq_self.mp (F.Zx.symm.trans (hZ _ ex)))

/-- A complex embedding sends a radical to one of the two roots of its square. -/
private theorem placed_sign {x : K} {n : ℕ} {imag : Bool}
    (e : F.place x = root n imag) (σ : K →+* ℂ) :
    σ x = F.place x ∨ σ x = -F.place x := by
  have sq : (Real.sqrt n : ℂ)^2 = (n:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have he : x^2 = ((if imag then -(n:ℤ) else n : ℤ) : K) := by
    apply F.place.injective
    rw [map_pow, e, map_intCast]
    cases imag <;> simp [root,mul_pow,sq,Complex.I_sq]
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, ← map_pow, he, map_intCast, map_intCast]

def places (F : BiFrame K) : Finset (K →+* ℂ) :=
  {F.place, F.place.comp F.X, F.place.comp F.Y, F.place.comp F.Z}

/-- The explicit embeddings exhaust all ring homomorphisms to ℂ. -/
theorem mem_places (p : F.Placed s A B C) (ha : 1 < A) (ab : A < B)
    (σ : K →+* ℂ) : σ ∈ F.places := by
  have hx := (radical (Nat.zero_lt_one.trans ha) p.1).1
  have hy := (radical ((Nat.zero_lt_one.trans ha).trans ab) p.2.1).1
  simp only [places, Finset.mem_insert, Finset.mem_singleton]
  rcases placed_sign p.1 σ with ex|ex <;> rcases placed_sign p.2.1 σ with ey|ey
  · exact Or.inl (places_ext hx hy ex ey)
  · exact Or.inr (Or.inl (places_ext hx hy
      (by rw [RingHom.comp_apply, F.Xx, ex]) (by rw [RingHom.comp_apply, F.Xy, map_neg, ey])))
  · exact Or.inr (Or.inr (Or.inl (places_ext hx hy
      (by rw [RingHom.comp_apply, F.Yx, map_neg, ex]) (by rw [RingHom.comp_apply, F.Yy, ey]))))
  · exact Or.inr (Or.inr (Or.inr (places_ext hx hy
      (by rw [RingHom.comp_apply, F.Zx, map_neg, ex]) (by rw [RingHom.comp_apply, F.Zy, map_neg, ey]))))

@[instance_reducible] def placesFintype (p : F.Placed s A B C) (ha : 1 < A) (ab : A < B) :
    Fintype (K →+* ℂ) := ⟨F.places, mem_places p ha ab⟩

private theorem off_sign {x : K} (hx : x ≠ 0) {f g : K →+* ℂ}
    (h : f x = F.place x) (k : g x = F.place (-x)) : f ≠ g := by
  intro e
  have he : F.place (-x) = F.place x := k.symm.trans ((congrArg (fun σ : K →+* ℂ => σ x) e.symm).trans h)
  exact hx (neg_eq_self.mp (F.place.injective he))

/-- Opposite signs on one nonzero radical separate each of the six pairs. -/
theorem places_distinct (p : F.Placed s A B C) (ha : 1 < A) (ab : A < B) :
    F.place ≠ F.place.comp F.X ∧ F.place ≠ F.place.comp F.Y ∧
    F.place ≠ F.place.comp F.Z ∧ F.place.comp F.X ≠ F.place.comp F.Y ∧
    F.place.comp F.X ≠ F.place.comp F.Z ∧ F.place.comp F.Y ≠ F.place.comp F.Z := by
  have hx := (radical (Nat.zero_lt_one.trans ha) p.1).1
  have hy := (radical ((Nat.zero_lt_one.trans ha).trans ab) p.2.1).1
  exact ⟨off_sign (F:=F) hy rfl (congrArg F.place F.Xy),
    off_sign (F:=F) hx rfl (congrArg F.place F.Yx),
    off_sign (F:=F) hx rfl (congrArg F.place F.Zx),
    off_sign (F:=F) hx (congrArg F.place F.Xx) (congrArg F.place F.Yx),
    off_sign (F:=F) hx (congrArg F.place F.Xx) (congrArg F.place F.Zx),
    off_sign (F:=F) hy (congrArg F.place F.Yy) (congrArg F.place F.Zy)⟩

section
variable [Fintype (K →+* ℂ)]

theorem univ_places (p : F.Placed s A B C) (ha : 1 < A) (ab : A < B) :
    (Finset.univ : Finset (K →+* ℂ)) = F.places := by
  exact Finset.ext (fun σ => iff_of_true (Finset.mem_univ σ) (mem_places p ha ab σ))

theorem card_places (p : F.Placed s A B C) (ha : 1 < A) (ab : A < B) :
    Fintype.card (K →+* ℂ) = 4 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := places_distinct p ha ab
  rw [← Finset.card_univ, univ_places p ha ab, places,
      Finset.card_insert_of_notMem (by simp [h1,h2,h3]),
      Finset.card_insert_of_notMem (by simp [h4,h5]),
      Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]

theorem measure_eq_prod (p : F.Placed s A B C) (ha : 1 < A) (ab : A < B)
    (_bc : B < C) (t : K) :
    F.measure t = ∏ σ : K →+* ℂ, max 1 ‖σ t‖ := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := places_distinct p ha ab
  rw [univ_places p ha ab, places,
      Finset.prod_insert (by simp [h1,h2,h3]),
      Finset.prod_insert (by simp [h4,h5]),
      Finset.prod_insert (by simp [h6]), Finset.prod_singleton]
  simp only [measure, RingHom.comp_apply, mul_assoc]

theorem values_eq_prod (p : F.Placed s A B C) (ha : 1 < A) (ab : A < B)
    (bc : B < C) :
    F.values = {h | ∃ t : K, IsIntegral ℤ t ∧ biGenerates t ∧
      h = ∏ σ : K →+* ℂ, max 1 ‖σ t‖} := by
  simp only [values, measure_eq_prod p ha ab bc]

end

/-- A formulation requiring neither a count nor a finiteness assumption. -/
theorem full_values (p : F.Placed s A B C) (ha : 1 < A) (ab : A < B) (bc : B < C) :
    letI := placesFintype p ha ab
    Fintype.card (K →+* ℂ) = 4 ∧
    F.values = {h | ∃ t : K, IsIntegral ℤ t ∧ biGenerates t ∧
      h = ∏ σ : K →+* ℂ, max 1 ‖σ t‖} := by
  let _ := placesFintype p ha ab
  exact ⟨card_places p ha ab, values_eq_prod p ha ab bc⟩

#print axioms full_values
#print axioms placesFintype
#print axioms places_distinct
#print axioms card_places
#print axioms measure_eq_prod
#print axioms values_eq_prod
end K91.BiFrame
