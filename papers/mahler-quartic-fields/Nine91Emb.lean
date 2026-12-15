import Nine91Field

/-! All complex embeddings, and the product over them in paper R3 (1). -/
namespace Nine91
noncomputable section
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K] [CharZero K]
variable {B C : ℕ}

def realEmb (F : Data B C K) (i : Fin 4) : K →+* ℝ :=
  let t := F.τ.toRingHom
  if i=0 then F.place else if i=1 then F.place.comp t else
    if i=2 then (F.place.comp t).comp t else ((F.place.comp t).comp t).comp t

def emb (F : Data B C K) (i : Fin 4) : K →+* ℂ :=
  Complex.ofRealHom.comp (realEmb F i)

theorem realEmb_p (F : Data B C K) (bp : 0<B) (cp : 0<C) :
    realEmb F 0 F.p = rho B C ∧ realEmb F 1 F.p = sigma B C ∧
    realEmb F 2 F.p = -rho B C ∧ realEmb F 3 F.p = -sigma B C := by
  refine ⟨F.realP,?_,?_,?_⟩
  · change F.place (F.τ F.p) = _
    rw [F.τp,F.realS]
  · change F.place (F.τ (F.τ F.p)) = _
    rw [F.τp,(tau_action F bp cp).2,map_neg,F.realP]
  · change F.place (F.τ (F.τ (F.τ F.p))) = _
    rw [F.τp,(tau_action F bp cp).2,map_neg,F.τp,map_neg,F.realS]

theorem emb_inj (F : Data B C K) (bp : 0<B) (cp : 0<C) :
    Function.Injective (emb F) := by
  obtain ⟨e0,e1,e2,e3⟩ := realEmb_p F bp cp
  obtain ⟨_,sp,ps⟩ := radical_pos bp cp
  have four (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  intro i j e
  have he : realEmb F i F.p = realEmb F j F.p :=
    Complex.ofReal_injective (congrArg (fun f : K →+* ℂ => f F.p) e)
  rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
    first | rfl | (simp only [e0,e1,e2,e3] at he; linarith only [he,sp,ps])

theorem emb_surj (F : Data B C K) (bp : 0<B) (cp : 0<C) :
    Function.Surjective (emb F) := by
  obtain ⟨e0,e1,e2,e3⟩ := realEmb_p F bp cp
  obtain ⟨dc,_,_,pr,sr⟩ := radicals B C
  have rr : F.r^2 = (B:K)^2+(C:K)^2 := by
    apply F.place.injective
    simp only [map_pow,map_add,map_natCast,F.realR,dc]
  have pp : F.p^2 = F.r^2 + B*F.r := by
    apply F.place.injective
    simp only [map_pow,map_add,map_mul,map_natCast,F.realP,F.realR,pr]
  intro f
  have aux (i : Fin 4) (e : f F.p = (realEmb F i F.p:ℂ)) : ∃ j, emb F j = f := by
    refine ⟨i,?_⟩
    have ep : F.p ∈ equalizer (emb F i) f := e.symm
    exact RingHom.ext (fun z => generates_p F bp cp _ ep z)
  have r := congrArg f rr
  have p := congrArg f pp
  simp only [map_pow,map_add,map_mul,map_natCast] at r p
  have cs : (R B C:ℂ)^2 = (B:ℂ)^2+(C:ℂ)^2 := by exact_mod_cast dc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (r.trans cs.symm) with plus|minus
  · have eq : (f F.p)^2 = (rho B C:ℂ)^2 := by
      rw [p,plus]
      exact_mod_cast pr.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with u|u
    · exact aux 0 (by rw [e0,u])
    · exact aux 2 (by rw [e2,u,Complex.ofReal_neg])
  · have eq : (f F.p)^2 = (sigma B C:ℂ)^2 := by
      rw [p,minus,neg_sq,mul_neg,← sub_eq_add_neg]
      exact_mod_cast sr.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with u|u
    · exact aux 1 (by rw [e1,u])
    · exact aux 3 (by rw [e3,u,Complex.ofReal_neg])

def embEquiv (F : Data B C K) (bp : 0<B) (cp : 0<C) : Fin 4 ≃ (K →+* ℂ) :=
  Equiv.ofBijective (emb F) ⟨emb_inj F bp cp, emb_surj F bp cp⟩

abbrev places (F : Data B C K) (bp : 0<B) (cp : 0<C) : Fintype (K →+* ℂ) :=
  Fintype.ofEquiv (Fin 4) (embEquiv F bp cp)

def mahler [Fintype (K →+* ℂ)] (z : K) : ℝ := ∏ f : K →+* ℂ, max 1 ‖f z‖

theorem mahler_elt [Fintype (K →+* ℂ)] (F : Data B C K) (bp : 0<B) (cp : 0<C)
    (a b c d : ℤ) : mahler (elt F a b c d) = height B C a b c d := by
  let z := elt F a b c d
  have he : (∏ i : Fin 4, max (1:ℝ) |realEmb F i z|) = mahler z := by
    apply Fintype.prod_equiv (embEquiv F bp cp)
    intro i
    change _ = max 1 ‖(realEmb F i z : ℂ)‖
    rw [Complex.norm_real,Real.norm_eq_abs]
  rw [Fin.prod_univ_four] at he
  have ht (x : ℝ) : max 1 |x/4| = Cyclic88.ht4 x := by
    unfold Cyclic88.ht4
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
  change max (1:ℝ) |F.place z| * max 1 |F.place (F.τ z)| *
    max 1 |F.place (F.τ (F.τ z))| * max 1 |F.place (F.τ (F.τ (F.τ z)))| = _ at he
  change mahler z = _
  rw [← he]
  unfold z
  simp only [sig_elt F bp cp,place_elt,neg_neg,Int.cast_neg,ht]
  unfold height Cyclic88.measure4
  ring_nf

def Signed (z w : K) : Prop :=
  ∃ t : K ≃+* K, t z = w ∨ t z = -w

theorem orbit_signed (F : Data B C K) (bp : 0<B) (cp : 0<C) {a b c d : ℤ}
    (o : Cyclic88.sameOrbit (g B) C a b c d) :
    Signed (elt F a b c d) (elt F (g B*C+4) (g B) (g B) (g B)) := by
  induction o with
  | base => exact ⟨RingEquiv.refl K,Or.inl rfl⟩
  | inv _ ih =>
    obtain ⟨t,h⟩ := ih
    rw [← neg_elt,map_neg] at h
    refine ⟨t,?_⟩
    rcases h with e|e
    · exact Or.inr (by rw [←e,neg_neg])
    · exact Or.inl (neg_injective e)
  | rot _ ih =>
    obtain ⟨t,h⟩ := ih
    rw [← sig_elt F bp cp] at h
    exact ⟨F.τ.trans t,h⟩

theorem signed_height [Fintype (K →+* ℂ)] {z w : K} (o : Signed z w) :
    mahler z = mahler w := by
  obtain ⟨t,h⟩ := o
  let e : (K →+* ℂ) ≃ (K →+* ℂ) := {
    toFun := fun f => f.comp t.toRingHom
    invFun := fun f => f.comp t.symm.toRingHom
    left_inv := by
      intro f
      apply RingHom.ext
      intro x
      change f (t (t.symm x)) = f x
      rw [t.apply_symm_apply]
    right_inv := by
      intro f
      apply RingHom.ext
      intro x
      change f (t.symm (t x)) = f x
      rw [t.symm_apply_apply] }
  unfold mahler
  symm
  apply Fintype.prod_equiv e
  intro f
  change _ = max 1 ‖f (t z)‖
  rcases h with h|h
  · rw [h]
  · rw [h,map_neg,norm_neg]

#print axioms embEquiv
#print axioms mahler_elt
#print axioms orbit_signed
#print axioms signed_height
end
end Nine91
