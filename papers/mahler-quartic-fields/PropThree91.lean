import Both91

/-! KAMUI-MAHLER-FULL-20261215-S91-R1. Proposition 3 for all positive
B,C in the real A=1 family. We use the PPW presentation of LemmaTwo91
and any one complex place. No parity condition or extremal input. -/
noncomputable section
namespace PropThree91
open LemmaTwo91 Nine91 Cyclic88
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
variable {p : Params} {dK : ℕ}

omit [CharZero K] in
private theorem primitive (S : LemmaTwo91.PPW p K dK) : Generates (S.b 2) := by
  intro L h x
  have rat : ∀ a : ℚ, algebraMap ℚ K a ∈ L := by
    intro a
    rw [show algebraMap ℚ K a = (a : K) by simp]
    exact SubfieldClass.ratCast_mem L a
  let M : IntermediateField ℚ K := L.toIntermediateField rat
  have le : IntermediateField.adjoin ℚ ({S.b 2} : Set K) ≤ M :=
    IntermediateField.adjoin_simple_le_iff.mpr h
  rw [S.gen] at le
  exact le (show x ∈ (⊤ : IntermediateField ℚ K) by simp)

private def r (p : Params) : Fin 4 → ℝ :=
  ![R p.B p.C,-R p.B p.C,R p.B p.C,-R p.B p.C]
private def x (p : Params) : Fin 4 → ℝ :=
  ![rho p.B p.C,sigma p.B p.C,-rho p.B p.C,-sigma p.B p.C]
private def y (p : Params) : Fin 4 → ℝ :=
  ![sigma p.B p.C,-rho p.B p.C,-sigma p.B p.C,rho p.B p.C]

private theorem realProd (p : Params) :
    rho p.B p.C * sigma p.B p.C = p.C * R p.B p.C := by
  obtain ⟨dc,_,_,pr,sr⟩ := radicals p.B p.C
  obtain ⟨rp,sp,ps⟩ := radical_pos p.posB p.posC
  have sq : (rho p.B p.C * sigma p.B p.C)^2 = ((p.C:ℝ) * R p.B p.C)^2 := by
    rw [mul_pow,pr,sr,mul_pow]
    linear_combination (R p.B p.C)^2 * dc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact h
  · linarith only [h,mul_pos (sp.trans ps) sp,mul_pos (by exact_mod_cast p.posC : (0:ℝ)<p.C) rp]

private theorem allImages (S : LemmaTwo91.PPW p K dK) (a : p.A=1) (f : K →+* ℂ) :
    ∃ i : Fin 4, f (S.b 1) = (r p i : ℂ) ∧ f (S.b 2) = (x p i : ℂ) ∧
      f (S.b 3) = (y p i : ℂ) := by
  obtain ⟨dc,_,_,pr,sr⟩ := radicals p.B p.C
  have eqD : (R p.B p.C : ℂ)^2 = (p.D:ℂ) := by
    unfold Params.D
    push_cast
    exact_mod_cast dc
  have roots := congrArg f S.root
  have squares := congrArg f S.rho
  have prod := congrArg f S.prod
  simp only [map_pow,map_add,map_mul,map_natCast,a,Int.cast_one,one_mul]
    at roots squares prod
  have aux (i : Fin 4) (hr : f (S.b 1) = (r p i : ℂ))
      (hp : f (S.b 2) = (x p i : ℂ)) :
      ∃ j : Fin 4, f (S.b 1) = (r p j : ℂ) ∧ f (S.b 2) = (x p j : ℂ) ∧
        f (S.b 3) = (y p j : ℂ) := by
    refine ⟨i,hr,hp,?_⟩
    apply mul_left_cancel₀ ((map_ne_zero f).mpr (S.b.ne_zero 2))
    rw [prod,hr,hp]
    have eq : (p.C:ℝ)*r p i = x p i*y p i := by
      fin_cases i <;> simp [r,x,y] <;> nlinarith only [realProd p]
    exact_mod_cast eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (roots.trans eqD.symm) with plus|minus
  · have e : f (S.b 2)^2 = (rho p.B p.C : ℂ)^2 := by
      rw [squares,plus,←eqD]
      exact_mod_cast pr.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact aux 0 plus h
    · exact aux 2 plus (by simpa [x] using h)
  · have e : f (S.b 2)^2 = (sigma p.B p.C : ℂ)^2 := by
      rw [squares,minus,←eqD,mul_neg,←sub_eq_add_neg]
      exact_mod_cast sr.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact aux 1 (by simpa [r] using minus) h
    · exact aux 3 (by simpa [r] using minus) (by simpa [x] using h)

/-- Classify all embeddings by the images of the radicals. The four
automorphisms already yield four distinct embeddings above any place. -/
theorem places (S : LemmaTwo91.PPW p K dK) (a : p.A=1) (v : K →+* ℂ) :
    ∃ E : Fin 4 ≃ (K →+* ℂ), ∀ i, E i (S.b 1) = (r p i : ℂ) ∧
      E i (S.b 2) = (x p i : ℂ) ∧ E i (S.b 3) = (y p i : ℂ) := by
  choose label spec using allImages S a
  have inj : Function.Injective label := by
    intro f g eq
    have he : S.b 2 ∈ f.eqLocusField g := by
      change f (S.b 2) = g (S.b 2)
      rw [(spec f).2.1,(spec g).2.1,eq]
    exact RingHom.ext (fun z => primitive S _ he z)
  let _ : Finite (K →+* ℂ) := Finite.of_injective label inj
  let act := fun t : K ≃ₐ[ℚ] K => v.comp t.toAlgHom.toRingHom
  have ia : Function.Injective act := by
    intro f g eq
    ext z
    exact v.injective (congrArg (fun e : K →+* ℂ => e z) eq)
  have n : Nat.card (K →+* ℂ) = Nat.card (Fin 4) := by
    apply le_antisymm (Nat.card_le_card_of_injective label inj)
    rw [Nat.card_fin,← S.automorphisms]
    exact Nat.card_le_card_of_injective act ia
  let e := Equiv.ofBijective label ((Nat.bijective_iff_injective_and_card label).mpr ⟨inj,n⟩)
  refine ⟨e.symm,fun i => ?_⟩
  have he : label (e.symm i) = i := e.apply_symm_apply i
  simpa only [he] using spec (e.symm i)

/-- Unpack the upper lattice inclusion in Lemma 2. -/
private theorem coordinates (S : LemmaTwo91.PPW p K dK) {z : K} (hz : IsIntegral ℤ z) :
    ∃ a b c d : ℤ, 4*z = (a:K)+b*S.b 1+(c*S.b 2+d*S.b 3) := by
  have h := upper S.b S.h p.kind S.hw z (by rw [S.ints]; exact hz)
  refine AddSubgroup.closure_induction (p := fun w _ =>
    ∃ a b c d : ℤ, w = (a:K)+b*S.b 1+(c*S.b 2+d*S.b 3)) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨1,0,0,0,by simp [S.one]⟩
    · exact ⟨0,1,0,0,by simp⟩
    · exact ⟨0,0,1,0,by simp⟩
    · exact ⟨0,0,0,1,by simp⟩
  · exact ⟨0,0,0,0,by simp⟩
  · rintro _ _ _ _ ⟨a,b,c,d,rfl⟩ ⟨i,j,k,l,rfl⟩
    exact ⟨a+i,b+j,c+k,d+l,by push_cast; ring⟩
  · rintro _ _ ⟨a,b,c,d,rfl⟩
    exact ⟨-a,-b,-c,-d,by push_cast; ring⟩

private theorem generateSum (S : LemmaTwo91.PPW p K dK) (a : p.A=1)
    (E : K →+* ℂ) (er : E (S.b 1) = (R p.B p.C : ℂ))
    (ex : E (S.b 2) = (rho p.B p.C : ℂ)) (ey : E (S.b 3) = (sigma p.B p.C : ℂ))
    (m : ℤ) : Generates ((m:K)+S.b 1+(S.b 2+S.b 3)) := by
  let w := S.b 1 + (S.b 2+S.b 3)
  have px := S.rho
  have py := S.sigma
  have xy := S.prod
  simp only [a,Int.cast_one,one_mul] at px py xy
  have hw : w^2-(p.D:K) = (w+p.C)*2*S.b 1 := by
    unfold w
    linear_combination px + py + 2*xy - S.root
  obtain ⟨rp,sp,ps⟩ := radical_pos p.posB p.posC
  have nn : w+p.C ≠ 0 ∧ S.b 2+S.b 3 ≠ 0 := by
    have hp := sp.trans ps
    have b : ∀ t : ℝ, 0<t → (t:ℂ) ≠ 0 := by
      intro t ht
      exact_mod_cast ht.ne'
    constructor <;> intro e <;> have h := congrArg E e <;>
      simp only [w,map_zero,map_add,map_natCast,er,ex,ey] at h
    · exact b (R p.B p.C + (rho p.B p.C+sigma p.B p.C) + p.C)
        (by positivity) (by push_cast; exact h)
    · exact b (rho p.B p.C + sigma p.B p.C) (by positivity) (by push_cast; exact h)
  intro L h z
  have mem (n : ℕ) : (n:K) ∈ L := by exact_mod_cast L.intCast_mem (n:ℤ)
  have two : (2:K) ∈ L := by simp
  have wl : w ∈ L := by
    have g := L.sub_mem h (L.intCast_mem m)
    rwa [show (m:K)+S.b 1+(S.b 2+S.b 3)-m = w by unfold w; ring] at g
  have rl : S.b 1 ∈ L := by
    have q := L.div_mem (L.sub_mem (L.pow_mem wl 2) (mem p.D))
      (L.mul_mem (L.add_mem wl (mem p.C)) two)
    rw [hw,mul_div_cancel_left₀ _ (mul_ne_zero nn.1 (by norm_num))] at q
    exact q
  have sl : S.b 2+S.b 3 ∈ L := by simpa [w] using L.sub_mem wl rl
  have dl : S.b 2-S.b 3 ∈ L := by
    have e : (2:K)*p.B*S.b 1 = (S.b 2+S.b 3)*(S.b 2-S.b 3) := by
      linear_combination py - px
    have q := L.div_mem (L.mul_mem (L.mul_mem two (mem p.B)) rl) sl
    rwa [e,mul_div_cancel_left₀ _ nn.2] at q
  have xl : S.b 2 ∈ L := by
    have q := L.div_mem (L.add_mem sl dl) two
    rwa [show (S.b 2+S.b 3+(S.b 2-S.b 3))/2 = S.b 2 by ring] at q
  exact primitive S L xl z

variable [Fintype (K →+* ℂ)]

def values (K : Type) [Field K] [Fintype (K →+* ℂ)] : Set ℝ :=
  {u | ∃ z : K, IsIntegral ℤ z ∧ Generates z ∧ mahler z = u}

private theorem scaled (S : LemmaTwo91.PPW p K dK) (a : p.A=1) (v : K →+* ℂ)
    {u : ℝ} (hu : u ∈ values K) :
    ∃ i j k l : ℤ, (k≠0 ∨ l≠0) ∧ height p.B p.C i j k l = u := by
  obtain ⟨E,q⟩ := places S a v
  obtain ⟨z,hz,gen,rfl⟩ := hu
  obtain ⟨i,j,k,l,h⟩ := coordinates S hz
  have e (t : Fin 4) : E t z = (((i:ℝ)+j*r p t+(k*x p t+l*y p t))/4 : ℝ) := by
    have g := congrArg (E t) h
    simp only [map_mul,map_intCast,map_add,map_ofNat,(q t).1,(q t).2.1,(q t).2.2] at g
    push_cast
    linear_combination g/4
  refine ⟨i,j,k,l,?_,?_⟩
  · by_contra! g
    have ze : z ∈ (E 0).eqLocusField (E 2) := by
      change E 0 z = E 2 z
      simp [e,r,g.1,g.2]
    exact (by decide : (0:Fin 4)≠2) (E.injective (RingHom.ext (fun t => gen _ ze t)))
  · have he : (∏ t : Fin 4, ht4 ((i:ℝ)+j*r p t+(k*x p t+l*y p t))) = mahler z := by
      apply Fintype.prod_equiv E
      intro t
      rw [e,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      rfl
    rw [←he,Fin.prod_univ_four]
    simp [height,measure4,r,x,y]
    ring_nf

private theorem candidate (S : LemmaTwo91.PPW p K dK) (a : p.A=1) (v : K →+* ℂ)
    (m : ℤ) :
    unitH (m + R p.B p.C + (rho p.B p.C + sigma p.B p.C)) *
    unitH (m - R p.B p.C + (sigma p.B p.C - rho p.B p.C)) *
    unitH (m + R p.B p.C - (rho p.B p.C + sigma p.B p.C)) *
    unitH (m - R p.B p.C - (sigma p.B p.C - rho p.B p.C)) ∈ values K := by
  obtain ⟨E,q⟩ := places S a v
  have hi (i : Fin 4) : IsIntegral ℤ (S.b i) := by
    change S.b i ∈ ringInts K
    rw [←S.ints]
    exact lower S.b S.h p.kind S.hw (AddSubgroup.subset_closure (Set.mem_range_self i))
  let z := (m:K)+S.b 1+(S.b 2+S.b 3)
  refine ⟨z,((isIntegral_intCast m).add (hi 1)).add ((hi 2).add (hi 3)),
    generateSum S a (E 0) (q 0).1 (q 0).2.1 (q 0).2.2 m,?_⟩
  have he : (∏ t : Fin 4, unitH ((m:ℝ)+r p t+(x p t+y p t))) = mahler z := by
    apply Fintype.prod_equiv E
    intro t
    have e : E t z = ((m:ℝ)+r p t+(x p t+y p t) : ℝ) := by
      simp only [z,map_add,map_intCast,(q t).1,(q t).2.1,(q t).2.2]
      push_cast
      rfl
    rw [e,Complex.norm_real,Real.norm_eq_abs]
    rfl
  rw [←he,Fin.prod_univ_four]
  simp [r,x,y]
  ring_nf

theorem finiteBelow (S : LemmaTwo91.PPW p K dK) (a : p.A=1) (v : K →+* ℂ) (T : ℝ) :
    (values K ∩ Set.Iic T).Finite := by
  let I : Set ℤ := Set.Icc ⌈-(4*T)⌉ ⌊4*T⌋
  let f := fun w : ℤ × ℤ × ℤ × ℤ => height p.B p.C w.1 w.2.1 w.2.2.1 w.2.2.2
  have fin : I.Finite := Set.finite_Icc _ _
  apply ((fin.prod (fin.prod (fin.prod fin))).image f).subset
  rintro u ⟨hu,ht⟩
  obtain ⟨i,j,k,l,_,rfl⟩ := scaled S a v hu
  obtain ⟨dc,_,_,pr,sr⟩ := radicals p.B p.C
  have hb : 1 ≤ (p.B:ℝ) := by exact_mod_cast (show 1 ≤ p.B from p.posB)
  have hr : 1 ≤ (R p.B p.C)^2 := by nlinarith [sq_nonneg (p.C:ℝ)]
  obtain ⟨small,b⟩ := Box90.bounded (p:=rho p.B p.C) (s:=sigma p.B p.C)
    (a:=i) (b:=j) (c:=k) (d:=l) hr (by linarith only [pr,sr]) (Set.mem_Iic.mp ht)
  have mem (n : ℤ) (h : (n:ℝ)^2 ≤ (4*T)^2) : n ∈ I :=
    ⟨Int.ceil_le.mpr (by nlinarith only [b,h]),Int.le_floor.mpr (by nlinarith only [b,h])⟩
  have h1 := sq_nonneg (i:ℝ)
  have h2 := sq_nonneg (j:ℝ)
  have h3 := sq_nonneg (k:ℝ)
  have h4 := sq_nonneg (l:ℝ)
  exact ⟨(i,j,k,l),⟨mem i (by linarith only [small,h2,h3,h4]),
    mem j (by linarith only [small,h1,h3,h4]),mem k (by linarith only [small,h1,h2,h4]),
    mem l (by linarith only [small,h1,h2,h3])⟩,rfl⟩

theorem attained (S : LemmaTwo91.PPW p K dK) (a : p.A=1) (v : K →+* ℂ) :
    IsLeast (values K) (sInf (values K)) := by
  obtain ⟨T,h⟩ : (values K).Nonempty := ⟨_,candidate S a v 0⟩
  have fin := finiteBelow S a v T
  have ne := fin.toFinset_nonempty.mpr ⟨T,h,Set.mem_Iic.mpr le_rfl⟩
  let t := fin.toFinset.min' ne
  have ht : t ∈ values K ∩ Set.Iic T := fin.mem_toFinset.mp (Finset.min'_mem _ ne)
  have mn : IsLeast (values K) t := by
    refine ⟨ht.1,?_⟩
    intro u hu
    rcases le_total u T with l|l
    · exact Finset.min'_le _ u (fin.mem_toFinset.mpr ⟨hu,Set.mem_Iic.mpr l⟩)
    · exact (show t≤T from ht.2).trans l
  rw [mn.csInf_eq]
  exact mn

/-- R3 Proposition 3. The infimum over all integral generators is attained,
and lies in the asserted interval. The sole marked place may be arbitrary. -/
theorem proposition3 (S : LemmaTwo91.PPW p K dK) (a : p.A=1) (v : K →+* ℂ)
    (range : 64*(p.B:ℝ)^2 ≤ R p.B p.C) :
    IsLeast (values K) (sInf (values K)) ∧
    R p.B p.C * (p.B:ℝ)^2 / 576 ≤ sInf (values K) ∧
    sInf (values K) ≤ 36 * (R p.B p.C * (p.B:ℝ)^2) := by
  have mn := attained S a v
  have hb : 1 ≤ (p.B:ℝ) := by exact_mod_cast (show 1 ≤ p.B from p.posB)
  obtain ⟨_,p0,s0,pr,sr⟩ := radicals p.B p.C
  refine ⟨mn,?_,?_⟩
  · obtain ⟨i,j,k,l,nz,e⟩ := scaled S a v mn.1
    have h : R p.B p.C * (p.B:ℝ)^2 ≤ 576 * height p.B p.C i j k l :=
      radicalHeight hb range p0 s0 pr sr (i:ℝ) nz
    linarith only [h,e]
  · exact (mn.2 (candidate S a v ⌊R p.B p.C⌋)).trans
      (upperRadical hb range p0 s0 pr sr (by linarith [Int.lt_floor_add_one (R p.B p.C)])
        (Int.floor_le _))

#print axioms places
#print axioms finiteBelow
#print axioms attained
#print axioms proposition3
#check proposition3
end PropThree91
