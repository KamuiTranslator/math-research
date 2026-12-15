import Nine91

/-! Paper R3 §7, the field and its integral basis.
    See Paudel–Petersen–Wang §2.2, p. 6, A=1. -/
namespace Nine91
noncomputable section
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K] [CharZero K]

/-- A root of a monic nonconstant integer polynomial. -/
def Integral (t : K) : Prop :=
  ∃ n : ℕ, 0<n ∧ ∃ u : ℕ → ℤ,
    t^n + ∑ i ∈ Finset.range n, (u i : K) * t^i = 0

/-- In characteristic zero every subfield contains ℚ. -/
def Generates (t : K) : Prop :=
  ∀ L : Subfield K, t ∈ L → ∀ x : K, x ∈ L

def span4 (z u v w : K) : Prop :=
  ∃ i j k l : ℤ, z = (i:K) + j*u + k*v + l*w

def HW (B C : ℕ) (r p s z : K) : Prop :=
  (B%4=0 ∧
    ((C%4=1 ∧ span4 z ((1+r)/2) ((1+r+p+s)/4) ((1-r+p-s)/4)) ∨
     (C%4=3 ∧ span4 z ((1+r)/2) ((1+r+p-s)/4) ((1-r+p+s)/4)))) ∨
  (B%4=2 ∧ span4 z ((1+r)/2) ((p+s)/2) ((p-s)/2))

/-- The marked real cyclic quartic, specialized to A=1, even B and odd C.
    Its only nontrivial proper subfield is ℚ(r).
    The last field uses the raw Hudson–Williams generators, *before*
    their coordinates, congruences or any height comparisons are computed. -/
structure Data (B C : ℕ) (K : Type*) [Field K] [CharZero K] where
  r : K
  p : K
  s : K
  place : K →+* ℝ
  realR : place r = R B C
  realP : place p = rho B C
  realS : place s = sigma B C
  τ : K ≃+* K
  τp : τ p = s
  proper : ∀ L : Subfield K, (∃ y : K, y ∉ L) →
    ∀ x ∈ L, ∀ M : Subfield K, r ∈ M → x ∈ M
  integers : ∀ z : K, Integral z ↔ HW B C r p s z

variable {B C : ℕ}

def elt (F : Data B C K) (a b c d : ℤ) : K :=
  ((a:K) + b*F.r + (c*F.p + d*F.s))/4

theorem hw_iff (F : Data B C K) (z : K) :
    HW B C F.r F.p F.s z ↔ ∃ a b c d : ℤ, basis B C a b c d ∧ z = elt F a b c d := by
  constructor
  · rintro (⟨b,⟨c,i,j,k,l,rfl⟩|⟨c,i,j,k,l,rfl⟩⟩|⟨b,i,j,k,l,rfl⟩)
    · refine ⟨_,_,_,_,Or.inl ⟨b,Or.inl ⟨c,i,j,k,l,rfl,rfl,rfl,rfl⟩⟩,?_⟩
      unfold elt
      push_cast
      ring
    · refine ⟨_,_,_,_,Or.inl ⟨b,Or.inr ⟨c,i,j,k,l,rfl,rfl,rfl,rfl⟩⟩,?_⟩
      unfold elt
      push_cast
      ring
    · refine ⟨_,_,_,_,Or.inr ⟨b,i,j,k,l,rfl,rfl,rfl,rfl⟩,?_⟩
      unfold elt
      push_cast
      ring
  · rintro ⟨a,b,c,d,(⟨hb,⟨hc,i,j,k,l,rfl,rfl,rfl,rfl⟩|⟨hc,i,j,k,l,rfl,rfl,rfl,rfl⟩⟩|
      ⟨hb,i,j,k,l,rfl,rfl,rfl,rfl⟩),rfl⟩
    · refine Or.inl ⟨hb,Or.inl ⟨hc,i,j,k,l,?_⟩⟩
      unfold elt
      push_cast
      ring
    · refine Or.inl ⟨hb,Or.inr ⟨hc,i,j,k,l,?_⟩⟩
      unfold elt
      push_cast
      ring
    · refine Or.inr ⟨hb,i,j,k,l,?_⟩
      unfold elt
      push_cast
      ring

/-- Equalizers of embeddings are subfields. -/
def equalizer {L : Type*} [Field L] (f h : K →+* L) : Subfield K where
  carrier := {z | f z = h z}
  zero_mem' := by change f 0 = h 0; simp
  one_mem' := by change f 1 = h 1; simp
  add_mem' := by
    intro x y hx hy
    change f x = h x at hx
    change f y = h y at hy
    change f (x+y) = h (x+y)
    rw [map_add,map_add,hx,hy]
  mul_mem' := by
    intro x y hx hy
    change f x = h x at hx
    change f y = h y at hy
    change f (x*y) = h (x*y)
    rw [map_mul,map_mul,hx,hy]
  neg_mem' := by
    intro x hx
    change f x = h x at hx
    change f (-x) = h (-x)
    rw [map_neg,map_neg,hx]
  inv_mem' := by
    intro x hx
    change f x = h x at hx
    change f x⁻¹ = h x⁻¹
    rw [map_inv₀,map_inv₀,hx]

theorem radical_pos (bp : 0<B) (cp : 0<C) :
    0<R B C ∧ 0<sigma B C ∧ sigma B C < rho B C := by
  obtain ⟨dc,p0,s0,pr,sr⟩ := radicals B C
  have rp : 0<R B C := by unfold R; positivity
  have bp' : (0:ℝ)<B := by positivity
  have br : (B:ℝ)<R B C := by nlinarith [show (0:ℝ)<C by positivity]
  exact ⟨rp,by nlinarith [mul_lt_mul_of_pos_right br rp],by nlinarith [mul_pos bp' rp]⟩

theorem tau_action (F : Data B C K) (bp : 0<B) (cp : 0<C) :
    F.τ F.r = -F.r ∧ F.τ F.s = -F.p := by
  obtain ⟨dc,p0,s0,pr,sr⟩ := radicals B C
  obtain ⟨rp,sp,ps⟩ := radical_pos bp cp
  have p2 : F.p^2 = ((B:K)^2+(C:K)^2) + B*F.r := by
    apply F.place.injective
    simp only [map_pow,map_add,map_mul,map_natCast,F.realP,F.realR]
    linarith
  have s2 : F.s^2 = ((B:K)^2+(C:K)^2) - B*F.r := by
    apply F.place.injective
    simp only [map_pow,map_add,map_sub,map_mul,map_natCast,F.realS,F.realR]
    linarith
  have t := congrArg F.τ p2
  simp only [map_pow,map_add,map_mul,map_natCast,F.τp] at t
  have tr : F.τ F.r = -F.r := by
    apply mul_left_cancel₀ (by exact_mod_cast bp.ne' : (B:K)≠0)
    linear_combination s2 - t
  have prod : F.p*F.s = (C:K)*F.r := by
    apply F.place.injective
    simp only [map_mul,map_natCast,F.realP,F.realS,F.realR]
    have sq : (rho B C * sigma B C)^2 = ((C:ℝ) * R B C)^2 := by
      rw [mul_pow,pr,sr,mul_pow]
      linear_combination (R B C)^2 * dc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
    · exact h
    · linarith only [h,mul_pos (sp.trans ps) sp,mul_pos (by positivity : (0:ℝ)<C) rp]
  have tp := congrArg F.τ prod
  simp only [map_mul,map_natCast,tr,F.τp] at tp
  have sn : F.s ≠ 0 := by
    intro z
    rw [← F.realS,z,map_zero] at sp
    exact lt_irrefl _ sp
  refine ⟨tr,mul_left_cancel₀ sn ?_⟩
  linear_combination tp + prod

theorem sig_elt (F : Data B C K) (bp : 0<B) (cp : 0<C) (a b c d : ℤ) :
    F.τ (elt F a b c d) = elt F a (-b) (-d) c := by
  obtain ⟨u,v⟩ := tau_action F bp cp
  unfold elt
  simp only [map_div₀,map_ofNat,map_add,map_mul,map_intCast,F.τp,u,v]
  push_cast
  ring

theorem neg_elt (F : Data B C K) (a b c d : ℤ) :
    -(elt F a b c d) = elt F (-a) (-b) (-c) (-d) := by
  unfold elt
  push_cast
  ring

theorem move_iff (F : Data B C K) (bp : 0<B) (cp : 0<C) (z : K) :
    Generates z ↔ F.τ (F.τ z) ≠ z := by
  obtain ⟨tr,ts⟩ := tau_action F bp cp
  obtain ⟨_,sp,ps⟩ := radical_pos bp cp
  let M := equalizer (F.τ.toRingHom.comp F.τ.toRingHom) (RingHom.id K)
  have rm : F.r ∈ M := by
    change F.τ (F.τ F.r) = F.r
    rw [tr,map_neg,tr,neg_neg]
  constructor
  · intro gen fix
    have pm := gen M fix F.p
    change F.τ (F.τ F.p) = F.p at pm
    rw [F.τp,ts] at pm
    have v := congrArg F.place pm
    rw [map_neg,F.realP] at v
    linarith
  · intro moved L zl x
    by_contra xl
    exact moved (F.proper L ⟨x,xl⟩ z zl M rm)

theorem generates_p (F : Data B C K) (bp : 0<B) (cp : 0<C) : Generates F.p := by
  apply (move_iff F bp cp _).mpr
  intro e
  rw [F.τp,(tau_action F bp cp).2] at e
  have v := congrArg F.place e
  rw [map_neg,F.realP] at v
  obtain ⟨_,sp,ps⟩ := radical_pos bp cp
  linarith

theorem place_elt (F : Data B C K) (a b c d : ℤ) :
    F.place (elt F a b c d) =
      ((a:ℝ) + b*R B C + (c*rho B C + d*sigma B C))/4 := by
  unfold elt
  simp only [map_div₀,map_ofNat,map_add,map_mul,map_intCast,F.realR,F.realP,F.realS]

theorem fixed_iff (F : Data B C K) (bp : 0<B) (cp : 0<C) (a b c d : ℤ) :
    F.τ (F.τ (elt F a b c d)) = elt F a b c d ↔ c=0 ∧ d=0 := by
  rw [sig_elt F bp cp,sig_elt F bp cp,neg_neg]
  constructor
  · intro e
    have ea := congrArg F.place e
    have eb := congrArg F.place (congrArg F.τ e)
    simp only [sig_elt F bp cp,place_elt,neg_neg,Int.cast_neg] at ea eb
    obtain ⟨_,sp,ps⟩ := radical_pos bp cp
    have nz : rho B C ^ 2 + sigma B C ^ 2 ≠ 0 := by positivity
    have cz : (c:ℝ)=0 := by
      apply mul_right_cancel₀ nz
      linear_combination (-2 * rho B C)*ea + (-2 * sigma B C)*eb
    have dz : (d:ℝ)=0 := by
      apply mul_right_cancel₀ nz
      linear_combination (-2 * sigma B C)*ea + (2 * rho B C)*eb
    exact ⟨by exact_mod_cast cz,by exact_mod_cast dz⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem generates_iff (F : Data B C K) (bp : 0<B) (cp : 0<C) (a b c d : ℤ) :
    Generates (elt F a b c d) ↔ c≠0 ∨ d≠0 := by
  rw [move_iff F bp cp,ne_eq,fixed_iff F bp cp]
  omega

theorem coords_inj (F : Data B C K) (bp : 0<B) (cp : 0<C)
    {a b c d i j k l : ℤ} (e : elt F a b c d = elt F i j k l) :
    a=i ∧ b=j ∧ c=k ∧ d=l := by
  have z : elt F (a-i) (b-j) (c-k) (d-l) = 0 := by
    rw [← sub_eq_zero] at e
    unfold elt at *
    push_cast
    linear_combination e
  have cd := (fixed_iff F bp cp (a-i) (b-j) (c-k) (d-l)).mp (by rw [z,map_zero,map_zero])
  obtain ⟨rfl,rfl⟩ : c=k ∧ d=l := by omega
  have ea := congrArg F.place e
  have eb := congrArg F.place (congrArg F.τ e)
  simp only [sig_elt F bp cp,place_elt,Int.cast_neg] at ea eb
  have za : (a:ℝ) = i := by linear_combination 2*ea + 2*eb
  have zb : (b:ℝ) = j := by
    apply mul_right_cancel₀ (radical_pos bp cp).1.ne'
    linear_combination 2*ea - 2*eb
  exact ⟨by exact_mod_cast za,by exact_mod_cast zb,rfl,rfl⟩

theorem integral_iff (F : Data B C K) (bp : 0<B) (cp : 0<C) (a b c d : ℤ) :
    Integral (elt F a b c d) ↔ basis B C a b c d := by
  rw [F.integers,hw_iff]
  constructor
  · rintro ⟨i,j,k,l,ok,e⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := coords_inj F bp cp e
    exact ok
  · exact fun ok => ⟨a,b,c,d,ok,rfl⟩

theorem integral_line (F : Data B C K) (bp : 0<B) (be : B%2=0) (co : C%2=1)
    (a k : ℤ) :
    Integral (elt F a k k k) ↔ g B ∣ k ∧ 4 ∣ a - (C:ℤ)*k := by
  rw [integral_iff F bp (by omega),line_iff be co]

#print axioms hw_iff
#print axioms tau_action
#print axioms move_iff
#print axioms generates_iff
#print axioms coords_inj
#print axioms integral_iff
#print axioms integral_line
end
end Nine91
