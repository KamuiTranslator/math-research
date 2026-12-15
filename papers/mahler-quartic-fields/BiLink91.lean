import Interface91
import BiInj91
import BiReal91
import BiImag91
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! S91 R1. Mahler R3 §6. The inputs on biquadratic fields are the
    Klein-four action and quadratic subfields, plus Paudel–Petersen–Wang
    arXiv:2510.00295v1 §2.1, pp. 5–6. We use their denominator alternatives
    after reordering the three radicals and discard congruence restrictions.
    In particular we do not presume the height of any generator. -/
noncomputable section
namespace K91
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [CharZero K]

/-- A characteristic-zero element generates when no proper subfield contains it. -/
def biGenerates (t : K) : Prop :=
  ∀ L : Subfield K, t ∈ L → ∀ u : K, u ∈ L

def biLin (x y z : K) (a b c d : ℚ) : K := (a:K) + b*x + c*y + d*z

/-- Signed radical basis. The fixed-field condition expresses the classical
    list of proper intermediate fields of a biquadratic extension.
    The last field is precisely the denominator information of PPW §2.1. -/
structure BiFrame (K : Type) [Field K] [CharZero K] where
  x : K
  y : K
  z : K
  place : K →+* ℂ
  X : K →+* K
  Y : K →+* K
  Z : K →+* K
  Xx : X x = x
  Xy : X y = -y
  Xz : X z = -z
  Yx : Y x = -x
  Yy : Y y = y
  Yz : Y z = -z
  Zx : Z x = -x
  Zy : Z y = -y
  Zz : Z z = z
  proper : ∀ L : Subfield K, (∃ u : K, u ∉ L) →
    (∀ t ∈ L, X t = t) ∨ (∀ t ∈ L, Y t = t) ∨ (∀ t ∈ L, Z t = t)
  integers : ∀ t : K, IsIntegral ℤ t → ∃ a b c d e : ℤ, (e=2 ∨ e=4) ∧
    t = biLin x y z (a/e) (b/e) (c/e) (d/e)

namespace BiFrame

theorem quarter (F : BiFrame K) {t : K} (ht : IsIntegral ℤ t) :
    ∃ a b c d : ℤ, t = biLin F.x F.y F.z (a/4) (b/4) (c/4) (d/4) := by
  obtain ⟨a,b,c,d,e,h,he⟩ := F.integers t ht
  rcases h with rfl | rfl
  · refine ⟨2*a,2*b,2*c,2*d,?_⟩
    rw [he]
    push_cast
    congr 1 <;> ring
  · exact ⟨a,b,c,d,by simpa using he⟩

private theorem two_terms {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : K →+* K) (su : σ u = u) (sv : σ v = -v)
    {r s : ℚ} (h : (r:K)*u + s*v = 0) : r=0 ∧ s=0 := by
  have e := congrArg σ h
  simp only [map_add,map_mul,map_ratCast,map_zero,su,sv] at e
  have hr : (r:K)*u=0 := by linear_combination (h+e)/2
  have hs : (s:K)*v=0 := by linear_combination (h-e)/2
  exact ⟨by exact_mod_cast (mul_eq_zero.mp hr).resolve_right hu,
         by exact_mod_cast (mul_eq_zero.mp hs).resolve_right hv⟩

private theorem moves {t u : K} (g : biGenerates t)
    (σ : K →+* K) (hs : σ u = -u) (hu : u ≠ 0) : σ t ≠ t := by
  intro e
  have m : σ u = u := g (σ.eqLocusField (RingHom.id K)) e u
  exact hu (neg_eq_self.mp (hs.symm.trans m))

/-- A generator must have at least two nonzero radical coefficients.
    Conversely two such coefficients rule out every proper subfield. -/
theorem primitive_iff (F : BiFrame K) (hx : F.x ≠ 0) (hy : F.y ≠ 0) (hz : F.z ≠ 0)
    (a b c d : ℚ) :
    biGenerates (biLin F.x F.y F.z a b c d) ↔
      (c ≠ 0 ∨ d ≠ 0) ∧ (b ≠ 0 ∨ d ≠ 0) ∧ (b ≠ 0 ∨ c ≠ 0) := by
  constructor
  · intro g
    refine ⟨?_,?_,?_⟩
    · by_contra! e
      apply moves g F.X F.Xy hy
      simp [biLin, e.1, e.2, F.Xx]
    · by_contra! e
      apply moves g F.Y F.Yx hx
      simp [biLin, e.1, e.2, F.Yy]
    · by_contra! e
      apply moves g F.Z F.Zx hx
      simp [biLin, e.1, e.2, F.Zz]
  · rintro ⟨cd,bd,bc⟩ L h u
    by_contra hu
    rcases F.proper L ⟨u,hu⟩ with X|Y|Z
    · have e := X _ h
      simp only [biLin,map_add,map_mul,map_ratCast,F.Xx,F.Xy,F.Xz] at e
      obtain ⟨hc,hd⟩ := two_terms hy hz F.Y F.Yy F.Yz (r:=c) (s:=d)
        (by linear_combination -e/2)
      exact cd.elim (· hc) (· hd)
    · have e := Y _ h
      simp only [biLin,map_add,map_mul,map_ratCast,F.Yx,F.Yy,F.Yz] at e
      obtain ⟨hb,hd⟩ := two_terms hx hz F.X F.Xx F.Xz (r:=b) (s:=d)
        (by linear_combination -e/2)
      exact bd.elim (· hb) (· hd)
    · have e := Z _ h
      simp only [biLin,map_add,map_mul,map_ratCast,F.Zx,F.Zy,F.Zz] at e
      obtain ⟨hb,hc⟩ := two_terms hx hy F.X F.Xx F.Xy (r:=b) (s:=c)
        (by linear_combination -e/2)
      exact bc.elim (· hb) (· hc)

#print axioms quarter
#print axioms primitive_iff

def root (n : ℕ) (imag : Bool) : ℂ :=
  if imag then (Real.sqrt n : ℂ) * Complex.I else Real.sqrt n

def Placed (F : BiFrame K) (s : Shape) (A B C : ℕ) : Prop :=
  F.place F.x = root A (decide (s=.neg)) ∧
  F.place F.y = root B (decide (s=.neg ∨ s=.mixed)) ∧
  F.place F.z = root C (decide (s=.mixed))

/-- Each radical is a nonzero algebraic integer, by its actual square. -/
theorem radical {F : BiFrame K} {x : K} {n : ℕ} {imag : Bool}
    (hn : 0<n) (e : F.place x = root n imag) : x ≠ 0 ∧ IsIntegral ℤ x := by
  have sq : (Real.sqrt n : ℂ)^2 = (n:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have he : x^2 = ((if imag then -(n:ℤ) else n : ℤ) : K) := by
    apply F.place.injective
    rw [map_pow, e, map_intCast]
    cases imag <;> simp [root,mul_pow,sq,Complex.I_sq]
  constructor
  · intro hx
    rw [hx] at he
    cases imag <;> simp [hn.ne'] at he
    exact (show (n:K) ≠ 0 by exact_mod_cast hn.ne') he.symm
  · apply IsIntegral.of_pow (by decide : 0<2)
    rw [he]
    exact isIntegral_intCast _

theorem integerLin (F : BiFrame K) (hx : IsIntegral ℤ F.x)
    (hy : IsIntegral ℤ F.y) (hz : IsIntegral ℤ F.z) (a b c d : ℤ) :
    IsIntegral ℤ (biLin F.x F.y F.z a b c d) := by
  simp only [biLin,Rat.cast_intCast]
  exact (((isIntegral_intCast a).add ((isIntegral_intCast b).mul hx)).add
    ((isIntegral_intCast c).mul hy)).add ((isIntegral_intCast d).mul hz)

def measure (F : BiFrame K) (t : K) : ℝ :=
  (max 1 ‖F.place t‖ * max 1 ‖F.place (F.X t)‖) *
  (max 1 ‖F.place (F.Y t)‖ * max 1 ‖F.place (F.Z t)‖)

def values (F : BiFrame K) : Set ℝ :=
  {h | ∃ t : K, IsIntegral ℤ t ∧ biGenerates t ∧ h = F.measure t}

#print axioms radical
#print axioms integerLin
end BiFrame

/-- General PPW input, indexed by ordered *absolute* radicands.
The signs are positive throughout the real rows, (--+) for neg, (+--) for mixed.
The squareclass relation uses the gcd of A and B. The field invariant quad
lists absolute squarefree radicands of the quadratic subfields, unordered. -/
structure BiPPW {κ : Type*} (P : κ → Prop) (D : κ → ℝ) (heights : κ → Set ℝ)
    (s : Shape) where
  field : ℕ → ℕ → ℕ → κ
  quad : κ → Finset ℕ
  classify : ∀ A B C : ℕ, 1 < A → A < B → B < C →
    Squarefree A → Squarefree B → Squarefree C → A*B=C*(A.gcd B)^2 →
    P (field A B C) ∧ quad (field A B C) = {A,B,C} ∧
    (∃ k : ℝ, (k = 1 ∨ k = 16 ∨ k = 64) ∧ D (field A B C) = k*A*B*C) ∧
    (∃ (K : Type) (_ : Field K) (_ : CharZero K) (F : BiFrame K),
      F.Placed s A B C ∧ heights (field A B C) = F.values)

namespace BiFrame

def signs (a b c d : ℂ) : ℝ :=
  (max 1 ‖a+b+c+d‖ * max 1 ‖a+b-c-d‖) *
  (max 1 ‖a-b+c-d‖ * max 1 ‖a-b-c+d‖)

theorem measure_lin (F : BiFrame K) (a b c d : ℚ) :
    F.measure (biLin F.x F.y F.z a b c d) =
    signs a (b*F.place F.x) (c*F.place F.y) (d*F.place F.z) := by
  simp only [biLin,measure,signs,map_ratCast,map_mul,map_add,map_neg,
    F.Xx,F.Xy,F.Xz,F.Yx,F.Yy,F.Yz,F.Zx,F.Zy,F.Zz,mul_neg,sub_eq_add_neg]

private theorem signsReal (a b c d : ℝ) :
    signs a b c d = brH a b c d := by
  simp only [signs,brH,brFactor,←Complex.ofReal_add,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

private theorem factor (z : ℂ) : max 1 ‖z‖ = biComplexH z.re z.im := by
  simp only [biComplexH,Complex.norm_def,Complex.normSq_apply,pow_two]

private theorem signsNeg (a b c d : ℝ) :
    signs a (b*Complex.I) (c*Complex.I) d = biPairedH a d b c := by
  simp only [signs,factor,biPairedH,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,add_zero,sub_zero,zero_add,zero_sub]
  ring_nf

private theorem signsMixed (a b c d : ℝ) :
    signs a b (c*Complex.I) (d*Complex.I) = biPairedH a b c d := by
  simp only [signs,factor,biPairedH,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,add_zero,sub_zero,zero_add,zero_sub]
  ring_nf

def chart (s : Shape) : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  match s with
  | .low => lowH
  | .high => highH
  | .neg => negH
  | .mixed => mixedH

theorem measure_chart {F : BiFrame K} {s : Shape} {l v : ℕ}
    (p : F.Placed s (biA s l v) (biB s l v) (biC s l v)) (a b c d : ℚ) :
    F.measure (biLin F.x F.y F.z a b c d) = chart s l v a b c d := by
  rw [measure_lin,p.1,p.2.1,p.2.2]
  cases s <;> simp [root,biA,biB,biC,chart,lowH,highH,negH,mixedH,
    ←Complex.ofReal_ratCast,←Complex.ofReal_mul,←mul_assoc,signsReal,
    signsNeg,signsMixed,←add_assoc,show (2:ℝ)=1+1 by norm_num]


private theorem upperChart (s : Shape) {l v : ℕ} (h : BiOK l v) :
    ∃ a b c d : ℤ, b ≠ 0 ∧ c ≠ 0 ∧
      chart s l v a b c d ≤ 256 * amount s ((l:ℝ)*v^2+1) := by
  have hv : (v:ℤ) ≠ 0 := by have := h.2.1; omega
  cases s
  · refine ⟨(l:ℤ)*v^2+1,v,v,1,hv,hv,?_⟩
    simpa [chart,amount] using lowUpper h
  · refine ⟨0,v,1,0,hv,one_ne_zero,?_⟩
    simpa [chart,amount] using highUpper h
  · refine ⟨0,v,1,0,hv,one_ne_zero,?_⟩
    simpa [chart,amount] using negUpper h
  · refine ⟨0,1,1,0,one_ne_zero,one_ne_zero,?_⟩
    simpa [chart,amount] using mixedUpper h

private theorem lowerChart (s : Shape) {l v : ℕ} (h : BiOK l v)
    (a b c d : ℤ) (nz : c ≠ 0 ∨ d ≠ 0) :
    amount s ((l:ℝ)*v^2+1) ≤ 256 * chart s l v (a/4) (b/4) (c/4) (d/4) := by
  cases s
  · exact lowLower h a b c d nz
  · exact highLower h a b c d nz
  · exact negLower h a b c d nz
  · exact mixedLower h a b c d nz

/-- The lower bound covers every primitive integral element. The upper
    bound exhibits a primitive algebraic integer before taking the infimum. -/
theorem bounds {F : BiFrame K} {s : Shape} {l v : ℕ} (h : BiOK l v)
    (p : F.Placed s (biA s l v) (biB s l v) (biC s l v)) :
    let m := (l:ℝ)*v^2+1
    amount s m ≤ 256 * sInf F.values ∧ sInf F.values ≤ 256 * amount s m := by
  intro m
  obtain ⟨ha,ab,bc,_⟩ := biRadSpec s h
  have pos := Nat.zero_lt_one.trans ha
  obtain ⟨nx,ix⟩ := radical pos p.1
  obtain ⟨ny,iy⟩ := radical (pos.trans ab) p.2.1
  obtain ⟨nz,iz⟩ := radical ((pos.trans ab).trans bc) p.2.2
  have gen := F.primitive_iff nx ny nz
  have lo : ∀ u ∈ F.values, amount s m / 256 ≤ u := by
    rintro u ⟨t,ht,hg,rfl⟩
    obtain ⟨a,b,c,d,rfl⟩ := F.quarter ht
    have hn := ((gen _ _ _ _).mp hg).1
    have nd : c ≠ 0 ∨ d ≠ 0 := by
      by_contra! e
      simp [e.1,e.2] at hn
    rw [measure_chart p]
    push_cast
    linarith only [lowerChart s h a b c d nd]
  obtain ⟨a,b,c,d,hb,hc,hu⟩ := upperChart s h
  have gu : biGenerates (biLin F.x F.y F.z a b c d) := by
    have bq : (b:ℚ) ≠ 0 := by exact_mod_cast hb
    have cq : (c:ℚ) ≠ 0 := by exact_mod_cast hc
    exact (gen _ _ _ _).mpr ⟨Or.inl cq, Or.inl bq, Or.inl bq⟩
  have mem : chart s l v a b c d ∈ F.values := by
    refine ⟨_,F.integerLin ix iy iz a b c d,gu,?_⟩
    rw [measure_chart p]
    push_cast
    rfl
  exact ⟨by linarith only [le_csInf ⟨_,mem⟩ lo],(csInf_le ⟨_,lo⟩ mem).trans hu⟩

#print axioms measure_chart
#print axioms bounds
end BiFrame

/-- R3 §6 for all four signatures. Only the ordered squarefree triples
    certified in biRadSpec are passed to the classical classification.
    Injectivity is obtained by recovering parameters from quadratic subfields. -/
def biBoundOfPPW {κ : Type*} {P : κ → Prop} {D : κ → ℝ}
    {heights : κ → Set ℝ} {s : Shape} (h : BiPPW P D heights s) :
    BiBound P D (fun i => sInf (heights i)) s := by
  let spec := fun {l v : ℕ} (p : BiOK l v) =>
    let ⟨ha,ab,bc,fa,fb,fc,rel,_⟩ := biRadSpec s p
    h.classify _ _ _ ha ab bc fa fb fc rel
  refine ⟨fun x => h.field (biA s x.1 x.2) (biB s x.1 x.2) (biC s x.1 x.2),
    fun _ _ p => (spec p).1,?_,?_,?_⟩
  · intro l v a b hl ha e
    apply biRadInj s hl ha
    exact (spec hl).2.1.symm.trans ((congrArg h.quad e).trans (spec ha).2.1)
  · intro l v p m
    obtain ⟨k,hk,hd⟩ := (spec p).2.2.1
    obtain ⟨_,_,_,_,_,_,_,prod⟩ := biRadSpec s p
    have eq : D (h.field (biA s l v) (biB s l v) (biC s l v)) =
        k*(multi s l m)^2 := by
      rw [hd,←prod]
      ring
    dsimp only
    rw [eq]
    have nn := sq_nonneg (multi s l m)
    rcases hk with rfl | rfl | rfl <;> constructor <;> linarith only [nn]
  · intro l v p
    obtain ⟨K,kf,kc,F,pl,e⟩ := (spec p).2.2.2
    dsimp only
    rw [e]
    exact BiFrame.bounds p pl

#print axioms biBoundOfPPW
end K91
