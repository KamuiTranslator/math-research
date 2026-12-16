import KT84Moves_K82
import KT84Paint_K101

/- TwoFace, part 1. The bits of K101 on the two sides that face each other
   in the empty triangle of a move II are equal, if Paint holds.
   The point o is taken inside the triangle, near its side a b. Then the
   arcs from o to the two strands meet no edge, by Touch alone. A large
   parameter replaces the choice of a point off finitely many planes. -/
namespace KT84.FaceII
open KT84.Actual
set_option maxHeartbeats 4000000

/-! ## Large parameters -/

def Late (f : Nat → Prop) : Prop := ∃ N : Nat, ∀ T : Nat, N ≤ T → f T

theorem late_of {f : Nat → Prop} (h : ∀ T, f T) : Late f := ⟨0,fun T _ => h T⟩

theorem late_and {f g : Nat → Prop} (hf : Late f) (hg : Late g) :
    Late (fun T => f T ∧ g T) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ⟨n+m,fun T h => ⟨hn T (by omega),hm T (by omega)⟩⟩

theorem late_mono {f g : Nat → Prop} (h : ∀ T, f T → g T) (hf : Late f) : Late g := by
  obtain ⟨n,hn⟩ := hf
  exact ⟨n,fun T t => h T (hn T t)⟩

theorem late_list {α : Type} {f : α → Nat → Prop} (l : List α)
    (h : ∀ x, x ∈ l → Late (f x)) : Late (fun T => ∀ x, x ∈ l → f x T) := by
  induction l with
  | nil => exact late_of (fun T x hx => by cases hx)
  | cons a l ih =>
    refine late_mono ?_ (late_and (h a (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))))
    intro T k x hx
    rcases List.mem_cons.mp hx with e | e
    · rw [e]
      exact k.1
    · exact k.2 x e

theorem late_pos : Late (fun T => 0 < T) := ⟨1,fun T h => by omega⟩

theorem far_ne {z c : Int} {T : Nat} (hz : z ≠ 0) (h : c.natAbs+1 ≤ T) :
    (T : Int)*z+c ≠ 0 := by
  intro e
  have k : (T : Int)*z = -c := by omega
  have n := congrArg Int.natAbs k
  rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] at n
  have p : 0 < z.natAbs := by omega
  have q : T ≤ T*z.natAbs := Nat.le_mul_of_pos_right T p
  omega

theorem late_line {a b : Int} (h : a ≠ 0 ∨ b ≠ 0) :
    Late (fun T => (T : Int)*a+b ≠ 0) := by
  by_cases z : a = 0
  · refine late_of (fun T => ?_)
    show (T : Int)*a+b ≠ 0
    rw [z,Int.mul_zero,Int.zero_add]
    exact h.resolve_left (fun k => k z)
  · exact ⟨b.natAbs+1,fun T t => far_ne z t⟩

def wide (T : Nat) (a b c : Int) : Int := (T : Int)*((T : Int)*a+b)+c

theorem late_wide {a b c : Int} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Late (fun T => wide T a b c ≠ 0) := by
  by_cases z : a ≠ 0 ∨ b ≠ 0
  · have big : Late (fun T => c.natAbs+1 ≤ T) := ⟨c.natAbs+1,fun T t => t⟩
    refine late_mono ?_ (late_and (late_line z) big)
    intro T k
    exact far_ne k.1 k.2
  · have za : a = 0 := by omega
    have zb : b = 0 := by omega
    have zc : c ≠ 0 := by omega
    refine late_of (fun T => ?_)
    show (T : Int)*((T : Int)*a+b)+c ≠ 0
    rw [za,zb,Int.mul_zero,Int.add_zero,Int.mul_zero,Int.zero_add]
    exact zc

theorem late_sign {a b c : Int} (h : 0 < a) : Late (fun T => 0 < wide T a b c) := by
  refine ⟨b.natAbs+c.natAbs+1,fun T t => ?_⟩
  have pT : (0 : Int) ≤ (T : Int) := by omega
  have p := Int.mul_nonneg pT (show 0 ≤ a-1 by omega)
  rw [Int.mul_sub,Int.mul_one] at p
  have k : 0 ≤ ((T : Int)*a+b)-1 := by omega
  have q := Int.mul_nonneg pT k
  rw [Int.mul_sub,Int.mul_one] at q
  show 0 < (T : Int)*((T : Int)*a+b)+c
  omega

theorem wide_neg (T : Nat) (a b c : Int) : wide T (-a) (-b) (-c) = -wide T a b c := by
  unfold wide
  grind

theorem late_side {a b c : Int} (h : a ≠ 0) :
    Late (fun T => wide T a b c ≠ 0 ∧ (0 < wide T a b c ↔ 0 < a)) := by
  by_cases z : 0 < a
  · refine late_mono ?_ (late_sign (b := b) (c := c) z)
    intro T k
    exact ⟨by omega,fun _ => z,fun _ => k⟩
  · refine late_mono ?_ (late_sign (b := -b) (c := -c) (show 0 < -a by omega))
    intro T k
    rw [wide_neg] at k
    exact ⟨by omega,fun w => by omega,fun w => by omega⟩

/-! ## Vectors -/

def crs (a b : V3) : V3 := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

theorem one_cast : ((1 : Nat) : Int) = 1 := rfl

theorem crs_scale (p q : V3) (s t : Int) :
    crs (smul s p) (smul t q) = smul (s*t) (crs p q) := by
  simp only [crs,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem crs_left (p q : V3) (s : Int) : crs (smul s p) q = smul s (crs p q) := by
  simp only [crs,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem crs_right (p q : V3) (s : Int) : crs p (smul s q) = smul s (crs p q) := by
  simp only [crs,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem crs_self (p : V3) : crs p p = ⟨0,0,0⟩ := by
  simp only [crs,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem smul_null (s : Int) : smul s ⟨0,0,0⟩ = ⟨0,0,0⟩ := by
  simp [smul]

theorem null_of {p : V3} (h1 : p.x = 0) (h2 : p.y = 0) (h3 : p.z = 0) : p = ⟨0,0,0⟩ := by
  cases p with
  | mk x y z =>
    have k1 : x = 0 := h1
    have k2 : y = 0 := h2
    have k3 : z = 0 := h3
    rw [k1,k2,k3]

theorem smul_nil {s : Int} {p : V3} (hs : s ≠ 0) (h : smul s p = ⟨0,0,0⟩) :
    p = ⟨0,0,0⟩ := by
  have h1 : s*p.x = 0 := congrArg V3.x h
  have h2 : s*p.y = 0 := congrArg V3.y h
  have h3 : s*p.z = 0 := congrArg V3.z h
  exact null_of ((Int.mul_eq_zero.mp h1).resolve_left hs)
    ((Int.mul_eq_zero.mp h2).resolve_left hs) ((Int.mul_eq_zero.mp h3).resolve_left hs)

theorem crs_move {p p' q q' : V3} {l m l' m' : Int} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (e : smul l p = smul m q) (e' : smul l' p' = smul m' q') (z : crs q q' = ⟨0,0,0⟩) :
    crs p p' = ⟨0,0,0⟩ := by
  apply smul_nil (s := l*l') (Int.mul_ne_zero hl hl')
  rw [← crs_scale,e,e',crs_scale,z,smul_null]

theorem det_both (o p q : V3) (s t : Int) :
    det o (smul s p) (smul t q) = (s*t)*det o p q := by
  simp only [det,smul]
  grind

theorem det_move {o p p' q q' : V3} {l m l' m' : Int} (hm : m ≠ 0) (hm' : m' ≠ 0)
    (e : smul l p = smul m q) (e' : smul l' p' = smul m' q') (z : det o p p' = 0) :
    det o q q' = 0 := by
  have k : (m*m')*det o q q' = (l*l')*det o p p' := by
    rw [← det_both,← det_both,e,e']
  rw [z,Int.mul_zero] at k
  exact (Int.mul_eq_zero.mp k).resolve_left (Int.mul_ne_zero hm hm')

theorem crs_level {p q : V3} (h : crs p q = ⟨0,0,0⟩) : Level p q := by
  have h1 : p.y*q.z-p.z*q.y = 0 := congrArg V3.x h
  have h2 : p.z*q.x-p.x*q.z = 0 := congrArg V3.y h
  have h3 : p.x*q.y-p.y*q.x = 0 := congrArg V3.z h
  by_cases ha : p.x = 0
  · by_cases hb : p.y = 0
    · by_cases hc : p.z = 0
      · refine ⟨1,0,Or.inl (by decide),?_⟩
        rw [null_of ha hb hc]
        simp [smul]
      · refine ⟨q.z,p.z,Or.inr hc,?_⟩
        simp only [smul,V3.mk.injEq]
        refine ⟨?_,?_,?_⟩ <;> grind
    · refine ⟨q.y,p.y,Or.inr hb,?_⟩
      simp only [smul,V3.mk.injEq]
      refine ⟨?_,?_,?_⟩ <;> grind
  · refine ⟨q.x,p.x,Or.inr ha,?_⟩
    simp only [smul,V3.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> grind

/-- det(a,b,c) p x q from the determinants of p, q with a, b, c. -/
theorem crs_solve (a b c p q : V3) : smul (det a b c) (crs p q) =
    plus (plus (smul (det a p q) (crs b c)) (smul (det b p q) (crs c a)))
      (smul (det c p q) (crs a b)) := by
  simp only [crs,det,plus,smul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem crs_basis {a b c p q : V3} (D : det a b c ≠ 0) (h1 : det a p q = 0)
    (h2 : det b p q = 0) (h3 : det c p q = 0) : crs p q = ⟨0,0,0⟩ := by
  have k := crs_solve a b c p q
  rw [h1,h2,h3] at k
  apply smul_nil D
  rw [k]
  simp [smul,plus]

theorem det_dot1 (u v p : V3) : det u v p = dot u (crs v p) := by
  simp only [det,dot,crs]
  grind

theorem det_dot2 (p v w : V3) : det p v w = -dot w (crs v p) := by
  simp only [det,dot,crs]
  grind

theorem det_dot3 (u p w : V3) : det u p w = dot w (crs u p) := by
  simp only [det,dot,crs]
  grind

theorem dot_null (w : V3) : dot w ⟨0,0,0⟩ = 0 := by
  simp [dot]

theorem crs_pair {u v w p : V3} (D : det u v w ≠ 0) (h1 : crs u p = ⟨0,0,0⟩)
    (h2 : crs v p = ⟨0,0,0⟩) : p = ⟨0,0,0⟩ := by
  have k := KT84.Arc.cramer u v w p
  have e1 : det p v w = 0 := by
    rw [det_dot2,h2,dot_null] <;> rfl
  have e2 : det u p w = 0 := by
    rw [det_dot3,h1,dot_null]
  have e3 : det u v p = 0 := by
    rw [det_dot1,h2,dot_null]
  rw [e1,e2,e3] at k
  apply smul_nil D
  rw [k]
  simp [KT84.Arc.three,smul,plus]

theorem crs_mix (T : Nat) (u v p : V3) : crs (mix T 1 u v) p =
    ⟨(T : Int)*(crs u p).x+(crs v p).x,(T : Int)*(crs u p).y+(crs v p).y,
      (T : Int)*(crs u p).z+(crs v p).z⟩ := by
  simp only [crs,mix,plus,smul,one_cast,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

/-- T u + v is on no given line through the origin, if T is large. -/
theorem late_off {u v w p : V3} (D : det u v w ≠ 0) (hp : p ≠ ⟨0,0,0⟩) :
    Late (fun T => crs (mix T 1 u v) p ≠ ⟨0,0,0⟩) := by
  by_cases hx : (crs u p).x ≠ 0 ∨ (crs v p).x ≠ 0
  · refine late_mono ?_ (late_line hx)
    intro T k e
    exact k (congrArg V3.x ((crs_mix T u v p).symm.trans e))
  by_cases hy : (crs u p).y ≠ 0 ∨ (crs v p).y ≠ 0
  · refine late_mono ?_ (late_line hy)
    intro T k e
    exact k (congrArg V3.y ((crs_mix T u v p).symm.trans e))
  by_cases hz : (crs u p).z ≠ 0 ∨ (crs v p).z ≠ 0
  · refine late_mono ?_ (late_line hz)
    intro T k e
    exact k (congrArg V3.z ((crs_mix T u v p).symm.trans e))
  · exfalso
    apply hp
    exact crs_pair D (null_of (by omega) (by omega) (by omega))
      (null_of (by omega) (by omega) (by omega))

/-! ## Finitely many marks, up to multiples -/

def meet (P : Knot) (j k : Nat) : V3 :=
  line (-d2 P k j) (d1 P k j) (vert P j) (vert P (j+1))

def pts (P : Knot) : List V3 :=
  (List.range P.length).map (vert P) ++
    (List.range P.length).flatMap (fun j => (List.range P.length).map (meet P j))

theorem meet_scale (u v : V3) {a b A B : Int} (e : a*A+b*B = 0) :
    smul (-B) (line a b u v) = smul a (line (-B) A u v) := by
  have e' : a*A = -(b*B) := by omega
  simp only [smul,line,plus,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem mark_rep {P : Knot} {p : V3} (h : Mark P p) :
    ∃ (q : V3) (l m : Int), q ∈ pts P ∧ l ≠ 0 ∧ m ≠ 0 ∧ smul l p = smul m q := by
  rcases h with ⟨k,hk,e⟩ | ⟨j,k,a,b,c,f,cr,pos,hit,e⟩
  · refine ⟨vert P k,1,1,?_,by decide,by decide,by rw [e]⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)
  · obtain ⟨n1,n2,n3,n4⟩ := signs_nonzero ((crosses_sg P j k).mp cr).2.2
    obtain ⟨pa,_,_,_⟩ := positive n1 n2 n3 n4 pos hit
    refine ⟨meet P j k,-d2 P k j,(a : Int),?_,by omega,by omega,?_⟩
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr cr.1,?_⟩)
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr cr.2.1,rfl⟩
    · rw [e]
      exact meet_scale _ _ (relations hit).2.1

theorem line_nil {u v : V3} {s t : Int} (h : line s t u v = ⟨0,0,0⟩) :
    smul s u = smul (-t) v := by
  simp only [smul,line,plus,V3.mk.injEq,Int.neg_mul] at h ⊢
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨?_,?_,?_⟩ <;> omega

theorem mark_ne {P : Knot} (gp : Generic P) {p : V3} (h : Mark P p) : p ≠ ⟨0,0,0⟩ := by
  intro z
  rcases h with ⟨k,hk,e⟩ | ⟨j,k,a,b,c,f,cr,pos,_,e⟩
  · have v : vert P k = ⟨0,0,0⟩ := e.symm.trans z
    have w := gp.arc k hk 1 0 (by rw [v]; simp [smul])
    have w1 := w.1
    omega
  · have v : line (a : Int) (b : Int) (vert P j) (vert P (j+1)) = ⟨0,0,0⟩ := e.symm.trans z
    have w := gp.arc j cr.1 _ _ (line_nil v)
    omega

/-! ## The empty triangle -/

theorem det_two (u v w : V3) (s t s' t' : Nat) : det (mix s t u v) (mix s' t' u v) w =
    ((s : Int)*(t' : Int)-(t : Int)*(s' : Int))*det u v w := by
  simp only [det,mix,plus,smul]
  grind

theorem corner_a (a c b : V3) (x y x' y' : Nat) : det (mix x y a c) (mix x' y' c b) a =
    ((y : Int)*(y' : Int))*det a c b := by
  simp only [det,mix,plus,smul]
  grind

theorem corner_b (a c b : V3) (x y x' y' : Nat) : det (mix x y a c) (mix x' y' c b) b =
    ((x : Int)*(x' : Int))*det a c b := by
  simp only [det,mix,plus,smul]
  grind

theorem corner_c (a c b : V3) (x y x' y' : Nat) : det (mix x y a c) (mix x' y' c b) c =
    -(((x : Int)*(y' : Int))*det a c b) := by
  simp only [det,mix,plus,smul]
  grind

theorem mix_mix (T s t s' t' : Nat) (u v : V3) : mix T 1 (mix s t u v) (mix s' t' u v) =
    mix (T*s+s') (T*t+t') u v := by
  simp only [mix,plus,smul,one_cast,Int.natCast_add,Int.natCast_mul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem mix_sides (T x y x' y' : Nat) (a c b : V3) :
    mix T 1 (mix x y a c) (mix x' y' c b) = tri (T*x) (T*y+x') y' a c b := by
  simp only [mix,tri,plus,smul,one_cast,Int.natCast_add,Int.natCast_mul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem mix_tri (g h r1 s1 t1 r2 s2 t2 : Nat) (a c b : V3) :
    mix g h (tri r1 s1 t1 a c b) (tri r2 s2 t2 a c b) =
      tri (g*r1+h*r2) (g*s1+h*s2) (g*t1+h*t2) a c b := by
  simp only [mix,tri,plus,smul,Int.natCast_add,Int.natCast_mul,V3.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem det_mix (u v p q : V3) (g h : Nat) : det u v (mix g h p q) =
    (g : Int)*det u v p+(h : Int)*det u v q := by
  simp only [det,mix,plus,smul]
  grind

theorem det_base (a c b : V3) (r s t : Nat) : det a b (tri r s t a c b) =
    (s : Int)*det a b c := by
  simp only [det,tri,mix,plus,smul]
  grind

def seat (K : Nat) (a c b : V3) : V3 := tri (K*K) 1 K a c b

theorem det_seat (u v a c b : V3) (K : Nat) : det u v (seat K a c b) =
    wide K (det u v a) (det u v b) (det u v c) := by
  simp only [seat,wide,det,tri,mix,plus,smul,one_cast,Int.natCast_mul]
  grind

theorem seat_det (a c b p q : V3) (K : Nat) : det (seat K a c b) p q =
    wide K (det a p q) (det b p q) (det c p q) := by
  simp only [seat,wide,det,tri,mix,plus,smul,one_cast,Int.natCast_mul]
  grind

theorem same_side {W A B D p q : Int} (hp : 0 < p) (hq : 0 < q) (h1 : W*A = p*D)
    (h2 : W*B = q*D) (hD : D ≠ 0) : W ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧ (0 < A ↔ 0 < B) := by
  have n1 : W*A ≠ 0 := by
    rw [h1]
    exact Int.mul_ne_zero (by omega) hD
  have n2 : W*B ≠ 0 := by
    rw [h2]
    exact Int.mul_ne_zero (by omega) hD
  have hW : W ≠ 0 := fun z => n1 (by rw [z,Int.zero_mul])
  have hA : A ≠ 0 := fun z => n1 (by rw [z,Int.mul_zero])
  have hB : B ≠ 0 := fun z => n2 (by rw [z,Int.mul_zero])
  have k : W*(q*A-p*B) = 0 := by
    have e : W*(q*A-p*B) = q*(W*A)-p*(W*B) := by grind
    rw [e,h1,h2]
    grind
  have e : q*A = p*B := by
    have := (Int.mul_eq_zero.mp k).resolve_left hW
    omega
  exact ⟨hW,hA,hB,(same_sign hq hp e).1⟩

theorem blend_side {A B : Int} {n m : Nat} (hn : 0 < n) (hm : 0 < m) (hA : A ≠ 0) (hB : B ≠ 0)
    (s : 0 < A ↔ 0 < B) : (n : Int)*A+(m : Int)*B ≠ 0 ∧
      (0 < (n : Int)*A+(m : Int)*B ↔ 0 < A) := by
  have pn : (0 : Int) < (n : Int) := by omega
  have pm : (0 : Int) < (m : Int) := by omega
  by_cases z : 0 < A
  · have k1 := Int.mul_pos pn z
    have k2 := Int.mul_pos pm (s.mp z)
    exact ⟨by omega,fun _ => z,fun _ => by omega⟩
  · have z' : ¬0 < B := fun w => z (s.mpr w)
    have k1 := Int.mul_pos pn (show 0 < -A by omega)
    have k2 := Int.mul_pos pm (show 0 < -B by omega)
    rw [Int.mul_neg] at k1 k2
    exact ⟨by omega,fun _ => by omega,fun w => absurd w z⟩

/-- An open arc between two points of the triangle, one of them off the
    side a b, meets an edge only if that edge is the foreign one. -/
theorem arc_clear {P : Knot} {i f : Nat} {c : V3} {r1 s1 t1 r2 s2 t2 : Nat}
    (D : det (vert P i) (vert P (i+1)) c ≠ 0) (only : ∀ j, Touch P i c j ↔ j = f)
    (hs : 0 < s1)
    (hz : ∀ g h : Nat, 0 < g → 0 < h →
      (g : Int)*det (vert P f) (vert P (f+1)) (tri r1 s1 t1 (vert P i) c (vert P (i+1)))+
        (h : Int)*det (vert P f) (vert P (f+1)) (tri r2 s2 t2 (vert P i) c (vert P (i+1))) ≠ 0)
    (j g h u v : Nat) (hj : j < P.length) (hg : 0 < g) (hh : 0 < h) (hu : 0 < u) :
    mix g h (tri r1 s1 t1 (vert P i) c (vert P (i+1)))
      (tri r2 s2 t2 (vert P i) c (vert P (i+1))) ≠ spot P j u v := by
  intro e
  have inner : 0 < g*s1+h*s2 := by
    have := Nat.mul_pos hg hs
    omega
  by_cases ji : j = i
  · have k := congrArg (det (vert P i) (vert P (i+1))) e
    have own : det (vert P i) (vert P (i+1)) (spot P j u v) = 0 := by
      rw [ji]
      exact det_own _ _ _ _
    rw [own,mix_tri,det_base] at k
    rcases Int.mul_eq_zero.mp k with z | z
    · omega
    · exact D z
  · by_cases jf : j = f
    · have k := congrArg (det (vert P f) (vert P (f+1))) e
      have own : det (vert P f) (vert P (f+1)) (spot P j u v) = 0 := by
        rw [jf]
        exact det_own _ _ _ _
      rw [own,det_mix] at k
      exact hz g h hg hh k
    · apply jf
      refine (only j).mp ⟨hj,ji,u,v,g*r1+h*r2,g*s1+h*s2,g*t1+h*t2,by omega,?_,fun z => by omega⟩
      rw [mix_tri] at e
      exact e.symm

/-! ## The point o and the two strands -/

structure Seat (P : Knot) (i A B f G H : Nat) (o : V3) : Prop where
  plainX : Plain P i A B
  plainY : Plain P f G H
  apart : Apart P o
  fairX : Fair P o (spot P i A B)
  fairY : Fair P o (spot P f G H)
  clearX : ∀ j g h u v : Nat, j < P.length → 0 < g → 0 < h → 0 < u →
    mix g h o (spot P i A B) ≠ spot P j u v
  clearY : ∀ j g h u v : Nat, j < P.length → 0 < g → 0 < h → 0 < u →
    mix g h o (spot P f G H) ≠ spot P j u v
  sideX : 0 < det (vert P i) (vert P (i+1)) o ↔
    0 < det (vert P i) (vert P (i+1)) (spot P f G H)
  sideY : 0 < det (vert P f) (vert P (f+1)) o ↔
    0 < det (vert P f) (vert P (f+1)) (spot P i A B)

theorem seated {P : Knot} {i f : Nat} {c : V3} {s t x y s' t' x' y' : Nat} (gp : Generic P)
    (hi : i < P.length) (D : det (vert P i) c (vert P (i+1)) ≠ 0)
    (only : ∀ j, Touch P i c j ↔ j = f) (bare : ∀ k, ¬Crosses P i k)
    (ps : 0 < s) (pt : 0 < t) (px : 0 < x) (py : 0 < y) (px' : 0 < x') (py' : 0 < y')
    (el : mix s t (vert P f) (vert P (f+1)) = mix x y (vert P i) c)
    (er : mix s' t' (vert P f) (vert P (f+1)) = mix x' y' c (vert P (i+1))) :
    ∃ A T o, 0 < A ∧ 0 < T ∧ Seat P i A 1 f (T*s+s') (T*t+t') o := by
  have hf : f < P.length := ((only f).mpr rfl).1
  obtain ⟨a,ea⟩ : ∃ a, vert P i = a := ⟨_,rfl⟩
  obtain ⟨b,eb⟩ : ∃ b, vert P (i+1) = b := ⟨_,rfl⟩
  obtain ⟨u,eu⟩ : ∃ u, vert P f = u := ⟨_,rfl⟩
  obtain ⟨v,ev⟩ : ∃ v, vert P (f+1) = v := ⟨_,rfl⟩
  have hD : det a c b ≠ 0 := by
    rw [← ea,← eb]
    exact D
  have hD' : det a b c ≠ 0 := by
    have k := KT84.Arc.det_turned a b c
    omega
  have el' : mix s t u v = mix x y a c := by
    rw [← ea,← eu,← ev]
    exact el
  have er' : mix s' t' u v = mix x' y' c b := by
    rw [← eb,← eu,← ev]
    exact er
  have pos : ∀ {n m : Nat}, 0 < n → 0 < m → (0 : Int) < (n : Int)*(m : Int) := by
    intro n m hn hm
    exact Int.mul_pos (by omega) (by omega)
  have wa : ((s : Int)*(t' : Int)-(t : Int)*(s' : Int))*det u v a =
      ((y : Int)*(y' : Int))*det a c b := by
    rw [← det_two,el',er',corner_a]
  have wb : ((s : Int)*(t' : Int)-(t : Int)*(s' : Int))*det u v b =
      ((x : Int)*(x' : Int))*det a c b := by
    rw [← det_two,el',er',corner_b]
  obtain ⟨_,na,nb,ab⟩ := same_side (pos py py') (pos px px') wa wb hD
  /- the strand a b -/
  obtain ⟨A,pA,offX⟩ : ∃ A, 0 < A ∧ ∀ q, q ∈ pts P → q ≠ ⟨0,0,0⟩ →
      crs (mix A 1 a b) q ≠ ⟨0,0,0⟩ := by
    have all : Late (fun T => ∀ q, q ∈ pts P → q ≠ ⟨0,0,0⟩ →
        crs (mix T 1 a b) q ≠ ⟨0,0,0⟩) := by
      refine late_list (f := fun q T => q ≠ ⟨0,0,0⟩ → crs (mix T 1 a b) q ≠ ⟨0,0,0⟩) _ ?_
      intro q _
      by_cases z : q = ⟨0,0,0⟩
      · exact late_of (fun T n => absurd z n)
      · exact late_mono (fun T k _ => k) (late_off hD' z)
    obtain ⟨N,hN⟩ := late_and late_pos all
    exact ⟨N,hN N (Nat.le_refl N)⟩
  /- the foreign strand -/
  obtain ⟨T,pT,offY⟩ : ∃ T, 0 < T ∧ ∀ q, q ∈ pts P → q ≠ ⟨0,0,0⟩ →
      crs (mix T 1 (mix s t u v) (mix s' t' u v)) q ≠ ⟨0,0,0⟩ := by
    have wide' : det (mix s t u v) (mix s' t' u v) a ≠ 0 := by
      rw [el',er',corner_a]
      have k := pos py py'
      exact Int.mul_ne_zero (by omega) hD
    have all : Late (fun T => ∀ q, q ∈ pts P → q ≠ ⟨0,0,0⟩ →
        crs (mix T 1 (mix s t u v) (mix s' t' u v)) q ≠ ⟨0,0,0⟩) := by
      refine late_list (f := fun q T => q ≠ ⟨0,0,0⟩ →
        crs (mix T 1 (mix s t u v) (mix s' t' u v)) q ≠ ⟨0,0,0⟩) _ ?_
      intro q _
      by_cases z : q = ⟨0,0,0⟩
      · exact late_of (fun T n => absurd z n)
      · exact late_mono (fun T k _ => k) (late_off wide' z)
    obtain ⟨N,hN⟩ := late_and late_pos all
    exact ⟨N,hN N (Nat.le_refl N)⟩
  obtain ⟨X,eX⟩ : ∃ X, mix A 1 a b = X := ⟨_,rfl⟩
  obtain ⟨Y,eY⟩ : ∃ Y, mix T 1 (mix s t u v) (mix s' t' u v) = Y := ⟨_,rfl⟩
  have spX : spot P i A 1 = X := by
    rw [← eX,← ea,← eb] <;> rfl
  have spY : spot P f (T*s+s') (T*t+t') = Y := by
    rw [← eY,mix_mix,← eu,← ev] <;> rfl
  have trX : X = tri A 0 1 a c b := by
    rw [← eX]
    exact (tri_base A 1 a c b).symm
  have trY : Y = tri (T*x) (T*y+x') y' a c b := by
    rw [← eY,el',er',mix_sides]
  rw [eX] at offX
  rw [eY] at offY
  /- the point o -/
  obtain ⟨K,pK,far,nU,sU⟩ : ∃ K, 0 < K ∧
      (∀ p, p ∈ X::Y::pts P → ∀ q, q ∈ X::Y::pts P → crs p q ≠ ⟨0,0,0⟩ →
        det (seat K a c b) p q ≠ 0) ∧
      wide K (det u v a) (det u v b) (det u v c) ≠ 0 ∧
      (0 < wide K (det u v a) (det u v b) (det u v c) ↔ 0 < det u v a) := by
    have all : Late (fun K => ∀ p, p ∈ X::Y::pts P → ∀ q, q ∈ X::Y::pts P →
        crs p q ≠ ⟨0,0,0⟩ → det (seat K a c b) p q ≠ 0) := by
      refine late_list (f := fun p K => ∀ q, q ∈ X::Y::pts P →
        crs p q ≠ ⟨0,0,0⟩ → det (seat K a c b) p q ≠ 0) _ ?_
      intro p _
      refine late_list (f := fun q K => crs p q ≠ ⟨0,0,0⟩ → det (seat K a c b) p q ≠ 0) _ ?_
      intro q _
      by_cases z : crs p q = ⟨0,0,0⟩
      · exact late_of (fun K n => absurd z n)
      · have some' : det a p q ≠ 0 ∨ det b p q ≠ 0 ∨ det c p q ≠ 0 := by
          by_cases h1 : det a p q = 0
          · by_cases h2 : det b p q = 0
            · refine Or.inr (Or.inr (fun h3 => z ?_))
              exact crs_basis hD' h1 h2 h3
            · exact Or.inr (Or.inl h2)
          · exact Or.inl h1
        refine late_mono ?_ (late_wide some')
        intro K k _
        rw [seat_det]
        exact k
    obtain ⟨N,hN⟩ := late_and late_pos (late_and all (late_side
      (b := det u v b) (c := det u v c) na))
    obtain ⟨h1,h2,h3,h4⟩ := hN N (Nat.le_refl N)
    exact ⟨N,h1,h2,h3,h4⟩
  have inX : X ∈ X::Y::pts P := List.mem_cons.mpr (Or.inl rfl)
  have inY : Y ∈ X::Y::pts P :=
    List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl))
  have inP : ∀ {q}, q ∈ pts P → q ∈ X::Y::pts P := fun h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have repNe : ∀ {p q : V3} {l m : Int}, Mark P p → l ≠ 0 → smul l p = smul m q →
      q ≠ ⟨0,0,0⟩ := by
    intro p q l m mk hl e z
    apply mark_ne gp mk
    apply smul_nil hl
    rw [e,z,smul_null]
  have fair : ∀ Z, Z ∈ X::Y::pts P → (∀ q, q ∈ pts P → q ≠ ⟨0,0,0⟩ → crs Z q ≠ ⟨0,0,0⟩) →
      Fair P (seat K a c b) Z := by
    intro Z hZ off p mk z
    obtain ⟨q,l,m,hq,hl,hm,e⟩ := mark_rep mk
    exact far Z hZ q (inP hq) (off q hq (repNe mk hl e))
      (det_move (l := 1) (m := 1) (by decide) hm rfl e z)
  have uX : det u v X = (A : Int)*det u v a+(1 : Nat)*det u v b := by
    rw [← eX,det_mix]
  have sideX' := blend_side pA (Nat.one_pos) na nb ab
  have uY : det u v Y = 0 := by
    rw [← eY,mix_mix]
    exact det_own _ _ _ _
  have uo : det u v (seat K a c b) = wide K (det u v a) (det u v b) (det u v c) :=
    det_seat u v a c b K
  refine ⟨A,T,seat K a c b,pA,pT,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨hi,pA,Nat.one_pos,?_⟩
    intro m k g h hm hk nk hit
    have k1 := Nat.mul_pos hm pA
    rcases gp.meet i k _ _ _ _ hi hk (Ne.symm nk) (by omega) hit with z | ⟨_,z,_⟩ | ⟨_,z,_⟩
    · exact bare k z
    · omega
    · omega
  · have pG : 0 < T*s+s' := by
      have := Nat.mul_pos pT ps
      omega
    have pH : 0 < T*t+t' := by
      have := Nat.mul_pos pT pt
      omega
    refine ⟨hf,pG,pH,?_⟩
    intro m k g h hm hk nk hit
    have k1 := Nat.mul_pos hm pG
    have k2 := Nat.mul_pos hm pH
    rcases gp.meet f k _ _ _ _ hf hk (Ne.symm nk) (by omega) hit with z | ⟨_,z,_⟩ | ⟨_,z,_⟩
    · have mk : Mark P (spot P f (m*(T*s+s')) (m*(T*t+t'))) :=
        Or.inr ⟨f,k,_,_,_,_,z,by omega,hit,rfl⟩
      obtain ⟨q,l,n,hq,hl,hn,e⟩ := mark_rep mk
      have big : spot P f (m*(T*s+s')) (m*(T*t+t')) = smul (m : Int) Y := by
        rw [← spY]
        simp only [spot,mix,plus,smul,Int.natCast_mul,V3.mk.injEq]
        refine ⟨?_,?_,?_⟩ <;> grind
      apply offY q hq (repNe mk hl e)
      refine crs_move (l := 1) (m := 1) (by decide) hn rfl e.symm ?_
      rw [big,crs_right,crs_self,smul_null]
    · omega
    · omega
  · intro p q mp mq nl z
    obtain ⟨p',l,m,hp,hl,hm,e⟩ := mark_rep mp
    obtain ⟨q',l',m',hq,hl',hm',e'⟩ := mark_rep mq
    refine far p' (inP hp) q' (inP hq) ?_ (det_move hm hm' e e' z)
    intro w
    exact nl (crs_level (crs_move hl hl' e e' w))
  · rw [spX]
    exact fair X inX offX
  · rw [spY]
    exact fair Y inY offY
  · intro j g h k l hj hg hh hk
    rw [spX,trX]
    have hz : ∀ g h : Nat, 0 < g → 0 < h →
        (g : Int)*det (vert P f) (vert P (f+1)) (tri (K*K) 1 K (vert P i) c (vert P (i+1)))+
          (h : Int)*det (vert P f) (vert P (f+1)) (tri A 0 1 (vert P i) c (vert P (i+1)))
            ≠ 0 := by
      intro g h hg hh
      rw [ea,eb,eu,ev,← trX]
      have e : tri (K*K) 1 K a c b = seat K a c b := rfl
      rw [e,uo,uX]
      exact (blend_side hg hh nU sideX'.1 (sU.trans sideX'.2.symm)).1
    have go := arc_clear (by rw [ea,eb]; exact hD') only Nat.one_pos hz j g h k l hj hg hh hk
    rw [ea,eb] at go
    exact go
  · intro j g h k l hj hg hh hk
    rw [spY,trY]
    have hz : ∀ g h : Nat, 0 < g → 0 < h →
        (g : Int)*det (vert P f) (vert P (f+1)) (tri (K*K) 1 K (vert P i) c (vert P (i+1)))+
          (h : Int)*det (vert P f) (vert P (f+1))
            (tri (T*x) (T*y+x') y' (vert P i) c (vert P (i+1))) ≠ 0 := by
      intro g h hg hh
      rw [ea,eb,eu,ev,← trY]
      have e : tri (K*K) 1 K a c b = seat K a c b := rfl
      rw [e,uo,uY,Int.mul_zero,Int.add_zero]
      exact Int.mul_ne_zero (by omega) nU
    have go := arc_clear (by rw [ea,eb]; exact hD') only Nat.one_pos hz j g h k l hj hg hh hk
    rw [ea,eb] at go
    exact go
  · rw [spY,trY,ea,eb]
    have e : seat K a c b = tri (K*K) 1 K a c b := rfl
    rw [e,det_base,det_base,one_cast,Int.one_mul]
    have k := Nat.mul_pos pT py
    have big : (0 : Int) < ((T*y+x' : Nat) : Int) := by omega
    have q : ((T*y+x' : Nat) : Int)*det a b c = 1*(((T*y+x' : Nat) : Int)*det a b c) :=
      (Int.one_mul _).symm
    exact (same_sign big (by decide) q).1
  · rw [spX,eu,ev,uo,uX]
    exact sU.trans sideX'.2.symm

/-! ## The two bits -/

open Classical in
theorem walls_none {P : Knot} (m : Coat) {o z : V3}
    (h : ∀ j g h u v : Nat, j < P.length → 0 < g → 0 < h → 0 < u →
      mix g h o z ≠ spot P j u v) : walls P m o z = 0 := by
  unfold walls
  refine List.countP_eq_zero.mpr ?_
  intro j hj k
  obtain ⟨g,n,u,v,h1,h2,h3,_,e,_⟩ := @of_decide_eq_true _ (Classical.propDecidable _) k
  exact h j g n u v (List.mem_range.mp hj) h1 h2 h3 e

theorem found_none {P : Knot} {m : Coat} {o : V3} {i a b : Nat} {s : Bool}
    (w : walls P m o (spot P i a b) = 0)
    (k : decide (0 < det (vert P i) (vert P (i+1)) o) = s) : found P m o i a b s = false := by
  unfold found
  rw [w,k]
  cases s <;> simp

theorem bit_same : ∀ p q : Bool, (false != p) = (false != q) → p = q := by decide

/-- The sides that look at each other carry the same bit. -/
theorem same_bit (paint : Paint) {P : Knot} {i A B f G H : Nat} {o : V3} (gp : Generic P)
    (st : Seat P i A B f G H o) {d : H7.Raw.Diagram} {m : Coat} (rd : Reads P d)
    (ev : Even d m) :
    m (place P i A B) (decide (0 < det (vert P i) (vert P (i+1)) (spot P f G H))) =
      m (place P f G H) (decide (0 < det (vert P f) (vert P (f+1)) (spot P i A B))) := by
  obtain ⟨base,h⟩ := paint P d m o gp rd ev st.apart
  have h1 := h i A B (decide (0 < det (vert P i) (vert P (i+1)) (spot P f G H)))
    st.plainX st.fairX
  have h2 := h f G H (decide (0 < det (vert P f) (vert P (f+1)) (spot P i A B)))
    st.plainY st.fairY
  rw [found_none (walls_none m st.clearX) (decide_eq_decide.mpr st.sideX)] at h1
  rw [found_none (walls_none m st.clearY) (decide_eq_decide.mpr st.sideY)] at h2
  exact bit_same _ _ (h1.trans h2.symm)

#print axioms seated
#print axioms same_bit
end KT84.FaceII
