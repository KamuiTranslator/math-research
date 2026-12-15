import Good90
open Finset
namespace Box90
set_option maxHeartbeats 2000000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem part (arch : ∀ z : F, ∃ t : ℕ, z<(t:F)) (u : F) (hu : 1≤u) :
    ∃ U : ℕ, (U:F)≤u ∧ u<(U:F)+1 ∧ 1≤U ∧ u≤2*U := by
  classical
  have h := arch u
  let n := Nat.find h
  have hx : u<(n:F) := Nat.find_spec h
  have j : (1:F)<n := hu.trans_lt hx
  have hn : 1<n := by exact_mod_cast j
  let U := n-1
  have w : U<n := by unfold U;omega
  have h1 : (U:F)≤u := le_of_not_gt (Nat.find_min h w)
  have h2 : u<(U:F)+1 := by
    rw [← Nat.cast_add_one]
    have e : U+1=n := by unfold U;omega
    rwa [e]
  have up : 1≤U := by unfold U;omega
  have upf : (1:F)≤U := by exact_mod_cast up
  exact ⟨U,h1,h2,up,by linarith⟩

def valid (u y : F) (x : ℕ × ℕ) : Prop :=
  u≤x.1 ∧ (x.1:F)≤2*u ∧ 2∣x.1 ∧ y≤x.2 ∧ (x.2:F)≤2*y ∧ x.2%2=1 ∧
    free (rad x) ∧ y^2<(rad x:F) ∧ (rad x:F)≤(3*y)^2

theorem uniform_box (arch : ∀ z : F, ∃ t : ℕ, z<(t:F)) {u y : F} {k : ℕ}
    (us : 17280≤k) (large : ((960*2^k:ℕ):F) ≤ y) (ys : 3≤y)
    (lo : 1≤u) (hi : u^2≤y) :
    ∃ S : Finset (ℕ × ℕ), u*y ≤ 1152*(S.card:F) ∧
      (∀ x∈S, valid u y x) ∧ (256*u^2≤y → Set.InjOn rad ↑S) := by
  obtain ⟨U,hu,hu',up,uu⟩ := part arch u lo
  obtain ⟨Y,hy,hy',yp,yy⟩ := part arch y (by linarith)
  have down (m : ℕ) (h : (m:F)≤y) : m≤Y := by
    have t := h.trans_lt hy'
    rw [←Nat.cast_add_one] at t
    exact Nat.le_of_lt_succ (by exact_mod_cast t)
  have cc := pairs_card (U:=U) us (down _ large) (down 3 (by simpa using ys))
  have cy : U≤Y := down _ (by nlinarith)
  have ps : (U:F)*Y ≤ 288*((pairs U Y).card:F) := by exact_mod_cast cc
  refine ⟨pairs U Y,?_,?_,?_⟩
  · have := mul_le_mul uu yy (by linarith) (by positivity)
    linarith
  · intro x hx
    obtain ⟨b1,b2,e,c1,c2,o,h,f⟩ := pairs_ok cy hx
    have uu1 : (U:F) + 1 ≤ (x.1:F) := by exact_mod_cast Nat.succ_le_of_lt b1
    have yy1 : (Y:F) + 1 ≤ (x.2:F) := by exact_mod_cast Nat.succ_le_of_lt c1
    have uu2 : (x.1:F) ≤ 2*(U:F) := by exact_mod_cast b2
    have yy2 : (x.2:F) ≤ 2*(Y:F) := by exact_mod_cast c2
    have w : y < (x.2:F) := hy'.trans_le yy1
    have l : (rad x:F) ≤ (3*(Y:F))^2 := by exact_mod_cast h
    refine ⟨hu'.le.trans uu1,by linarith,e,w.le,by linarith,o,f,?_,?_⟩
    · unfold rad
      push_cast
      nlinarith [sq_nonneg (x.1:F)]
    · nlinarith [show (0:F)≤Y by positivity]
  · intro h
    apply inj_rad
    apply down
    push_cast
    nlinarith [show (0:F)≤U by positivity]
theorem transfer {K : Type*} [DecidableEq K]
    (arch : ∀ z : F, ∃ t : ℕ, z<(t:F)) {u y : F} {k : ℕ}
    (us : 17280≤k) (large : ((960*2^k:ℕ):F) ≤ y) (ys : 3≤y)
    (lo : 1≤u) (hi : 256*u^2≤y) (fieldOf : ℕ × ℕ → K)
    (diff : ∀ x w, valid u y x → valid u y w → fieldOf x=fieldOf w → rad x=rad w)
    (concl : K → Prop)
    (lift : ∀ x, valid u y x → 64*(x.1:F)^2 ≤ (x.2:F) → concl (fieldOf x)) :
    ∃ T : Finset K, u*y ≤ 1152*(T.card:F) ∧ ∀ κ∈T, concl κ := by
  obtain ⟨S,hS,ok,inj⟩ := uniform_box arch us large ys lo (by nlinarith)
  have fi : Set.InjOn fieldOf ↑S :=
    fun x hx w hw h => inj hi hx hw (diff x w (ok x hx) (ok w hw) h)
  refine ⟨S.image fieldOf,by rwa [card_image_of_injOn fi],?_⟩
  intro κ h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  have v := ok x hx
  apply lift x v
  have w := v.2.1
  have l := v.2.2.2.1
  nlinarith [show (0:F)≤x.1 by positivity]
#print axioms uniform_box
#print axioms transfer
end Box90
