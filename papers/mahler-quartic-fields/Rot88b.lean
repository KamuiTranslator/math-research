import Core88

namespace Cyclic88
set_option maxHeartbeats 3200000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure Four (a R p s : F) (b c d : ℤ) (H J L K : F) : Prop where
  nontrivial : c≠0 ∨ d≠0
  h : 1≤H
  j : 1≤J
  l : 1≤L
  k : 1≤K
  u1 : |a+b*R+(c*p+d*s)|≤4*H
  u2 : |a-b*R+(c*s-d*p)|≤4*J
  u3 : |a+b*R-(c*p+d*s)|≤4*L
  u4 : |a-b*R-(c*s-d*p)|≤4*K

theorem rotate {a R p s H J K L : F} {b c d : ℤ} (v : Four a R p s b c d H J L K) :
    Four a R p s (-b) (-d) c J L K H := by
  refine ⟨?_,v.j,v.l,v.k,v.h,?_,?_,?_,?_⟩
  · have := v.nontrivial
    omega
  · convert v.u2 using 2
    push_cast
    congr 1 <;> ring
  · convert v.u3 using 2
    push_cast
    congr 1 <;> ring
  · convert v.u4 using 2
    push_cast
    congr 1 <;> ring
  · convert v.u1 using 2
    push_cast
    congr 1 <;> ring

theorem allFour {a R p s B H J K L : F} {b c d : ℤ}
    (r : 0<R) (bp : 1≤B) (range : 64*B^2≤R)
    (p0 : 0≤p) (s0 : 0≤s) (ss : p+s≤2*R)
    (corr : R*(2*R-(p+s)) ≤ B^2) (bt : B≤p-s)
    (sum : p^2+s^2=2*R^2)
    (v : Four a R p s b c d H J L K) : R*B^2 ≤ 576*(H*J*L*K) := by
  have aux {h j l k : F} {f g i : ℤ} (e : Four a R p s f g i h j l k)
      (j' : j≤h) (l' : l≤h) (k' : k≤h) : R*B^2 ≤ 576*(h*j*l*k) := by
    have nn : (1:F) ≤ max |(g:F)| |(i:F)| := by
      by_contra! bad
      rw [max_lt_iff] at bad
      exact e.nontrivial.elim (fun x => x (intGap bad.1)) (fun x => x (intGap bad.2))
    have big := rms r (circle (c:=(g:F)) (d:=(i:F)) sum).1
      (by linarith only [e.h] : (0:F) ≤ h) e.u1
      (le_trans e.u3 (by linarith only [l'])) (le_trans e.u2 (by linarith only [j']))
      (le_trans e.u4 (by linarith only [k']))
    have h3 : |a-f*R+2*(f:F)*R-(g*p+i*s)|≤4*l := by
      rw [show a-f*R+2*(f:F)*R=a+f*R by ring]
      exact e.u3
    have ans := lowerOrdered r nn bp range p0 s0 ss corr bt sum rfl rfl rfl
      big e.j e.k e.l e.u2 e.u4 h3
    rwa [show h*j*l*k=h*j*k*l by ring]
  have v2 := rotate v
  have v3 := rotate v2
  have v4 := rotate v3
  rcases le_total H L with x|x <;> rcases le_total J K with y|y
  · rcases le_total L K with z|z
    · rw [show H*J*L*K=K*H*J*L by ring]
      exact aux v4 (x.trans z) y z
    · rw [show H*J*L*K=L*K*H*J by ring]
      exact aux v3 z x (y.trans z)
  · rcases le_total L J with z|z
    · rw [show H*J*L*K=J*L*K*H by ring]
      exact aux v2 z y (x.trans z)
    · rw [show H*J*L*K=L*K*H*J by ring]
      exact aux v3 (y.trans z) x z
  · rcases le_total H K with z|z
    · rw [show H*J*L*K=K*H*J*L by ring]
      exact aux v4 z y (x.trans z)
    · exact aux v (y.trans z) x z
  · rcases le_total H J with z|z
    · rw [show H*J*L*K=J*L*K*H by ring]
      exact aux v2 (x.trans z) y z
    · exact aux v z x (y.trans z)
#print axioms rotate
#print axioms allFour
end Cyclic88
