import Basis88
namespace Cyclic88
set_option maxHeartbeats 3500000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

inductive sameOrbit (h C : ℤ) : ℤ → ℤ → ℤ → ℤ → Prop
  | base : sameOrbit h C (h*C+4) h h h
  | inv {a b c d} : sameOrbit h C (-a) (-b) (-c) (-d) → sameOrbit h C a b c d
  | rot {a b c d} : sameOrbit h C a (-b) (-d) c → sameOrbit h C a b c d

theorem latticeMin {B R p s : F} {C h a b c d : ℤ}
    (bp : 4096≤B) (rg : 64*B^2≤R) (cp : 0<C) (dc : R^2=B^2+(C:F)^2)
    (p0 : 0≤p) (s0 : 0≤s) (pr : p^2=R^2+B*R) (sr : s^2=R^2-B*R)
    (lat : ppw h C a b c d) (np : c≠0 ∨ d≠0) :
    let star := measure4 R p s ((h*C+4:ℤ):F) h h h
    let val := measure4 R p s (a:F) b c d
    star < val ∨ (star = val ∧ sameOrbit h C a b c d) := by
  let star := measure4 R p s ((h*C+4:ℤ):F) h h h
  let r1 (x y u v : ℤ) := ht4 ((x:F)+y*R+(u*p+v*s))
  let r2 (x y u v : ℤ) := ht4 ((x:F)-y*R+(u*s-v*p))
  let r3 (x y u v : ℤ) := ht4 ((x:F)+y*R-(u*p+v*s))
  let r4 (x y u v : ℤ) := ht4 ((x:F)-y*R-(u*s-v*p))
  have neg (u : F) : ht4 (-u)=ht4 u := by unfold ht4; rw [abs_neg]
  have rel (x y u v : ℤ) :
      r1 x (-y) (-v) u = r2 x y u v ∧ r2 x (-y) (-v) u = r3 x y u v ∧
      r3 x (-y) (-v) u = r4 x y u v ∧ r4 x (-y) (-v) u = r1 x y u v := by
    unfold r1 r2 r3 r4
    push_cast
    refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> ring
  have aux {x y u v : ℤ} (la : ppw h C x y u v) (nn : u≠0 ∨ v≠0)
      (f1 f2 f3 f4 : F) (r1' : r1 x y u v=f1) (r2' : r2 x y u v=f2)
      (r3' : r3 x y u v=f3) (r4' : r4 x y u v=f4)
      (j : f2≤f1) (l : f3≤f1) (k : f4≤f1)
      (sm : f1*f2*f3*f4≤star) : star=f1*f2*f3*f4 ∧ sameOrbit h C x y u v := by
    have good {i w t z : ℤ} (lc : ppw h C i w t z) (nz : t≠0 ∨ z≠0)
        (q : 0≤w) (g1 : r1 i w t z=f1) (g2 : r2 i w t z=f2)
        (g3 : r3 i w t z=f3) (g4 : r4 i w t z=f4) :
        star=f1*f2*f3*f4 ∧ sameOrbit h C i w t z := by
      have orr : oriented R p s (i:F) w t z :=
        ⟨g2.le.trans (j.trans g1.ge),g3.le.trans (l.trans g1.ge),g4.le.trans (k.trans g1.ge),q⟩
      have eq : measure4 R p s (i:F) w t z=f1*f2*f3*f4 := by
        change r1 i w t z * r2 i w t z * r3 i w t z * r4 i w t z = _
        rw [g1,g2,g3,g4]
      obtain ⟨x1,x2,x3,x4⟩ := ppwChoice bp rg cp dc p0 s0 pr sr lc nz orr (eq.le.trans sm)
      rw [x1,x2,x3,x4] at eq ⊢
      exact ⟨eq,sameOrbit.base⟩
    rcases le_total 0 y with y0|y0
    · exact good la nn y0 r1' r2' r3' r4'
    have minus : r1 (-x) (-y) (-u) (-v)=r1 x y u v ∧ r2 (-x) (-y) (-u) (-v)=r2 x y u v ∧
        r3 (-x) (-y) (-u) (-v)=r3 x y u v ∧ r4 (-x) (-y) (-u) (-v)=r4 x y u v := by
      unfold r1 r2 r3 r4
      push_cast
      refine ⟨?_,?_,?_,?_⟩ <;> conv => rhs; rw [← neg]
      all_goals congr 1 <;> ring
    obtain ⟨m,c'⟩ := good (ppwSign la) (by omega) (by omega) (minus.1.trans r1')
      (minus.2.1.trans r2') (minus.2.2.1.trans r3') (minus.2.2.2.trans r4')
    exact ⟨m,sameOrbit.inv c'⟩
  let H := r1 a b c d
  let J := r2 a b c d
  let L := r3 a b c d
  let K := r4 a b c d
  change star < H*J*L*K ∨ star = H*J*L*K ∧ _
  rcases lt_or_ge star (H*J*L*K) with done|sm
  · exact Or.inl done
  right
  obtain ⟨u1,u2,u3,u4⟩ := rel a b c d
  obtain ⟨v1,v2,v3,v4⟩ := rel a (-b) (-d) c
  obtain ⟨w1,w2,w3,w4⟩ := rel a (- -b) (-c) (-d)
  have first := aux lat np H J L K rfl rfl rfl rfl
  have sec := aux (ppwRot lat) (by omega) J L K H u1 u2 u3 u4
  have third := aux (ppwRot (ppwRot lat)) (by omega) L K H J
    (v1.trans u2) (v2.trans u3) (v3.trans u4) (v4.trans u1)
  have fourth := aux (ppwRot (ppwRot (ppwRot lat))) (by omega) K H J L
    (w1.trans (v2.trans u3)) (w2.trans (v3.trans u4))
    (w3.trans (v4.trans u1)) (w4.trans (v1.trans u2))
  rcases le_total H L with x|x <;> rcases le_total J K with y|y
  · rcases le_total L K with z|z
    · have a4 := fourth (x.trans z) y z (by linarith only [sm])
      exact ⟨by linarith only [a4.1],.rot (.rot (.rot a4.2))⟩
    · have a3 := third z x (y.trans z) (by linarith only [sm])
      exact ⟨by linarith only [a3.1],.rot (.rot a3.2)⟩
  · rcases le_total L J with z|z
    · have a2 := sec z y (x.trans z) (by linarith only [sm])
      exact ⟨by linarith only [a2.1],.rot a2.2⟩
    · have a3 := third (y.trans z) x z (by linarith only [sm])
      exact ⟨by linarith only [a3.1],.rot (.rot a3.2)⟩
  · rcases le_total H K with z|z
    · have a4 := fourth z y (x.trans z) (by linarith only [sm])
      exact ⟨by linarith only [a4.1],.rot (.rot (.rot a4.2))⟩
    · exact first (y.trans z) x z sm
  · rcases le_total H J with z|z
    · have a2 := sec (x.trans z) y z (by linarith only [sm])
      exact ⟨by linarith only [a2.1],.rot a2.2⟩
    · exact first z x (y.trans z) sm
#print axioms latticeMin
#check latticeMin
end Cyclic88
