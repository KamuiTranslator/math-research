import Cyclic88b

namespace Cyclic88
set_option maxHeartbeats 1500000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem three {w k T E B : F} (b : 1≤B) (kt : B≤T) (kp : 1≤|k|)
    (e : 0≤E) (e' : 64*E≤B) :
    let x := |w+k*T|
    let y := |w-k*T|
    let z := |w+k*E|
    (B/3≤x ∧ B/3≤y) ∨ (B/3≤x ∧ B/3≤z) ∨ (B/3≤y ∧ B/3≤z) := by
  dsimp
  have aux {u v r : F} (l : 2*B/3≤r) (c : u-v=k*r) :
      B/3≤|u| ∨ B/3≤|v| := by
    have h := abs_sub u v
    rw [c,abs_mul,abs_of_nonneg (by linarith : 0≤r)] at h
    have a := mul_le_mul_of_nonneg_right kp (by linarith : 0≤r)
    by_contra! hn
    linarith
  have p := aux (u:=w+k*T) (v:=w-k*T) (r:=2*T) (by linarith) (by ring)
  have q := aux (u:=w+k*T) (v:=w+k*E) (r:=T-E) (by linarith) (by ring)
  have r := aux (u:=w+k*E) (v:=w-k*T) (r:=T+E) (by linarith) (by ring)
  rcases p with a|a
  · rcases r with t|t
    · exact .inr (.inl ⟨a,t⟩)
    · exact .inl ⟨a,t⟩
  · rcases q with t|t
    · exact .inl ⟨t,a⟩
    · exact .inr (.inr ⟨a,t⟩)

theorem fieldCount {δ θ : ℚ} (th : 1/6 ≤ θ) (th' : θ ≤ 1/3)
    (de : δ=(6*θ-1)/2) :
    0 ≤ δ ∧ δ ≤ 1/2 ∧ 1+2*δ=6*θ ∧ (1+δ)/6=1/12+θ/2 := by
  repeat' apply And.intro
  all_goals linarith
#print axioms three
#print axioms fieldCount
end Cyclic88
