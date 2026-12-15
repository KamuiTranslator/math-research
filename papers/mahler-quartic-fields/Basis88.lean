import Exact88
namespace Cyclic88
set_option maxHeartbeats 3200000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

-- PPW proposition 2.1 at A=1. a,b,c,d are numerators at scale four.
def ppw (h C a b c d : ℤ) : Prop :=
  (h=1 ∧ a%2=b%2 ∧ b%2=c%2 ∧ c%2=d%2 ∧
      ((C%4=1 ∧ (a-b-c+d)%4=0) ∨ (C%4=3 ∧ (a-b-c-d)%4=0))) ∨
  (h=2 ∧ C%2=1 ∧ a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 ∧
      (a-b)%4=0 ∧ (c-d)%4=0)
theorem ppwRot {h C a b c d : ℤ} (l : ppw h C a b c d) : ppw h C a (-b) (-d) c := by
  unfold ppw at *
  rcases l with ⟨h1,x,y,z,u|u⟩|u
  · left
    exact ⟨h1,by omega,by omega,by omega,Or.inl ⟨u.1,by omega⟩⟩
  · left
    exact ⟨h1,by omega,by omega,by omega,Or.inr ⟨u.1,by omega⟩⟩
  · right
    exact ⟨u.1,u.2.1,by omega,by omega,by omega,by omega,by omega,by omega⟩
theorem ppwSign {h C a b c d : ℤ} (l : ppw h C a b c d) : ppw h C (-a) (-b) (-c) (-d) := by
  unfold ppw at *
  rcases l with ⟨h1,x,y,z,u|u⟩|u
  · left
    exact ⟨h1,by omega,by omega,by omega,Or.inl ⟨u.1,by omega⟩⟩
  · left
    exact ⟨h1,by omega,by omega,by omega,Or.inr ⟨u.1,by omega⟩⟩
  · right
    exact ⟨u.1,u.2.1,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem ppwLine {h C a b : ℤ} (l : ppw h C a b b b) (p : 0<b) :
    (h=b ∨ 2*h≤b) ∧ ∃ i : ℤ, a=b*C+4*i := by
  unfold ppw at l
  constructor
  · omega
  · suffices 4 ∣ a-b*C by
      obtain ⟨i,hi⟩ := this
      exact ⟨i,by linarith⟩
    rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod]
    rcases l with ⟨h1,x,y,z,u|u⟩|u
    · rw [u.1]; omega
    · rw [u.1]; omega
    · rcases (show C%4=1 ∨ C%4=3 by omega) with e|e <;> rw [e] <;> omega
theorem ppwPlus {h C : ℤ} (m : h=1 ∨ h=2) (o : C%2=1) :
    ppw h C (h*C+4) h h h := by
  unfold ppw
  rcases m with u|u <;> rw [u] <;> omega

theorem ppwChoice {B R p s : F} {C h a b c d : ℤ}
    (bp : 4096≤B) (rg : 64*B^2≤R) (cp : 0<C) (dc : R^2=B^2+(C:F)^2)
    (p0 : 0≤p) (s0 : 0≤s)
    (pr : p^2=R^2+B*R) (sr : s^2=R^2-B*R)
    (lat : ppw h C a b c d) (np : c≠0 ∨ d≠0) (ori : oriented R p s (a:F) b c d)
    (minimal : measure4 R p s (a:F) b c d ≤ measure4 R p s ((h*C+4:ℤ):F) h h h) :
    a=h*C+4 ∧ b=h ∧ c=h ∧ d=h := by
  have cp' : (0:F)<C := by exact_mod_cast cp
  have hx : h=1 ∨ h=2 := lat.imp (fun t => t.1) (fun t => t.1)
  have h1 : (1:F)≤h := by exact_mod_cast (by omega : 1≤h)
  have h2 : (h:F)≤2 := by exact_mod_cast (by omega : h≤2)
  have eq : measure4 R p s ((h*C+4:ℤ):F) h h h =
      lineHeight R (4-h*(R-C)) h (p-s) (2*R-(p+s)) := by
    unfold measure4 lineHeight
    push_cast
    ring_nf
  rw [eq] at minimal
  have aux (x : c=b) (y : d=b) (t : 0<b) : ((h:F)=(b:F) ∨ 2*(h:F)≤(b:F)) ∧
        ∃ i : ℤ, (a:F)=(b:F)*C+4*(i:F) := by
    rw [x,y] at lat
    obtain ⟨m,i,mi⟩ := ppwLine lat t
    refine ⟨?_,i,?_⟩
    · exact_mod_cast m
    · exact_mod_cast mi
  obtain ⟨x,y,u,v⟩ := exactMinimum bp rg cp' dc p0 s0 pr sr h1 h2 np ori aux minimal
  have z : b=h := by exact_mod_cast u
  exact ⟨by exact_mod_cast v,z,x.trans z,y.trans z⟩
#print axioms ppwRot
#print axioms ppwSign
#print axioms ppwLine
#print axioms ppwPlus
#print axioms ppwChoice
#check ppwChoice
end Cyclic88
