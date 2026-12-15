import FourSpec
namespace Four
set_option autoImplicit false
set_option maxHeartbeats 1500000

def rise (n x : Int) :=
  2*x+1 - max (x+1-n) 0 * max (x+1-n) 0 + max (x-n) 0 * max (x-n) 0

theorem rise_ge (n x : Int) (hn : 1 ≤ n) (hx : 1 ≤ x) : 2 ≤ rise n x := by
  unfold rise
  by_cases h : x < n
  · rw [show max (x+1-n) 0 = 0 by omega, show max (x-n) 0 = 0 by omega]
    omega
  · rw [show max (x+1-n) 0 = x+1-n by omega, show max (x-n) 0 = x-n by omega]
    have e : (x+1-n)*(x+1-n)=(x-n)*(x-n)+2*(x-n)+1 := by grind
    omega

theorem phi_step (n x y : Int) (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    phi n x y + 4 ≤ phi n (x+1) (y+1) := by
  have a := rise_ge n x hn hx
  have b := rise_ge n y hn hy
  have e : phi n (x+1) (y+1) = phi n x y + rise n x + rise n y := by
    unfold phi rise
    grind
  omega

theorem phi_many (n x y : Int) (s : Nat) (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    phi n x y + 4*(s:Int) ≤ phi n (x+s) (y+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have z := phi_step n (x+s) (y+s) hn (by omega) (by omega)
    rw [Int.natCast_succ,← Int.add_assoc x,← Int.add_assoc y]
    omega

theorem phi_close (n x y s : Int) (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hx' : 1 ≤ x+s) (hy' : 1 ≤ y+s)
    (h : Close (phi n x y) (phi n (x+s) (y+s))) : s=0 := by
  unfold Close at h
  by_cases pos : 0 ≤ s
  · have a := phi_many n x y s.toNat hn hx hy
    rw [Int.toNat_of_nonneg pos] at a
    omega
  · have a := phi_many n (x+s) (y+s) (-s).toNat hn hx' hy'
    rw [Int.toNat_of_nonneg (by omega),show x+s+-s=x by omega,show y+s+-s=y by omega] at a
    omega

theorem two_y_out (n a b : Int) (hn : 1 ≤ n) (hab : Close a b) : ¬ TwoY n a b := by
  rintro ⟨p,q,k,_,x,y,u,v,ne,ea,eb⟩
  let s := -(2*p+q)-k
  have h1 : n+p+s=n-p-q-k := by dsimp [s]; omega
  have h2 : n+p+q+s=n-p-k := by dsimp [s]; omega
  have sym : phi n (n-p-k) (n-p-q-k) = phi n (n-p-q-k) (n-p-k) := by
    unfold phi; grind
  rw [ea,eb,sym,← h1,← h2] at hab
  have hh := phi_close n (n+p) (n+p+q) s hn x y (by omega) (by omega) hab
  dsimp [s] at hh
  omega

theorem wedge_gaps (n p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : p+q < n) :
    F n p q - F n q (-(p+q)) = q*(6*n-4*p-3*q) ∧
    F n (-(p+q)) p - F n p q = 2*p*(3*n+q) := by
  have e (z : Int) (hz : 0 ≤ z) : (if z>0 then z*z else 0) = z*z := by
    split
    · rfl
    · have : z=0 := by omega
      subst z; decide
  have r : (if -(p+q)<0 then -(p+q)* -(p+q) else 0) = (p+q)*(p+q) := by
    split
    · grind
    · have : p+q=0 := by omega
      rw [this]; decide
  simp only [F,e p hp,e q hq,r,if_neg (show ¬ p<0 by omega),if_neg (show ¬ q<0 by omega),
             if_neg (show ¬ -(p+q)>0 by omega)]
  grind

theorem large_or_zero (x y : Int) (hx : 0 ≤ x) (hy : 2 ≤ y) :
    x*y=0 ∨ 2 ≤ x*y := by
  by_cases h : x=0
  · left; rw [h,Int.zero_mul]
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) (show 0 ≤ y by omega)
    omega

theorem yt_out (n a b : Int) (hab : Close a b) : ¬ YT n a b := by
  rintro ⟨p,q,hp,hq,hd,ne,h⟩
  obtain ⟨x,y⟩ := wedge_gaps n p q hp hq hd
  have j := large_or_zero q (6*n-4*p-3*q) hq (by omega)
  have k := large_or_zero (2*p) (3*n+q) (by omega) (by omega)
  unfold Close at hab
  rcases h with h|h|h <;> omega
end Four
