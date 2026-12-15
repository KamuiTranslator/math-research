-- R3. Derive the operational goal including least return and support.
import Raw
import Solution
namespace Spiral
open Dir Tail
set_option autoImplicit false
set_option maxHeartbeats 2000000

def quarter : Dir → Nat
  | E => 0
  | N => 1
  | W => 2
  | S => 3

theorem direction (k s : Nat) : quarter (walk k s).dir = s % 4 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [walk]
    generalize walk k s = f at *
    rcases f with ⟨d,x,y⟩
    cases d <;> simp only [advance,quarter] at * <;> omega

theorem as_step (p : Cell) (a : Frame) (d w : Int) :
    (advance a d,w + crossing p a (advance a d)) = step p d (a,w) := by
  rcases a with ⟨dir,x,y⟩
  cases dir <;> simp only [advance,crossing,step,U,Prod.mk.injEq] <;>
    grind (splits := 30)

def prefixState (p : Cell) (k s : Nat) : Frame × Int := (walk k s,winding p k s)
theorem advance_prefix (p : Cell) (k s : Nat) :
    prefixState p k (s+1) = step p (((s%k:Nat):Int)+1) (prefixState p k s) := by
  simp only [prefixState,winding,walk,as_step]

theorem within_period (p : Cell) (k j i : Nat) (hi : i ≤ k) :
    prefixState p k (j*k+i) = run p (prefixState p k (j*k)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : (j*k+i)%k = i := by
      rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt (show i<k by omega),
          Nat.mod_eq_of_lt (show i<k by omega)]
    rw [← Nat.add_assoc,advance_prefix,ih (by omega),h,run]

theorem whole_periods (p : Cell) (k j : Nat) :
    prefixState p k (j*k) = repeated p k (origin,0) j := by
  induction j with
  | zero => simp [prefixState,walk,winding,repeated]
  | succ j ih =>
    rw [Nat.succ_mul,within_period p k j k (by omega),ih,repeated]

theorem raw_eq (r : Tail) (m : Nat) (p : Cell) :
    prefixState p (order r m) (duration r m) = atOrigin r m p :=
  whole_periods p _ _

theorem least_return (r : Tail) (m : Nat) : firstBack (order r m) (duration r m) := by
  let k := order r m
  have hk : 0 < k := by cases r <;> simp [k,order,offset] <;> omega
  have hr : 0 < rounds r := by cases r <;> decide
  refine ⟨Nat.mul_pos hr hk,⟨?_,Nat.mul_mod_left _ _⟩,?_⟩
  · have h := congrArg Prod.fst ((raw_eq r m _).trans (original r m ⟨0,0⟩))
    exact h
  · intro i pos lt ret
    have hdir := direction k i
    have hret : walk k i = origin := ret.1
    rw [hret] at hdir
    have hzero : i%4=0 := hdir.symm
    obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero ret.2
    have hi : i=j*k := hj.trans (Nat.mul_comm _ _)
    rw [hi] at lt pos hzero
    have hjpos : 0 < j := by
      cases j with
      | zero => simp at pos
      | succ j => omega
    exact (phase r m).2 j hjpos ((Nat.mul_lt_mul_right hk).mp lt) hzero

theorem covered_count (r : Tail) (m N : Nat) :
    rawCount (order r m) (duration r m) N (centerY r m) = counted r m N := by
  have hw (q : Cell) : winding q (order r m) (duration r m) = (atOrigin r m q).2 :=
    congrArg Prod.snd (raw_eq r m q)
  unfold rawCount counted
  simp only [hw,hit,ne_eq,ite_not]

theorem raw_sequence (e n : Nat) : rawSeq e n = seq e n := by
  cases n with
  | zero => rfl
  | succ j => exact covered_count _ _ _

theorem full_result : RawStatement := by
  refine ⟨?_,?_,?_⟩
  · intro j
    exact ⟨(ranking j).1,(ranking j).2.1,(ranking j).2.2,least_return _ _⟩
  · intro r m N p h out
    exact (congrArg Prod.snd (raw_eq r m (shift (centerY r m) p))).trans (outside r m N p h out)
  · intro e n
    simp only [raw_sequence]
    exact generating_function e n
end Spiral
