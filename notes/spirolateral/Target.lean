-- Specification of the area and the generating function.
import Walk
import Count
namespace Spiral
open Dir Tail
set_option autoImplicit false

def origin : Frame := ⟨E,0,0⟩
def atOrigin (r : Tail) (m : Nat) (p : Cell) : Frame × Int :=
  repeated p (order r m) (origin,0) (rounds r)
def centerY (r : Tail) (m : Nat) : Int :=
  match r with
  | three => 2*(m:Int)+2
  | _ => 0

-- Square of side 2*N centred at (0,centerY). Use all sufficiently large N.
def counted (r : Tail) (m N : Nat) : Int :=
  mass N (fun p => hit (atOrigin r m ⟨p.i,p.j+centerY r m⟩).2)

def residue (j : Nat) : Tail :=
  match j%3 with
  | 0 => one
  | 1 => two
  | _ => three
def seq (Nextra : Nat) : Nat → Int
  | 0 => 0
  | j+1 => counted (residue j) (j/3) (6*(j/3)+3+Nextra)

def numerator : Nat → Int
  | 1 => 1
  | 2 => 2
  | 3 => 8
  | 4 => 54
  | 5 => 34
  | 6 => 72
  | 7 => 41
  | 8 => 20
  | 9 => 16
  | _ => 0

-- Coefficient at n after multiplying by (1-X^3)^3.
-- Saturating subtraction is valid only because the constant term is zero.
def Statement : Prop :=
  ∀ extraWidth n : Nat,
    seq extraWidth n - 3*seq extraWidth (n-3) + 3*seq extraWidth (n-6)
      - seq extraWidth (n-9) = numerator n
end Spiral
