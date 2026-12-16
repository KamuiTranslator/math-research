import TwoBirth

namespace KT84.SortedBirth
open H7.Raw H7.Raw.Local KT84.Guarded

def swap (n k : Nat) := if k=n+1 then n+2 else if k=n+2 then n+1 else k

theorem twice (n k : Nat) : swap n (swap n k)=k := by
  unfold swap
  repeat' split
  all_goals omega

theorem fixed {w : Word} {n : Nat} (size : Bounded w n) : w.map (renamed (swap n))=w := by
  suffices h : w.map (renamed (swap n))=w.map id by simpa using h
  apply List.map_congr_left
  intro v hv
  have inRange := size v hv
  have l : v.name≠n+1 := by omega
  have r : v.name≠n+2 := by omega
  simp [renamed,swap,l,r]

theorem linear (a b c : Word) (n : Nat) (p h r : Bool) :
    addII (a++(b++c)) n a.length b.length p h r =
    a ++ pair (n+1) (n+2) p h (!h) ++ b ++ mates (n+1) (n+2) p h (!h) r ++ c := by
  simp [addII]

/-- The second insertion straddles the original cut. Make that site
    first. When the two strands traverse the lens in opposite orders,
    the two fresh names and their hands are exchanged together. -/
theorem wrap (a b c : Word) (n : Nat) (p h r : Bool)
    (sa : Bounded a n) (sb : Bounded b n) (sc : Bounded c n) :
    Orbit (addII ((c++a)++b) n 0 (c++a).length p h r)
          (addII (a++(b++c)) n a.length b.length (!p) (if r then !h else h) r) := by
  let x := pair (n+1) (n+2) p h (!h)
  let y := mates (n+1) (n+2) p h (!h) r
  have raw : addII ((c++a)++b) n 0 (c++a).length p h r=(x++c)++(a++y++b) := by
    simp only [addII,List.take_zero,List.drop_zero,List.nil_append,List.take_left,List.drop_left]
    simp [x,y,List.append_assoc]
  rw [raw,linear]
  have turn := Orbit.cut (x++c) (a++y++b)
  apply turn.chain
  cases r with
  | false =>
    simpa [x,y,mates,List.append_assoc] using (Orbit.refl ((a++y++b)++(x++c)))
  | true =>
    have rename := Orbit.relabel ((a++y++b)++(x++c)) (swap n) (fun u _ v _ eq =>
      (twice n u.name).symm.trans ((congrArg (swap n) eq).trans (twice n v.name)))
    have neq : n+2≠n+1 := by omega
    simpa [x,y,List.map_append,fixed sa,fixed sb,fixed sc,pair,mates,renamed,swap,neq,List.append_assoc] using rename

#print axioms twice
#print axioms wrap
end KT84.SortedBirth
