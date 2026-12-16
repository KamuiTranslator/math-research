import SortedMenu
import Representative

/- The following Tree02 section is byte-identical to the operator used by
   the NCP Short12b and Top15 checkers. Section SHA256 510e33c1d98d6f7e74137c4e22132004e867a367aaafe1471b75e88246b1efa2. -/
namespace KT84.Tree02
open H7.Raw H7.Raw.Local KT84.Kernel

structure Op where
  kind : Int
  i : Nat
  j : Nat
  t : Nat

def parseOp (s : String) : Option Op := do
  let [k,i,j,t] := s.splitOn "," | none
  return ⟨← k.toInt?, ← i.toNat?, ← j.toNat?, ← t.toNat?⟩

def sign (p : Bool) (n : Nat) : Int :=
  if p then Int.ofNat n else -(Int.ofNat n)

def put (d : Diagram) (m : Op) : Option Diagram := do
  let n := crossings d
  let len := d.visits.length
  let i := m.i
  let j := m.j
  let t := m.t
  if m.kind = 1 ∨ m.kind = 2 then
    guard (i < len ∧ n + m.kind.natAbs ≤ 87)
    let pos := t % 2 == 0
    let x := sign pos (n+1)
    let h := sign (t / 2 % 2 == 0) 1
    if m.kind = 1 then
      guard (j = 0 ∧ t < 4)
      return ⟨d.visits.take i ++ [x,-x] ++ d.visits.drop i,d.hands ++ [h]⟩
    guard (i ≤ j ∧ j < len ∧ t < 8)
    let y := sign pos (n+2)
    let pair2 := if t < 4 then [-x,-y] else [-y,-x]
    return ⟨d.visits.take i ++ [x,y] ++ ((d.visits.drop i).take (j-i)) ++ pair2 ++
      d.visits.drop j,d.hands ++ [h,-h]⟩
  if m.kind = -1 ∨ m.kind = -2 then
    guard (0 < i ∧ i ≤ n ∧ t = 0)
    guard ((m.kind = -1 ∧ j = 0) ∨ (m.kind = -2 ∧ i < j ∧ j ≤ n))
    let y := if j = 0 then i else j
    let w := d.visits.filterMap fun z =>
      if z.natAbs = i ∨ z.natAbs = y then none
      else some (sign (z > 0) (rank i y z.natAbs))
    let h := d.hands.zipIdx.filterMap fun (v,k) =>
      if k+1 = i ∨ k+1 = y then none else some v
    return ⟨w,h⟩
  guard (m.kind = 3 ∧ i+1 < j ∧ j+1 < t ∧ t < len ∧ (t+1)%len ≠ i)
  -- The same three disjoint transpositions as flip3, in array form.
  let v := d.visits.toArray
  return ⟨(List.range len).map (fun k => v[exch d i (exch d j (exch d t k))]?.getD 0),d.hands⟩

end KT84.Tree02

namespace KT84.FixedInsert
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded
open KT84.Peel (tag sign labelsOK visit)
open KT84.RemoteIII (read_prefix read_suffix)

/-- Bit zero represents a positive visit or hand. Bit two reverses the
    order at the second gap. -/
def mask (p h r : Bool) : Nat := (if p then 0 else 1)+(if h then 0 else 2)+(if r then 4 else 0)

def two (d : Diagram) (i j : Nat) (p h r : Bool) : Diagram :=
  let x := tag (crossings d) p
  let y := tag (crossings d+1) p
  let second := if r then [-y,-x] else [-x,-y]
  ⟨d.visits.take i ++ [x,y] ++ (d.visits.drop i).take (j-i) ++ second ++ d.visits.drop j,
    d.hands++[sign h,-sign h]⟩

theorem put (d : Diagram) {i j : Nat} (p h r : Bool) (le : i≤j) (bound : j<d.visits.length)
    (cap : crossings d+2≤87) :
    KT84.Tree02.put d ⟨2,i,j,mask p h r⟩=some (two d i j p h r) := by
  have first : i<d.visits.length := by omega
  cases p <;> cases h <;> cases r <;>
    simp [KT84.Tree02.put,KT84.Tree02.sign,tag,sign,two,mask,le,bound,first,cap,guard]
  all_goals repeat' apply And.intro
  all_goals first | rfl | omega

theorem tag_neg (n : Nat) (s : Bool) : -(tag n s) = tag n (!s) := by cases s <;> rfl

theorem tip (d : Diagram) (s h : Bool) :
    visit (d.hands++[sign h,-sign h]) (tag (crossings d) s)=⟨crossings d+1,s,h⟩ ∧
    visit (d.hands++[sign h,-sign h]) (tag (crossings d+1) s)=⟨crossings d+2,s,!h⟩ := by
  have one : (d.hands++[sign h,-sign h])[crossings d]?=some (sign h) :=
    read_suffix d.hands [sign h,-sign h] 0
  have next : (d.hands++[sign h,-sign h])[crossings d+1]?=some (-sign h) :=
    read_suffix d.hands [sign h,-sign h] 1
  simp only [visit,KT84.Peel.tag_abs,KT84.Peel.tag_over,Nat.add_sub_cancel,one,next,Option.getD_some]
  cases h <;> constructor <;> rfl

theorem decoded (d : Diagram) {i j : Nat} (le : i≤j) (p h r : Bool) (lab : labelsOK d) :
    decode (two d i j p h r)=addII (decode d) (crossings d) i (j-i) p h r := by
  let V := visit (d.hands++[sign h,-sign h])
  have keep : d.visits.map V=decode d := by
    apply List.map_congr_left
    intro z hz
    obtain ⟨pos,bd⟩ := lab z hz
    change z.natAbs≤d.hands.length at bd
    simp only [V,visit,read_prefix d.hands _ (by omega : z.natAbs-1<d.hands.length)]
  have old : decode (two d i j p h r) = (two d i j p h r).visits.map V := rfl
  rw [old]
  have order : i+(j-i)=j := by omega
  have x := (tip d p h).1
  have y := (tip d p h).2
  have X := (tip d (!p) h).1
  have Y := (tip d (!p) h).2
  cases r <;> simp [two,List.map_take,List.map_drop,← keep,addII,mates,pair,V,tag_neg,x,y,X,Y,List.drop_drop,order]

theorem signed {d : Diagram} (v : Valid d) (i j : Nat) (p h r : Bool) :
    validSigns (two d i j p h r)=true := by
  cases h <;> simpa [validSigns,two,sign] using v.1

theorem range {d : Diagram} (lab : labelsOK d) (i j : Nat) (p h r : Bool) :
    labelsOK (two d i j p h r) := by
  intro z hz
  have old {t : Int} (ht : t∈d.visits) : 0<t.natAbs ∧ t.natAbs≤crossings (two d i j p h r) := by
    obtain ⟨pos,bd⟩ := lab t ht
    have cost : crossings (two d i j p h r)=crossings d+2 := by simp [two,crossings]
    omega
  have tags (b : Bool) : 0<(tag (crossings d) b).natAbs ∧ (tag (crossings d) b).natAbs ≤ crossings (two d i j p h r) ∧
      0<(tag (crossings d+1) b).natAbs ∧ (tag (crossings d+1) b).natAbs ≤ crossings (two d i j p h r) := by
    simp [KT84.Peel.tag_abs,two,crossings]
  simp only [two,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with (((a|a)|a)|a)|a
  · exact old (List.mem_of_mem_take a)
  · rcases a with rfl|rfl
    · exact ⟨(tags p).1,(tags p).2.1⟩
    · exact (tags p).2.2
  · exact old (List.mem_of_mem_drop (List.mem_of_mem_take a))
  · cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false,tag_neg] at a <;>
      rcases a with rfl|rfl <;> first | exact (tags (!p)).2.2 | exact ⟨(tags (!p)).1,(tags (!p)).2.1⟩
  · exact old (List.mem_of_mem_drop a)

#print axioms put
#print axioms decoded
#print axioms signed
#print axioms range
end KT84.FixedInsert
