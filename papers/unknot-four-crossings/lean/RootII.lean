import Cap86Join
import WordReceipt

/- Assembly layer for the births of type II out of the root, capped at 86.
   Cap86Join.RootClosed asks that every such birth stays in the tracked set.
   Here the sparse menu is scanned once for coverage, while each listed
   insertion gets its own proof, so the proofs can live in separate files. -/
namespace KT84.RootII
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/-- Second gap, visit sign, hand sign and order of one insertion. -/
abbrev Key := Nat × Bool × Bool × Bool
/-- The listed insertions that share a first gap. -/
abbrev Block := Nat × List Key

def into (i : Nat) (k : Key) : Diagram := KT84.FixedInsert.two d84 i k.1 k.2.1 k.2.2.1 k.2.2.2

def listed (menu : List Block) (i j : Nat) (p h r : Bool) : Bool :=
  menu.any (fun b => b.1==i && decide ((j,p,h,r)∈b.2))

def scan (menu : List Block) : Bool := KT84.FacePairs.check faces84 168 (listed menu)

def Known (table : List Row) (menu : List Block) : Prop :=
  ∀ b∈menu, ∀ k∈b.2, Upper table (into b.1 k)

theorem known_append {table : List Row} {a b : List Block} (x : Known table a) (y : Known table b) :
    Known table (a++b) := by
  intro e he
  rcases List.mem_append.mp he with m|m
  · exact x e m
  · exact y e m

theorem listed_sound {menu : List Block} {i j : Nat} {p h r : Bool} (ok : listed menu i j p h r=true) :
    ∃ b∈menu, b.1=i ∧ (j,p,h,r)∈b.2 := by
  obtain ⟨b,mem,hit⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  exact ⟨b,mem,hit.1,hit.2⟩

/-- Follows Height87.root_birth, with the Boolean entry table replaced by
    coverage of the menu and a proof for each listed insertion. -/
theorem closed {table : List Row} {menu : List Block} (covered : scan menu=true)
    (known : Known table menu) : RootClosed table := by
  intro x y root birth cap
  by_cases low : crossings y≤85
  · exact .inl (.inr (KT84.RootCurl.rise root birth low))
  have n : crossings x=84 := root.2.symm.trans rfl
  cases birth.2.2 with
  | @one w i p h base site high =>
    have size := high.2
    rw [addI_length] at size
    have old := base.1.2
    omega
  | @two w i g p h r base site high =>
    let yy : Cell := ⟨y,birth.2.1⟩
    obtain ⟨I,J,P,H,R,le,lt,view⟩ := KT84.SortedMenu.all (row:=rootCell) (parent:=⟨x,birth.1⟩)
      (high:=yy) root (by decide) p h r base site high
    have found : listed menu I J P H R=true := KT84.FacePairs.root (high:=yy) covered le lt view
    obtain ⟨b,mem,first,hit⟩ := listed_sound found
    have good := known b mem _ hit
    rw [first] at good
    have which := KT84.RawCandidates.same (row:=rootCell) (high:=yy) le P H R view
    exact .inr (KT84.Height87.carry good (KT84.Equivalence.same_sym which))

/-- An insertion whose orbit is that of a tracked 86 diagram. -/
theorem reach {table : List Row} {d : Diagram} {i c : Nat} {k : Key} (old : Upper table d)
    (cost : crossings d=crossings (into i k))
    (ok : KT84.WordReceipt.check d (decode (into i k)) c=true) : Upper table (into i k) :=
  KT84.Height87.carry old (KT84.WordReceipt.same cost ok)

def curl (i : Nat) (p h : Bool) : Diagram := KT84.Peel.mark (KT84.CutMark.cut d84 i) p h

/-- Proposed faces after one curl at gap i. Only the checker's answer is used. -/
def curlFaces (i : Nat) (p h : Bool) : KamuiKnot.Sphere.FaceTable :=
  (faces84.map (fun w => w.flatMap (fun q =>
    let t := (q+336-2*i)%336
    t :: (if t=335 then (if p==h then [339] else [338,339])
      else if t=0 then (if p==h then [337,336] else [336]) else [])))) ++
    [[if p==h then 338 else 337]]

/-- Both gaps coincide and the second pair is reversed: a curl on a curl. -/
def curlOK (i : Nat) (p h : Bool) : Bool :=
  KamuiKnot.Sphere.check (diagram (curl i p h)) (curlFaces i p h) &&
  decide (KT84.Peel.mark (KT84.CutMark.cut (curl i p h) 169) p (!h) =
    KT84.CutMark.cut (into i (i,p,h,true)) (i+3))

theorem nested {table : List Row} {i : Nat} {p h : Bool} (ok : curlOK i p h=true) :
    Upper table (into i (i,p,h,true)) := by
  simp only [curlOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have valid : Valid (curl i p h) := ⟨KT84.CutMark.signed (d:=d84) valid_start i p h,_,ok.1⟩
  refine .inl ⟨⟨curl i p h,valid⟩,⟨i,p,h,KT84.Kernel.same_refl _⟩,169,p,!h,?_⟩
  change Same (into i (i,p,h,true)) (KT84.Peel.mark (KT84.CutMark.cut (curl i p h) 169) p (!h))
  rw [ok.2]
  exact KT84.CutMark.same _ _

theorem reject_empty : scan []=false := by decide +kernel

#print axioms known_append
#print axioms closed
#print axioms reach
#print axioms nested
#print axioms reject_empty
end KT84.RootII
