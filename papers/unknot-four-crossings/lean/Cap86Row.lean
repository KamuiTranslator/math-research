import Cap86Fast

/- Row checks for the full cap-86 table. Most listed destinations are the
   flipped diagram itself, letter for letter, so equality is tried before the
   relabelling receipt. The conclusions are those of Cap86Fast. -/
namespace KT84.Cap86Row
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Cap86Join KT84.Cap86Fast
open KT84.Equivalence (same_sym same_trans)
open KT84.Kernel (flip3)
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

def landed (d : Diagram) (s : Site) : Bool :=
  decide (s.dest=flip3 d s.a s.b s.c) || s.accepted d

theorem landed_same {d : Diagram} {s : Site} (ok : landed d s=true) : Same s.dest (flip3 d s.a s.b s.c) := by
  unfold landed at ok
  rw [Bool.or_eq_true] at ok
  rcases ok with lit|word
  · rw [of_decide_eq_true lit]
    exact KT84.Kernel.same_refl _
  · unfold Site.accepted at word
    rw [Bool.and_eq_true] at word
    exact KT84.WordReceipt.same (of_decide_eq_true word.1) word.2

def sidesOK (d : Diagram) (sites : List Site) : Bool :=
  KT84.RowScan.check d (sites.map Site.edges) && sites.all (landed d)

/-- A row closes once each listed destination is tracked. -/
theorem side_closed {table : List Row} {row : Row} {sites : List Site}
    (ok : sidesOK row.val sites=true) (known : ∀ s∈sites, Upper table s.dest) : SideClosed table row := by
  intro x y eq move
  unfold sidesOK at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨e,mem,land⟩ := KT84.RowScan.third (row_valid eq move.1) (same_sym eq) ok.1 move
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have same := same_trans (landed_same (List.all_eq_true.mp ok.2 s hs)) land
  exact KT84.Height87.carry (known s hs) same

/-- An insertion that is letter for letter a tracked diagram. -/
theorem literal {table : List Row} {d e : Diagram} (old : Upper table d) (eq : d=e) : Upper table e := eq ▸ old

theorem split {P : Row → Prop} {a b : List Row} (x : ∀ r∈a, P r) (y : ∀ r∈b, P r) : ∀ r∈a++b, P r := by
  intro r hr
  rcases List.mem_append.mp hr with m|m
  · exact x r m
  · exact y r m

#print axioms landed_same
#print axioms side_closed
#print axioms literal
#print axioms split
end KT84.Cap86Row
