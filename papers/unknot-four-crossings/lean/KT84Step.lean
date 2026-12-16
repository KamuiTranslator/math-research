import KT84Paint_K101

/- Paint is cut into two steps: along one edge, and past one vertex.
   EdgeStep and TurnStep are statements only. Nothing here assumes them. -/
namespace KT84.Actual

/-- The bit found at side s of a point against the bit given there. -/
noncomputable def gauge (P : Knot) (m : Coat) (o : V3) (i a b : Nat) (s : Bool) : Bool :=
  found P m o i a b s != m (place P i a b) s

/-- The gauge is the same at two points of one edge. -/
def EdgeStep : Prop :=
  ∀ P d m o, Generic P → Reads P d → Even d m → Apart P o → ∀ i a b a' b' s,
    Plain P i a b → Fair P o (spot P i a b) →
    Plain P i a' b' → Fair P o (spot P i a' b') → b*a' < b'*a →
    gauge P m o i a b s = gauge P m o i a' b' s

/-- The gauge is the same at some point before a vertex and at some point
    after it. The last vertex of the trip is not needed. -/
def TurnStep : Prop :=
  ∀ P d m o, Generic P → Reads P d → Even d m → Apart P o → ∀ i, i+1 < P.length →
    ∃ a b a' b', Plain P i a b ∧ Fair P o (spot P i a b) ∧
      Plain P (i+1) a' b' ∧ Fair P o (spot P (i+1) a' b') ∧
      ∀ s, gauge P m o i a b s = gauge P m o (i+1) a' b' s

theorem side_table : ∀ w S x y : Bool,
    ((w != ((S != true) && (x != y))) != x) = ((w != ((S != false) && (x != y))) != y) := by
  decide

/-- Both sides of one point have the same gauge. -/
theorem two_sides (P : Knot) (m : Coat) (o : V3) (i a b : Nat) :
    gauge P m o i a b true = gauge P m o i a b false := by
  unfold gauge found wall
  exact side_table _ _ _ _

#print axioms two_sides
end KT84.Actual
