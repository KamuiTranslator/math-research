import SeedSide
import KT84Actual_K72

/- The statement WordBarrier of KT84Actual_K72 from the six lists of
   checks of SeedSide. Nothing is assumed beyond those lists. -/
namespace KT84.Barrier
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87

theorem word {table : List Row} {peaks : List KT84.Tops.Peak} (root : KT84.Wide.RootWide table)
    (down : ∀ r∈table, KT84.MarkedDown.Adequate KT84.CurlRows.rows (decode r.val))
    (rows : ∀ r∈table, KT84.Cap86Join.SideClosed table r)
    (tops : ∀ r∈peaks, KT84.Tops.Closed table peaks r)
    (edges : ∀ r∈table, KT84.SeedSide.Fringe table peaks r.val)
    (curls : ∀ k, k<168 → ∀ s t, KT84.SeedSide.Curls table peaks k s t) : KT84.Actual.WordBarrier :=
  fun _ _ path below => KT84.SeedSide.first_drop root down rows tops edges curls path below

#print axioms word
end KT84.Barrier
