import Top87B00
import Top87B01
import Top87B02
import Top87B03
import Top87B04
import Top87B05
import Top87B06
import Top87B07
import Top87B08
import Top87B09
import Top87B10
import Top87B11
import Top87B12
import Top87B13
import Top87B14
import Top87B15
import Top87B16
import Top87B17
import Top87B18
import Top87B19
import Top87B20

namespace KT84.Top87
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Tops
open KT84.Peel (mark)
open KT84.CutMark (cut)
open KT84.FixedInsert (two)
open KT84.Cap86Join (all_cons all_nil)
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- All listed rows. -/
theorem glue {P : Peak → Prop} {a b : List Peak} (x : ∀ e∈a, P e) (y : ∀ e∈b, P e) : ∀ e∈a++b, P e := by
  intro e he
  rcases List.mem_append.mp he with m|m
  · exact x e m
  · exact y e m
theorem tops : ∀ r∈peaks, Closed KT84.Tab86.table peaks r :=
  glue part0 (glue part1 (glue part2 (glue part3 (glue part4 (glue part5 (glue part6 (glue part7 (glue part8 (glue part9 (glue part10 (glue part11 (glue part12 (glue part13 (glue part14 (glue part15 (glue part16 (glue part17 (glue part18 (glue part19 (part20))))))))))))))))))))
#print axioms tops
end KT84.Top87
