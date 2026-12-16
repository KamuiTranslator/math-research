import Top87T
import Tab86T

namespace KT84.Top87
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.Tops
open KT84.Peel (mark)
open KT84.CutMark (cut)
open KT84.FixedInsert (two)
open KT84.Cap86Join (all_cons all_nil)
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Checks for the listed rows of part 20. -/
noncomputable def x117307_1 : Diagram := ⟨[5, 32, -16, -33, 25, 34, -35, -10, 36, 20, -7, -37, 18, 38, -34, -39, -30, 40, 12, -28, -1, -36, 9, 41, -38, -26, 33, -42, 31, -22, -40, 29, -3, 35, -41, -19, 37, 27, -32, 15, 42, 24, 39, 43, 44, 45, 46, -47, 48, 49, -50, -51, 52, 53, -54, -55, 56, -46, -57, 58, -59, -60, 61, 50, -62, -63, 55, 64, -65, -44, -66, -67, 68, 59, -69, -48, 63, 70, -53, -71, 72, 65, -73, -56, 47, 74, -58, -75, 67, 76, -77, -52, 78, 62, -49, -79, 60, 80, -76, -81, -43, -72, 82, 54, -70, -78, 51, 83, -80, -68, 75, -84, -45, 73, -64, -82, 71, 77, -83, -61, 79, 69, -74, 57, 84, 66, 81, 3, 4, 1, 2, 85, 86, -5, 6, 7, -8, -9, 10, -4, 11, -12, -13, 14, -15, 16, -17, -18, 19, 8, -20, -2, -21, 13, 22, -23, -24, -25, 26, 17, -27, -6, -85, 21, 28, -11, -29, 30, 23, -31, -14, -86, -87, 87], [1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1]⟩
theorem quiet117307 : quiet e117307=true := by decide +kernel
theorem third117307 : KT84.Tops.sideCheck e117307 [⟨3,24,35,0,e117250⟩,⟨46,44,5,127,x117307_1⟩]=true := by decide +kernel
theorem reach117307 : ∀ s∈([⟨3,24,35,0,e117250⟩,⟨46,44,5,127,x117307_1⟩] : List Site), Reach KT84.Tab86.table peaks s.dest :=
  all_cons (Reach.top (m117250 top19) rfl) (all_cons (Reach.one (k:=45) (p:=false) (h:=true) (KT84.Tab86.sub53 _ (List.mem_of_getElem? (i:=10) rfl) : KT84.Tab86.r117248∈KT84.Tab86.table) (by decide +kernel)) (all_nil))
theorem shut117307 : Closed KT84.Tab86.table peaks t117307 := closed (r:=t117307) quiet117307 third117307 reach117307
theorem quiet117371 : quiet e117371=true := by decide +kernel
theorem third117371 : KT84.Tops.sideCheck e117371 [⟨0,134,162,0,e117305⟩]=true := by decide +kernel
theorem reach117371 : ∀ s∈([⟨0,134,162,0,e117305⟩] : List Site), Reach KT84.Tab86.table peaks s.dest :=
  all_cons (Reach.top (m117305 top19) rfl) (all_nil)
theorem shut117371 : Closed KT84.Tab86.table peaks t117371 := closed (r:=t117371) quiet117371 third117371 reach117371
theorem quiet117372 : quiet e117372=true := by decide +kernel
theorem third117372 : KT84.Tops.sideCheck e117372 [⟨4,8,36,0,e117306⟩]=true := by decide +kernel
theorem reach117372 : ∀ s∈([⟨4,8,36,0,e117306⟩] : List Site), Reach KT84.Tab86.table peaks s.dest :=
  all_cons (Reach.top (m117306 top19) rfl) (all_nil)
theorem shut117372 : Closed KT84.Tab86.table peaks t117372 := closed (r:=t117372) quiet117372 third117372 reach117372
theorem part20 : ∀ r∈peaks20, Closed KT84.Tab86.table peaks r :=
  all_cons shut117307 (all_cons shut117371 (all_cons shut117372 (all_nil)))
#print axioms part20
end KT84.Top87
