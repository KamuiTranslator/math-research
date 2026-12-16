import Tab86T
import Top87T
import SeedSide

namespace KT84.Edge87
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87 KT84.SeedSide
open KT84.Peel (mark)
open KT84.CutMark (cut)
open KT84.Cap86Join (all_cons all_nil)
open KT84.Tops (Reach Site Peak)
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

/- Moves next to a curl on 24 core rows. -/
theorem each83 {P : Bool → Bool → Prop} (a : P false false) (b : P false true) (c : P true false) (d : P true true) :
    ∀ s h, P s h := by
  intro s h
  cases s <;> cases h <;> assumption
theorem gaps116455 : gapCheck KT84.Tab86.r116455.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 85, 11, 29, 86, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 86, 35, 10, 85, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 35, 29, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116455 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116455.val :=
  fringe gaps116455 (all_nil)
theorem gaps116456 : gapCheck KT84.Tab86.r116456.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 85, 11, 29, 86, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 86, 40, 12, 85, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 29, 40, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [35, 39, 61, 65]=true := by decide +kernel
theorem edge116456_35_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 35) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_35_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 35) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_35_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 35) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_35_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 35) true true :=
  edge (sites:=[⟨171,173,29,37,KT84.Top87.e116592⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116592 KT84.Top87.top16) rfl) (all_nil))
theorem edge116456_39_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 39) false false :=
  edge (sites:=[⟨173,21,171,41,KT84.Top87.e116593⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116593 KT84.Top87.top16) rfl) (all_nil))
theorem edge116456_39_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 39) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_39_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 39) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_39_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 39) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_61_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 61) false false :=
  edge (sites:=[⟨173,149,171,63,KT84.Top87.e116594⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116594 KT84.Top87.top16) rfl) (all_nil))
theorem edge116456_61_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 61) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_61_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 61) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_61_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 61) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_65_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 65) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_65_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 65) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_65_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 65) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116456_65_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116456.val 65) true true :=
  edge (sites:=[⟨171,173,141,67,KT84.Top87.e116595⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116595 KT84.Top87.top17) rfl) (all_nil))
theorem fringe116456 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116456.val :=
  fringe gaps116456 (all_cons (each83 edge116456_35_00 edge116456_35_01 edge116456_35_10 edge116456_35_11) (all_cons (each83 edge116456_39_00 edge116456_39_01 edge116456_39_10 edge116456_39_11) (all_cons (each83 edge116456_61_00 edge116456_61_01 edge116456_61_10 edge116456_61_11) (all_cons (each83 edge116456_65_00 edge116456_65_01 edge116456_65_10 edge116456_65_11) (all_nil)))))
theorem gaps116461 : gapCheck KT84.Tab86.r116461.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 23, 22, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 85, 30, 23, 86, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 40, 30, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 86, 22, 40, 85, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [37, 41, 73, 77]=true := by decide +kernel
theorem edge116461_37_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 37) false false :=
  edge (sites:=[⟨173,39,171,39,KT84.Top87.e116596⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116596 KT84.Top87.top17) rfl) (all_nil))
theorem edge116461_37_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 37) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_37_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 37) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_37_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 37) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_41_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 41) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_41_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 41) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_41_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 41) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_41_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 41) true true :=
  edge (sites:=[⟨171,173,31,43,KT84.Top87.e116597⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116597 KT84.Top87.top17) rfl) (all_nil))
theorem edge116461_73_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 73) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_73_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 73) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_73_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 73) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_73_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 73) true true :=
  edge (sites:=[⟨171,173,139,75,KT84.Top87.e116598⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116598 KT84.Top87.top17) rfl) (all_nil))
theorem edge116461_77_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 77) false false :=
  edge (sites:=[⟨173,131,171,79,KT84.Top87.e116599⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116599 KT84.Top87.top17) rfl) (all_nil))
theorem edge116461_77_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 77) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_77_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 77) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116461_77_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116461.val 77) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116461 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116461.val :=
  fringe gaps116461 (all_cons (each83 edge116461_37_00 edge116461_37_01 edge116461_37_10 edge116461_37_11) (all_cons (each83 edge116461_41_00 edge116461_41_01 edge116461_41_10 edge116461_41_11) (all_cons (each83 edge116461_73_00 edge116461_73_01 edge116461_73_10 edge116461_73_11) (all_cons (each83 edge116461_77_00 edge116461_77_01 edge116461_77_10 edge116461_77_11) (all_nil)))))
theorem gaps116466 : gapCheck KT84.Tab86.r116466.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 16, 15, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 85, 16, 33, 86, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 42, 33, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 85, 15, 42, 86, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [43, 82]=true := by decide +kernel
theorem edge116466_43_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116466.val 43) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116466_43_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116466.val 43) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116466_43_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116466.val 43) true false :=
  edge (sites:=[⟨171,38,173,45,KT84.Top87.e116601⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116601 KT84.Top87.top17) rfl) (all_nil))
theorem edge116466_43_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116466.val 43) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116466_82_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116466.val 82) false false :=
  edge (sites:=[⟨173,132,171,84,KT84.Top87.e116602⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116602 KT84.Top87.top17) rfl) (all_nil))
theorem edge116466_82_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116466.val 82) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116466_82_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116466.val 82) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116466_82_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116466.val 82) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116466 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116466.val :=
  fringe gaps116466 (all_cons (each83 edge116466_43_00 edge116466_43_01 edge116466_43_10 edge116466_43_11) (all_cons (each83 edge116466_82_00 edge116466_82_01 edge116466_82_10 edge116466_82_11) (all_nil)))
theorem gaps116469 : gapCheck KT84.Tab86.r116469.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 25, 24, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 85, 33, 25, 86, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 42, 33, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 85, 42, 24, 86, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116469 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116469.val :=
  fringe gaps116469 (all_nil)
theorem gaps116470 : gapCheck KT84.Tab86.r116470.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 26, 25, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 85, 25, 34, 86, 35, 10, 36, 20, 7, 37, 18, 34, 38, 39, 1, 30, 40, 12, 28, 36, 9, 41, 86, 38, 26, 85, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [45, 71]=true := by decide +kernel
theorem edge116470_45_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116470.val 45) false false :=
  edge (sites:=[⟨173,25,171,47,KT84.Top87.e116604⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116604 KT84.Top87.top17) rfl) (all_nil))
theorem edge116470_45_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116470.val 45) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116470_45_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116470.val 45) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116470_45_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116470.val 45) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116470_71_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116470.val 71) false false :=
  edge (sites:=[⟨173,145,171,73,KT84.Top87.e116605⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116605 KT84.Top87.top17) rfl) (all_nil))
theorem edge116470_71_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116470.val 71) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116470_71_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116470.val 71) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116470_71_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116470.val 71) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116470 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116470.val :=
  fringe gaps116470 (all_cons (each83 edge116470_45_00 edge116470_45_01 edge116470_45_10 edge116470_45_11) (all_cons (each83 edge116470_71_00 edge116470_71_01 edge116470_71_10 edge116470_71_11) (all_nil)))
theorem gaps116473 : gapCheck KT84.Tab86.r116473.val [1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 85, 35, 10, 86, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 86, 9, 41, 85, 38, 26, 33, 42, 3, 31, 22, 40, 29, 41, 35, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [51, 65]=true := by decide +kernel
theorem edge116473_51_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116473.val 51) false false :=
  edge (sites:=[⟨173,13,171,53,KT84.Top87.e116606⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116606 KT84.Top87.top17) rfl) (all_nil))
theorem edge116473_51_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116473.val 51) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116473_51_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116473.val 51) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116473_51_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116473.val 51) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116473_65_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116473.val 65) false false :=
  edge (sites:=[⟨173,157,171,67,KT84.Top87.e116607⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116607 KT84.Top87.top17) rfl) (all_nil))
theorem edge116473_65_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116473.val 65) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116473_65_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116473.val 65) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116473_65_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116473.val 65) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116473 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116473.val :=
  fringe gaps116473 (all_cons (each83 edge116473_51_00 edge116473_51_01 edge116473_51_10 edge116473_51_11) (all_cons (each83 edge116473_65_00 edge116473_65_01 edge116473_65_10 edge116473_65_11) (all_nil)))
theorem gaps116476 : gapCheck KT84.Tab86.r116476.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 19, 18, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 85, 18, 38, 86, 34, 39, 1, 30, 40, 12, 28, 36, 9, 38, 41, 26, 33, 42, 3, 31, 22, 40, 29, 35, 86, 41, 19, 85, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [53, 81]=true := by decide +kernel
theorem edge116476_53_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116476.val 53) false false :=
  edge (sites:=[⟨173,27,171,55,KT84.Top87.e116608⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116608 KT84.Top87.top17) rfl) (all_nil))
theorem edge116476_53_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116476.val 53) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116476_53_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116476.val 53) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116476_53_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116476.val 53) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116476_81_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116476.val 81) false false :=
  edge (sites:=[⟨173,143,171,83,KT84.Top87.e116609⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116609 KT84.Top87.top17) rfl) (all_nil))
theorem edge116476_81_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116476.val 81) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116476_81_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116476.val 81) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116476_81_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116476.val 81) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116476 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116476.val :=
  fringe gaps116476 (all_cons (each83 edge116476_53_00 edge116476_53_01 edge116476_53_10 edge116476_53_11) (all_cons (each83 edge116476_81_00 edge116476_81_01 edge116476_81_10 edge116476_81_11) (all_nil)))
theorem gaps116479 : gapCheck KT84.Tab86.r116479.val [81, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 85, 39, 1, 86, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 43, 39, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 86, 81, 43, 85, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 1] []=true := by decide +kernel
theorem fringe116479 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116479.val :=
  fringe gaps116479 (all_nil)
theorem gaps116482 : gapCheck KT84.Tab86.r116482.val [81, 1, 2, 86, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 24, 2, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 1, 39, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 86, 24, 39, 43, 85, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 43, 81, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 85] []=true := by decide +kernel
theorem fringe116482 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116482.val :=
  fringe gaps116482 (all_nil)
theorem gaps116483 : gapCheck KT84.Tab86.r116483.val [81, 1, 86, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 1, 39, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 86, 39, 43, 44, 85, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 66, 44, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 43, 81, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 85, 66] []=true := by decide +kernel
theorem fringe116483 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116483.val :=
  fringe gaps116483 (all_nil)
theorem gaps116484 : gapCheck KT84.Tab86.r116484.val [81, 86, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 86, 43, 44, 45, 85, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 66, 44, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 43, 81, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 45, 84, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 85, 84, 66] []=true := by decide +kernel
theorem fringe116484 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116484.val :=
  fringe gaps116484 (all_nil)
theorem gaps116485 : gapCheck KT84.Tab86.r116485.val [81, 86, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 86, 43, 44, 45, 85, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 66, 44, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 43, 81, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 45, 84, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 85, 84, 66] []=true := by decide +kernel
theorem fringe116485 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116485.val :=
  fringe gaps116485 (all_nil)
theorem gaps116486 : gapCheck KT84.Tab86.r116486.val [81, 86, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 67, 66, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 85, 75, 67, 76, 86, 77, 52, 78, 62, 49, 79, 60, 80, 81, 76, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 84, 75, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 85, 84, 66] []=true := by decide +kernel
theorem fringe116486 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116486.val :=
  fringe gaps116486 (all_nil)
theorem gaps116487 : gapCheck KT84.Tab86.r116487.val [85, 1, 2, 3, 86, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 2, 23, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 85, 30, 23, 31, 86, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 30, 1, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 31, 3, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116487 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116487.val :=
  fringe gaps116487 (all_nil)
theorem gaps116488 : gapCheck KT84.Tab86.r116488.val [1, 85, 3, 2, 86, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 2, 22, 23, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 85, 23, 31, 86, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 31, 22, 3, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116488 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116488.val :=
  fringe gaps116488 (all_nil)
theorem gaps116489 : gapCheck KT84.Tab86.r116489.val [1, 85, 2, 3, 4, 86, 5, 6, 7, 8, 9, 10, 11, 12, 13, 4, 14, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 2, 23, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 85, 23, 31, 14, 86, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 31, 3, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [6, 45]=true := by decide +kernel
theorem edge116489_6_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116489.val 6) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116489_6_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116489.val 6) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116489_6_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116489.val 6) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116489_6_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116489.val 6) true true :=
  edge (sites:=[⟨171,173,38,8,KT84.Top87.e116620⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116620 KT84.Top87.top17) rfl) (all_nil))
theorem edge116489_45_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116489.val 45) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116489_45_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116489.val 45) false true :=
  edge (sites:=[⟨173,171,132,47,KT84.Top87.e116621⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116621 KT84.Top87.top17) rfl) (all_nil))
theorem edge116489_45_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116489.val 45) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116489_45_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116489.val 45) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116489 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116489.val :=
  fringe gaps116489 (all_cons (each83 edge116489_6_00 edge116489_6_01 edge116489_6_10 edge116489_6_11) (all_cons (each83 edge116489_45_00 edge116489_45_01 edge116489_45_10 edge116489_45_11) (all_nil)))
theorem gaps116490 : gapCheck KT84.Tab86.r116490.val [1, 85, 2, 3, 4, 86, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 4, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 24, 2, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 3, 42, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 86, 15, 42, 24, 85, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116490 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116490.val :=
  fringe gaps116490 (all_nil)
theorem gaps116491 : gapCheck KT84.Tab86.r116491.val [1, 85, 2, 3, 4, 86, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 4, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 24, 2, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 3, 42, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 86, 15, 42, 24, 85, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116491 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116491.val :=
  fringe gaps116491 (all_nil)
theorem gaps116494 : gapCheck KT84.Tab86.r116494.val [1, 2, 85, 3, 4, 5, 86, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 4, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 32, 5, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 3, 42, 31, 22, 40, 29, 35, 41, 19, 37, 27, 86, 32, 15, 42, 85, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116494 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116494.val :=
  fringe gaps116494 (all_nil)
theorem gaps116495 : gapCheck KT84.Tab86.r116495.val [1, 2, 85, 3, 4, 5, 86, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 4, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 32, 5, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 3, 42, 31, 22, 40, 29, 35, 41, 19, 37, 27, 86, 32, 15, 42, 85, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116495 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116495.val :=
  fringe gaps116495 (all_nil)
theorem gaps116496 : gapCheck KT84.Tab86.r116496.val [1, 2, 3, 85, 4, 5, 6, 86, 7, 8, 9, 10, 11, 12, 13, 14, 15, 4, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 6, 27, 21, 28, 11, 29, 30, 23, 31, 14, 32, 5, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 86, 27, 32, 15, 85, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116496 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116496.val :=
  fringe gaps116496 (all_nil)
theorem gaps116497 : gapCheck KT84.Tab86.r116497.val [1, 2, 3, 85, 4, 5, 6, 86, 7, 8, 9, 10, 11, 12, 13, 14, 15, 4, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 6, 27, 21, 28, 11, 29, 30, 23, 31, 14, 32, 5, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 86, 27, 32, 15, 85, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116497 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116497.val :=
  fringe gaps116497 (all_nil)
theorem gaps116498 : gapCheck KT84.Tab86.r116498.val [1, 2, 3, 4, 85, 5, 6, 7, 86, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 6, 27, 21, 28, 11, 29, 30, 23, 31, 14, 32, 5, 16, 33, 25, 34, 35, 10, 36, 20, 37, 7, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 86, 37, 27, 32, 85, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116498 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116498.val :=
  fringe gaps116498 (all_nil)
#print axioms fringe116455
#print axioms fringe116456
#print axioms fringe116461
#print axioms fringe116466
#print axioms fringe116469
#print axioms fringe116470
#print axioms fringe116473
#print axioms fringe116476
#print axioms fringe116479
#print axioms fringe116482
#print axioms fringe116483
#print axioms fringe116484
#print axioms fringe116485
#print axioms fringe116486
#print axioms fringe116487
#print axioms fringe116488
#print axioms fringe116489
#print axioms fringe116490
#print axioms fringe116491
#print axioms fringe116494
#print axioms fringe116495
#print axioms fringe116496
#print axioms fringe116497
#print axioms fringe116498
end KT84.Edge87
