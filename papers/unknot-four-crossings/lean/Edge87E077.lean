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

/- Moves next to a curl on 30 core rows. -/
theorem each77 {P : Bool → Bool → Prop} (a : P false false) (b : P false true) (c : P true false) (d : P true true) :
    ∀ s h, P s h := by
  intro s h
  cases s <;> cases h <;> assumption
theorem gaps1829 : gapCheck KT84.Tab86.r1829.val [1, 2, 3, 4, 5, 6, 7, 8, 85, 9, 86, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 41, 9, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 86, 41, 85, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1829 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1829.val :=
  fringe gaps1829 (all_nil)
theorem gaps1830 : gapCheck KT84.Tab86.r1830.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 85, 10, 86, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 36, 10, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 86, 36, 85, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [9, 67]=true := by decide +kernel
theorem edge1830_9_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1830.val 9) false false :=
  edge (sites:=[⟨173,57,171,11,KT84.Top87.e116365⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116365 KT84.Top87.top13) rfl) (all_nil))
theorem edge1830_9_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1830.val 9) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1830_9_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1830.val 9) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1830_9_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1830.val 9) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1830_67_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1830.val 67) false false :=
  edge (sites:=[⟨173,113,171,69,KT84.Top87.e116366⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116366 KT84.Top87.top13) rfl) (all_nil))
theorem edge1830_67_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1830.val 67) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1830_67_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1830.val 67) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1830_67_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1830.val 67) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1830 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1830.val :=
  fringe gaps1830 (all_cons (each77 edge1830_9_00 edge1830_9_01 edge1830_9_10 edge1830_9_11) (all_cons (each77 edge1830_67_00 edge1830_67_01 edge1830_67_10 edge1830_67_11) (all_nil)))
theorem gaps1831 : gapCheck KT84.Tab86.r1831.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 85, 10, 86, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 10, 35, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 86, 35, 85, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1831 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1831.val :=
  fringe gaps1831 (all_nil)
theorem gaps1832 : gapCheck KT84.Tab86.r1832.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 85, 10, 86, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 10, 35, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 86, 35, 85, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1832 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1832.val :=
  fringe gaps1832 (all_nil)
theorem gaps1833 : gapCheck KT84.Tab86.r1833.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 85, 11, 86, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 11, 28, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 86, 28, 85, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [13, 63]=true := by decide +kernel
theorem edge1833_13_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1833.val 13) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1833_13_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1833.val 13) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1833_13_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1833.val 13) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1833_13_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1833.val 13) true true :=
  edge (sites:=[⟨171,173,49,15,KT84.Top87.e116369⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116369 KT84.Top87.top13) rfl) (all_nil))
theorem edge1833_63_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1833.val 63) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1833_63_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1833.val 63) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1833_63_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1833.val 63) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1833_63_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1833.val 63) true true :=
  edge (sites:=[⟨171,173,121,65,KT84.Top87.e116370⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116370 KT84.Top87.top13) rfl) (all_nil))
theorem fringe1833 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1833.val :=
  fringe gaps1833 (all_cons (each77 edge1833_13_00 edge1833_13_01 edge1833_13_10 edge1833_13_11) (all_cons (each77 edge1833_63_00 edge1833_63_01 edge1833_63_10 edge1833_63_11) (all_nil)))
theorem gaps1834 : gapCheck KT84.Tab86.r1834.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 85, 11, 86, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 29, 11, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 86, 29, 85, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1834 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1834.val :=
  fringe gaps1834 (all_nil)
theorem gaps1835 : gapCheck KT84.Tab86.r1835.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 85, 11, 86, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 29, 11, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 86, 29, 85, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1835 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1835.val :=
  fringe gaps1835 (all_nil)
theorem gaps1836 : gapCheck KT84.Tab86.r1836.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 85, 12, 86, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 86, 28, 85, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 28, 12, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [11, 39]=true := by decide +kernel
theorem edge1836_11_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1836.val 11) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1836_11_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1836.val 11) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1836_11_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1836.val 11) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1836_11_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1836.val 11) true true :=
  edge (sites:=[⟨171,173,27,13,KT84.Top87.e116374⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116374 KT84.Top87.top14) rfl) (all_nil))
theorem edge1836_39_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1836.val 39) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1836_39_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1836.val 39) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1836_39_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1836.val 39) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1836_39_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1836.val 39) true true :=
  edge (sites:=[⟨171,173,143,41,KT84.Top87.e116375⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116375 KT84.Top87.top14) rfl) (all_nil))
theorem fringe1836 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1836.val :=
  fringe gaps1836 (all_cons (each77 edge1836_11_00 edge1836_11_01 edge1836_11_10 edge1836_11_11) (all_cons (each77 edge1836_39_00 edge1836_39_01 edge1836_39_10 edge1836_39_11) (all_nil)))
theorem gaps1837 : gapCheck KT84.Tab86.r1837.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 85, 12, 86, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 12, 40, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 86, 40, 85, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1837 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1837.val :=
  fringe gaps1837 (all_nil)
theorem gaps1838 : gapCheck KT84.Tab86.r1838.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 85, 12, 86, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 12, 40, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 86, 40, 85, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1838 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1838.val :=
  fringe gaps1838 (all_nil)
theorem gaps1839 : gapCheck KT84.Tab86.r1839.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 85, 13, 86, 14, 4, 15, 16, 17, 18, 19, 8, 20, 13, 21, 22, 23, 2, 24, 25, 26, 17, 27, 6, 86, 21, 85, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1839 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1839.val :=
  fringe gaps1839 (all_nil)
theorem gaps1840 : gapCheck KT84.Tab86.r1840.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 85, 13, 86, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 22, 13, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 86, 22, 85, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1840 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1840.val :=
  fringe gaps1840 (all_nil)
theorem gaps1841 : gapCheck KT84.Tab86.r1841.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 85, 13, 86, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 22, 13, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 86, 22, 85, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1841 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1841.val :=
  fringe gaps1841 (all_nil)
theorem gaps1842 : gapCheck KT84.Tab86.r1842.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 85, 14, 86, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 14, 31, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 86, 31, 85, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1842 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1842.val :=
  fringe gaps1842 (all_nil)
theorem gaps1843 : gapCheck KT84.Tab86.r1843.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 85, 14, 86, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 14, 31, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 86, 31, 85, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1843 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1843.val :=
  fringe gaps1843 (all_nil)
theorem gaps1844 : gapCheck KT84.Tab86.r1844.val [1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 85, 4, 86, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 85, 5, 86, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [14, 43]=true := by decide +kernel
theorem edge1844_14_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1844.val 14) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1844_14_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1844.val 14) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1844_14_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1844.val 14) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1844_14_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1844.val 14) true true :=
  edge (sites:=[⟨171,173,28,16,KT84.Top87.e116383⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116383 KT84.Top87.top14) rfl) (all_nil))
theorem edge1844_43_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1844.val 43) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1844_43_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1844.val 43) false true :=
  edge (sites:=[⟨173,171,142,45,KT84.Top87.e116384⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116384 KT84.Top87.top14) rfl) (all_nil))
theorem edge1844_43_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1844.val 43) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1844_43_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1844.val 43) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1844 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1844.val :=
  fringe gaps1844 (all_cons (each77 edge1844_14_00 edge1844_14_01 edge1844_14_10 edge1844_14_11) (all_cons (each77 edge1844_43_00 edge1844_43_01 edge1844_43_10 edge1844_43_11) (all_nil)))
theorem gaps1845 : gapCheck KT84.Tab86.r1845.val [1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 85, 4, 86, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 86, 3, 85, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1845 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1845.val :=
  fringe gaps1845 (all_nil)
theorem gaps1846 : gapCheck KT84.Tab86.r1846.val [1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 85, 4, 86, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 86, 3, 85, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1846 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1846.val :=
  fringe gaps1846 (all_nil)
theorem gaps1847 : gapCheck KT84.Tab86.r1847.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 85, 15, 86, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 85, 32, 86, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 15, 32, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [18, 47]=true := by decide +kernel
theorem edge1847_18_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1847.val 18) false false :=
  edge (sites:=[⟨173,28,171,20,KT84.Top87.e116387⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116387 KT84.Top87.top14) rfl) (all_nil))
theorem edge1847_18_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1847.val 18) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1847_18_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1847.val 18) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1847_18_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1847.val 18) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1847_47_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1847.val 47) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1847_47_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1847.val 47) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1847_47_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1847.val 47) true false :=
  edge (sites:=[⟨171,142,173,49,KT84.Top87.e116388⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116388 KT84.Top87.top14) rfl) (all_nil))
theorem edge1847_47_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1847.val 47) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1847 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1847.val :=
  fringe gaps1847 (all_cons (each77 edge1847_18_00 edge1847_18_01 edge1847_18_10 edge1847_18_11) (all_cons (each77 edge1847_47_00 edge1847_47_01 edge1847_47_10 edge1847_47_11) (all_nil)))
theorem gaps1848 : gapCheck KT84.Tab86.r1848.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 85, 15, 86, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 86, 42, 85, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 42, 15, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1848 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1848.val :=
  fringe gaps1848 (all_nil)
theorem gaps1849 : gapCheck KT84.Tab86.r1849.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 85, 15, 86, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 86, 42, 85, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 42, 15, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1849 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1849.val :=
  fringe gaps1849 (all_nil)
theorem gaps1850 : gapCheck KT84.Tab86.r1850.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 85, 16, 86, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 33, 16, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 86, 33, 85, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1850 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1850.val :=
  fringe gaps1850 (all_nil)
theorem gaps1851 : gapCheck KT84.Tab86.r1851.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 85, 16, 86, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 33, 16, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 86, 33, 85, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1851 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1851.val :=
  fringe gaps1851 (all_nil)
theorem gaps1852 : gapCheck KT84.Tab86.r1852.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 85, 16, 86, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 16, 32, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 86, 32, 85, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [16, 84]=true := by decide +kernel
theorem edge1852_16_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1852.val 16) false false :=
  edge (sites:=[⟨173,67,171,18,KT84.Top87.e116393⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116393 KT84.Top87.top14) rfl) (all_nil))
theorem edge1852_16_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1852.val 16) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1852_16_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1852.val 16) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1852_16_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1852.val 16) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1852_84_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1852.val 84) false false :=
  edge (sites:=[⟨173,103,171,86,KT84.Top87.e116394⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116394 KT84.Top87.top14) rfl) (all_nil))
theorem edge1852_84_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1852.val 84) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1852_84_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1852.val 84) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1852_84_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1852.val 84) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1852 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1852.val :=
  fringe gaps1852 (all_cons (each77 edge1852_16_00 edge1852_16_01 edge1852_16_10 edge1852_16_11) (all_cons (each77 edge1852_84_00 edge1852_84_01 edge1852_84_10 edge1852_84_11) (all_nil)))
theorem gaps1853 : gapCheck KT84.Tab86.r1853.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 85, 17, 86, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 17, 26, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 86, 26, 85, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1853 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1853.val :=
  fringe gaps1853 (all_nil)
theorem gaps1854 : gapCheck KT84.Tab86.r1854.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 85, 17, 86, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 17, 26, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 86, 26, 85, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1854 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1854.val :=
  fringe gaps1854 (all_nil)
theorem gaps1855 : gapCheck KT84.Tab86.r1855.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 85, 17, 86, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 27, 17, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 86, 27, 85, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1855 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1855.val :=
  fringe gaps1855 (all_nil)
theorem gaps1856 : gapCheck KT84.Tab86.r1856.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 85, 18, 86, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 38, 18, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 86, 38, 85, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1856 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1856.val :=
  fringe gaps1856 (all_nil)
theorem gaps1857 : gapCheck KT84.Tab86.r1857.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 85, 18, 86, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 38, 18, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 86, 38, 85, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1857 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1857.val :=
  fringe gaps1857 (all_nil)
theorem gaps1858 : gapCheck KT84.Tab86.r1858.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 85, 18, 86, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 18, 37, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 86, 37, 85, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [21, 79]=true := by decide +kernel
theorem edge1858_21_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1858.val 21) false false :=
  edge (sites:=[⟨173,57,171,23,KT84.Top87.e116400⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116400 KT84.Top87.top14) rfl) (all_nil))
theorem edge1858_21_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1858.val 21) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1858_21_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1858.val 21) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1858_21_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1858.val 21) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1858_79_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1858.val 79) false false :=
  edge (sites:=[⟨173,113,171,81,KT84.Top87.e116401⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116401 KT84.Top87.top14) rfl) (all_nil))
theorem edge1858_79_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1858.val 79) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1858_79_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1858.val 79) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1858_79_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1858.val 79) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1858 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1858.val :=
  fringe gaps1858 (all_cons (each77 edge1858_21_00 edge1858_21_01 edge1858_21_10 edge1858_21_11) (all_cons (each77 edge1858_79_00 edge1858_79_01 edge1858_79_10 edge1858_79_11) (all_nil)))
#print axioms fringe1829
#print axioms fringe1830
#print axioms fringe1831
#print axioms fringe1832
#print axioms fringe1833
#print axioms fringe1834
#print axioms fringe1835
#print axioms fringe1836
#print axioms fringe1837
#print axioms fringe1838
#print axioms fringe1839
#print axioms fringe1840
#print axioms fringe1841
#print axioms fringe1842
#print axioms fringe1843
#print axioms fringe1844
#print axioms fringe1845
#print axioms fringe1846
#print axioms fringe1847
#print axioms fringe1848
#print axioms fringe1849
#print axioms fringe1850
#print axioms fringe1851
#print axioms fringe1852
#print axioms fringe1853
#print axioms fringe1854
#print axioms fringe1855
#print axioms fringe1856
#print axioms fringe1857
#print axioms fringe1858
end KT84.Edge87
