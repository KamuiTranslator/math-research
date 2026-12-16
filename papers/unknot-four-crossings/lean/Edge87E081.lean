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

/- Moves next to a curl on 27 core rows. -/
theorem each81 {P : Bool → Bool → Prop} (a : P false false) (b : P false true) (c : P true false) (d : P true true) :
    ∀ s h, P s h := by
  intro s h
  cases s <;> cases h <;> assumption
theorem gaps116364 : gapCheck KT84.Tab86.r116364.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 85, 10, 11, 86, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 11, 28, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 36, 10, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 86, 28, 36, 85, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [9, 13, 63, 67]=true := by decide +kernel
theorem edge116364_9_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 9) false false :=
  edge (sites:=[⟨173,57,171,11,KT84.Top87.e116514⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116514 KT84.Top87.top15) rfl) (all_nil))
theorem edge116364_9_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 9) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_9_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 9) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_9_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 9) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_13_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 13) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_13_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 13) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_13_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 13) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_13_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 13) true true :=
  edge (sites:=[⟨171,173,49,15,KT84.Top87.e116515⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116515 KT84.Top87.top15) rfl) (all_nil))
theorem edge116364_63_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 63) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_63_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 63) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_63_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 63) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_63_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 63) true true :=
  edge (sites:=[⟨171,173,121,65,KT84.Top87.e116516⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116516 KT84.Top87.top16) rfl) (all_nil))
theorem edge116364_67_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 67) false false :=
  edge (sites:=[⟨173,113,171,69,KT84.Top87.e116517⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116517 KT84.Top87.top16) rfl) (all_nil))
theorem edge116364_67_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 67) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_67_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 67) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116364_67_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116364.val 67) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116364 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116364.val :=
  fringe gaps116364 (all_cons (each81 edge116364_9_00 edge116364_9_01 edge116364_9_10 edge116364_9_11) (all_cons (each81 edge116364_13_00 edge116364_13_01 edge116364_13_10 edge116364_13_11) (all_cons (each81 edge116364_63_00 edge116364_63_01 edge116364_63_10 edge116364_63_11) (all_cons (each81 edge116364_67_00 edge116364_67_01 edge116364_67_10 edge116364_67_11) (all_nil)))))
theorem gaps116367 : gapCheck KT84.Tab86.r116367.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 85, 10, 11, 86, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 29, 11, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 10, 35, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 86, 29, 35, 85, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116367 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116367.val :=
  fringe gaps116367 (all_nil)
theorem gaps116368 : gapCheck KT84.Tab86.r116368.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 85, 10, 11, 86, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 29, 11, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 10, 35, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 86, 29, 35, 85, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116368 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116368.val :=
  fringe gaps116368 (all_nil)
theorem gaps116371 : gapCheck KT84.Tab86.r116371.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 85, 11, 12, 86, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 29, 11, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 12, 40, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 86, 40, 29, 85, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116371 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116371.val :=
  fringe gaps116371 (all_nil)
theorem gaps116372 : gapCheck KT84.Tab86.r116372.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 85, 11, 12, 86, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 29, 11, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 12, 40, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 86, 40, 29, 85, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116372 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116372.val :=
  fringe gaps116372 (all_nil)
theorem gaps116373 : gapCheck KT84.Tab86.r116373.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 85, 12, 13, 86, 14, 4, 15, 16, 17, 18, 19, 8, 20, 13, 21, 22, 23, 2, 24, 25, 26, 17, 27, 6, 86, 21, 28, 85, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 28, 12, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [11, 39]=true := by decide +kernel
theorem edge116373_11_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116373.val 11) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116373_11_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116373.val 11) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116373_11_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116373.val 11) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116373_11_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116373.val 11) true true :=
  edge (sites:=[⟨171,173,27,13,KT84.Top87.e116522⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116522 KT84.Top87.top16) rfl) (all_nil))
theorem edge116373_39_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116373.val 39) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116373_39_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116373.val 39) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116373_39_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116373.val 39) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116373_39_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116373.val 39) true true :=
  edge (sites:=[⟨171,173,143,41,KT84.Top87.e116523⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116523 KT84.Top87.top16) rfl) (all_nil))
theorem fringe116373 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116373.val :=
  fringe gaps116373 (all_cons (each81 edge116373_11_00 edge116373_11_01 edge116373_11_10 edge116373_11_11) (all_cons (each81 edge116373_39_00 edge116373_39_01 edge116373_39_10 edge116373_39_11) (all_nil)))
theorem gaps116376 : gapCheck KT84.Tab86.r116376.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 85, 12, 13, 86, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 22, 13, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 12, 40, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 86, 22, 40, 85, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116376 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116376.val :=
  fringe gaps116376 (all_nil)
theorem gaps116377 : gapCheck KT84.Tab86.r116377.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 85, 12, 13, 86, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 22, 13, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 12, 40, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 86, 22, 40, 85, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116377 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116377.val :=
  fringe gaps116377 (all_nil)
theorem gaps116378 : gapCheck KT84.Tab86.r116378.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 85, 13, 14, 86, 4, 15, 16, 17, 18, 19, 8, 20, 21, 22, 13, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 14, 31, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 86, 31, 22, 85, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116378 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116378.val :=
  fringe gaps116378 (all_nil)
theorem gaps116379 : gapCheck KT84.Tab86.r116379.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 85, 13, 14, 86, 4, 15, 16, 17, 18, 19, 8, 20, 21, 22, 13, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 14, 31, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 86, 31, 22, 85, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116379 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116379.val :=
  fringe gaps116379 (all_nil)
theorem gaps116380 : gapCheck KT84.Tab86.r116380.val [1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 85, 14, 4, 86, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 14, 31, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 86, 3, 31, 85, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116380 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116380.val :=
  fringe gaps116380 (all_nil)
theorem gaps116381 : gapCheck KT84.Tab86.r116381.val [1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 85, 14, 4, 86, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 14, 31, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 86, 3, 31, 85, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116381 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116381.val :=
  fringe gaps116381 (all_nil)
theorem gaps116382 : gapCheck KT84.Tab86.r116382.val [1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 85, 4, 15, 86, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 85, 5, 32, 86, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 15, 32, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [14, 18, 43, 47]=true := by decide +kernel
theorem edge116382_14_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 14) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_14_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 14) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_14_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 14) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_14_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 14) true true :=
  edge (sites:=[⟨171,173,28,16,KT84.Top87.e116530⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116530 KT84.Top87.top16) rfl) (all_nil))
theorem edge116382_18_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 18) false false :=
  edge (sites:=[⟨173,28,171,20,KT84.Top87.e116531⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116531 KT84.Top87.top16) rfl) (all_nil))
theorem edge116382_18_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 18) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_18_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 18) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_18_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 18) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_43_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 43) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_43_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 43) false true :=
  edge (sites:=[⟨173,171,142,45,KT84.Top87.e116532⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116532 KT84.Top87.top16) rfl) (all_nil))
theorem edge116382_43_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 43) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_43_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 43) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_47_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 47) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_47_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 47) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116382_47_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 47) true false :=
  edge (sites:=[⟨171,142,173,49,KT84.Top87.e116533⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116533 KT84.Top87.top16) rfl) (all_nil))
theorem edge116382_47_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116382.val 47) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116382 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116382.val :=
  fringe gaps116382 (all_cons (each81 edge116382_14_00 edge116382_14_01 edge116382_14_10 edge116382_14_11) (all_cons (each81 edge116382_18_00 edge116382_18_01 edge116382_18_10 edge116382_18_11) (all_cons (each81 edge116382_43_00 edge116382_43_01 edge116382_43_10 edge116382_43_11) (all_cons (each81 edge116382_47_00 edge116382_47_01 edge116382_47_10 edge116382_47_11) (all_nil)))))
theorem gaps116385 : gapCheck KT84.Tab86.r116385.val [1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 85, 4, 15, 86, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 86, 42, 3, 85, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 42, 15, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116385 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116385.val :=
  fringe gaps116385 (all_nil)
theorem gaps116386 : gapCheck KT84.Tab86.r116386.val [1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 85, 4, 15, 86, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 86, 42, 3, 85, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 42, 15, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116386 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116386.val :=
  fringe gaps116386 (all_nil)
theorem gaps116389 : gapCheck KT84.Tab86.r116389.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 85, 15, 16, 86, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 33, 16, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 86, 33, 42, 85, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 42, 15, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116389 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116389.val :=
  fringe gaps116389 (all_nil)
theorem gaps116390 : gapCheck KT84.Tab86.r116390.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 85, 15, 16, 86, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 33, 16, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 86, 33, 42, 85, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 42, 15, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116390 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116390.val :=
  fringe gaps116390 (all_nil)
theorem gaps116391 : gapCheck KT84.Tab86.r116391.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 85, 16, 17, 86, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 17, 26, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 33, 16, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 86, 26, 33, 85, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116391 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116391.val :=
  fringe gaps116391 (all_nil)
theorem gaps116392 : gapCheck KT84.Tab86.r116392.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 85, 16, 17, 86, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 17, 26, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 33, 16, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 86, 26, 33, 85, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116392 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116392.val :=
  fringe gaps116392 (all_nil)
theorem gaps116395 : gapCheck KT84.Tab86.r116395.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 85, 17, 18, 86, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 17, 26, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 38, 18, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 86, 38, 26, 85, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116395 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116395.val :=
  fringe gaps116395 (all_nil)
theorem gaps116396 : gapCheck KT84.Tab86.r116396.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 85, 17, 18, 86, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 17, 26, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 38, 18, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 86, 38, 26, 85, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116396 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116396.val :=
  fringe gaps116396 (all_nil)
theorem gaps116397 : gapCheck KT84.Tab86.r116397.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 85, 17, 18, 86, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 27, 17, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 18, 37, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 86, 37, 27, 85, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [21, 79]=true := by decide +kernel
theorem edge116397_21_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116397.val 21) false false :=
  edge (sites:=[⟨173,57,171,23,KT84.Top87.e116542⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116542 KT84.Top87.top16) rfl) (all_nil))
theorem edge116397_21_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116397.val 21) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116397_21_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116397.val 21) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116397_21_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116397.val 21) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116397_79_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116397.val 79) false false :=
  edge (sites:=[⟨173,113,171,81,KT84.Top87.e116543⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116543 KT84.Top87.top16) rfl) (all_nil))
theorem edge116397_79_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116397.val 79) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116397_79_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116397.val 79) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116397_79_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116397.val 79) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116397 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116397.val :=
  fringe gaps116397 (all_cons (each81 edge116397_21_00 edge116397_21_01 edge116397_21_10 edge116397_21_11) (all_cons (each81 edge116397_79_00 edge116397_79_01 edge116397_79_10 edge116397_79_11) (all_nil)))
theorem gaps116398 : gapCheck KT84.Tab86.r116398.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 85, 18, 19, 86, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 38, 18, 34, 39, 1, 30, 40, 12, 28, 36, 9, 86, 41, 38, 85, 26, 33, 42, 3, 31, 22, 40, 29, 35, 19, 41, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116398 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116398.val :=
  fringe gaps116398 (all_nil)
theorem gaps116399 : gapCheck KT84.Tab86.r116399.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 85, 18, 19, 86, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 38, 18, 34, 39, 1, 30, 40, 12, 28, 36, 9, 86, 41, 38, 85, 26, 33, 42, 3, 31, 22, 40, 29, 35, 19, 41, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116399 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116399.val :=
  fringe gaps116399 (all_nil)
theorem gaps116402 : gapCheck KT84.Tab86.r116402.val [1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 85, 19, 8, 86, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 86, 7, 37, 85, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 37, 19, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [19, 23, 53, 57]=true := by decide +kernel
theorem edge116402_19_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 19) false false :=
  edge (sites:=[⟨173,37,171,21,KT84.Top87.e116546⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116546 KT84.Top87.top16) rfl) (all_nil))
theorem edge116402_19_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 19) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_19_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 19) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_19_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 19) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_23_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 23) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_23_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 23) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_23_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 23) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_23_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 23) true true :=
  edge (sites:=[⟨171,173,29,25,KT84.Top87.e116547⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116547 KT84.Top87.top16) rfl) (all_nil))
theorem edge116402_53_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 53) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_53_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 53) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_53_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 53) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_53_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 53) true true :=
  edge (sites:=[⟨171,173,141,55,KT84.Top87.e116548⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116548 KT84.Top87.top16) rfl) (all_nil))
theorem edge116402_57_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 57) false false :=
  edge (sites:=[⟨173,133,171,59,KT84.Top87.e116549⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116549 KT84.Top87.top16) rfl) (all_nil))
theorem edge116402_57_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 57) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_57_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 57) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge116402_57_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r116402.val 57) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe116402 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116402.val :=
  fringe gaps116402 (all_cons (each81 edge116402_19_00 edge116402_19_01 edge116402_19_10 edge116402_19_11) (all_cons (each81 edge116402_23_00 edge116402_23_01 edge116402_23_10 edge116402_23_11) (all_cons (each81 edge116402_53_00 edge116402_53_01 edge116402_53_10 edge116402_53_11) (all_cons (each81 edge116402_57_00 edge116402_57_01 edge116402_57_10 edge116402_57_11) (all_nil)))))
theorem gaps116405 : gapCheck KT84.Tab86.r116405.val [1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 85, 19, 8, 86, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 86, 9, 41, 85, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 19, 41, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116405 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116405.val :=
  fringe gaps116405 (all_nil)
theorem gaps116406 : gapCheck KT84.Tab86.r116406.val [1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 85, 19, 8, 86, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 86, 9, 41, 85, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 19, 41, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe116406 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r116406.val :=
  fringe gaps116406 (all_nil)
#print axioms fringe116364
#print axioms fringe116367
#print axioms fringe116368
#print axioms fringe116371
#print axioms fringe116372
#print axioms fringe116373
#print axioms fringe116376
#print axioms fringe116377
#print axioms fringe116378
#print axioms fringe116379
#print axioms fringe116380
#print axioms fringe116381
#print axioms fringe116382
#print axioms fringe116385
#print axioms fringe116386
#print axioms fringe116389
#print axioms fringe116390
#print axioms fringe116391
#print axioms fringe116392
#print axioms fringe116395
#print axioms fringe116396
#print axioms fringe116397
#print axioms fringe116398
#print axioms fringe116399
#print axioms fringe116402
#print axioms fringe116405
#print axioms fringe116406
end KT84.Edge87
