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

/- Moves next to a curl on 29 core rows. -/
theorem each79 {P : Bool → Bool → Prop} (a : P false false) (b : P false true) (c : P true false) (d : P true true) :
    ∀ s h, P s h := by
  intro s h
  cases s <;> cases h <;> assumption
theorem gaps1892 : gapCheck KT84.Tab86.r1892.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 17, 16, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 85, 17, 86, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 86, 16, 85, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1892 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1892.val :=
  fringe gaps1892 (all_nil)
theorem gaps1893 : gapCheck KT84.Tab86.r1893.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 18, 17, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 85, 17, 86, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 86, 18, 85, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1893 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1893.val :=
  fringe gaps1893 (all_nil)
theorem gaps1894 : gapCheck KT84.Tab86.r1894.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 18, 17, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 85, 17, 86, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 86, 18, 85, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1894 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1894.val :=
  fringe gaps1894 (all_nil)
theorem gaps1895 : gapCheck KT84.Tab86.r1895.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 85, 27, 86, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 86, 32, 85, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 32, 27, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1895 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1895.val :=
  fringe gaps1895 (all_nil)
theorem gaps1896 : gapCheck KT84.Tab86.r1896.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 85, 27, 86, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 86, 37, 85, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 27, 37, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1896 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1896.val :=
  fringe gaps1896 (all_nil)
theorem gaps1897 : gapCheck KT84.Tab86.r1897.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 85, 27, 86, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 86, 37, 85, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 27, 37, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1897 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1897.val :=
  fringe gaps1897 (all_nil)
theorem gaps1898 : gapCheck KT84.Tab86.r1898.val [1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 85, 6, 86, 21, 28, 11, 29, 30, 23, 31, 14, 86, 5, 85, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1898 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1898.val :=
  fringe gaps1898 (all_nil)
theorem gaps1899 : gapCheck KT84.Tab86.r1899.val [1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 85, 6, 86, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 86, 7, 85, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1899 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1899.val :=
  fringe gaps1899 (all_nil)
theorem gaps1900 : gapCheck KT84.Tab86.r1900.val [1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 85, 6, 86, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 86, 7, 85, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1900 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1900.val :=
  fringe gaps1900 (all_nil)
theorem gaps1901 : gapCheck KT84.Tab86.r1901.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 21, 20, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 85, 21, 86, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 86, 20, 85, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1901 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1901.val :=
  fringe gaps1901 (all_nil)
theorem gaps1902 : gapCheck KT84.Tab86.r1902.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 21, 20, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 85, 21, 86, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 86, 20, 85, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1902 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1902.val :=
  fringe gaps1902 (all_nil)
theorem gaps1903 : gapCheck KT84.Tab86.r1903.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 85, 28, 86, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 86, 36, 85, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 36, 28, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1903 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1903.val :=
  fringe gaps1903 (all_nil)
theorem gaps1904 : gapCheck KT84.Tab86.r1904.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 85, 28, 86, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 86, 36, 85, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 36, 28, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1904 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1904.val :=
  fringe gaps1904 (all_nil)
theorem gaps1905 : gapCheck KT84.Tab86.r1905.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 85, 11, 86, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 86, 10, 85, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1905 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1905.val :=
  fringe gaps1905 (all_nil)
theorem gaps1906 : gapCheck KT84.Tab86.r1906.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 85, 11, 86, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 86, 10, 85, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1906 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1906.val :=
  fringe gaps1906 (all_nil)
theorem gaps1907 : gapCheck KT84.Tab86.r1907.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 85, 11, 86, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 86, 12, 85, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [35, 65]=true := by decide +kernel
theorem edge1907_35_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1907.val 35) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1907_35_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1907.val 35) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1907_35_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1907.val 35) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1907_35_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1907.val 35) true true :=
  edge (sites:=[⟨171,173,29,37,KT84.Top87.e116457⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116457 KT84.Top87.top14) rfl) (all_nil))
theorem edge1907_65_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1907.val 65) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1907_65_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1907.val 65) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1907_65_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1907.val 65) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1907_65_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1907.val 65) true true :=
  edge (sites:=[⟨171,173,141,67,KT84.Top87.e116458⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116458 KT84.Top87.top14) rfl) (all_nil))
theorem fringe1907 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1907.val :=
  fringe gaps1907 (all_cons (each79 edge1907_35_00 edge1907_35_01 edge1907_35_10 edge1907_35_11) (all_cons (each79 edge1907_65_00 edge1907_65_01 edge1907_65_10 edge1907_65_11) (all_nil)))
theorem gaps1908 : gapCheck KT84.Tab86.r1908.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 85, 29, 86, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 86, 35, 85, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 35, 29, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1908 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1908.val :=
  fringe gaps1908 (all_nil)
theorem gaps1909 : gapCheck KT84.Tab86.r1909.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 85, 29, 86, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 86, 35, 85, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 35, 29, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1909 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1909.val :=
  fringe gaps1909 (all_nil)
theorem gaps1910 : gapCheck KT84.Tab86.r1910.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 85, 29, 86, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 86, 40, 85, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 29, 40, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [39, 61]=true := by decide +kernel
theorem edge1910_39_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1910.val 39) false false :=
  edge (sites:=[⟨173,21,171,41,KT84.Top87.e116459⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116459 KT84.Top87.top14) rfl) (all_nil))
theorem edge1910_39_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1910.val 39) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1910_39_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1910.val 39) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1910_39_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1910.val 39) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1910_61_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1910.val 61) false false :=
  edge (sites:=[⟨173,149,171,63,KT84.Top87.e116460⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116460 KT84.Top87.top15) rfl) (all_nil))
theorem edge1910_61_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1910.val 61) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1910_61_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1910.val 61) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1910_61_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1910.val 61) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1910 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1910.val :=
  fringe gaps1910 (all_cons (each79 edge1910_39_00 edge1910_39_01 edge1910_39_10 edge1910_39_11) (all_cons (each79 edge1910_61_00 edge1910_61_01 edge1910_61_10 edge1910_61_11) (all_nil)))
theorem gaps1911 : gapCheck KT84.Tab86.r1911.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 85, 30, 86, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 40, 30, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 86, 40, 85, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [37, 77]=true := by decide +kernel
theorem edge1911_37_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1911.val 37) false false :=
  edge (sites:=[⟨173,39,171,39,KT84.Top87.e116462⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116462 KT84.Top87.top15) rfl) (all_nil))
theorem edge1911_37_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1911.val 37) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1911_37_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1911.val 37) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1911_37_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1911.val 37) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1911_77_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1911.val 77) false false :=
  edge (sites:=[⟨173,131,171,79,KT84.Top87.e116463⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116463 KT84.Top87.top15) rfl) (all_nil))
theorem edge1911_77_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1911.val 77) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1911_77_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1911.val 77) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1911_77_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1911.val 77) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1911 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1911.val :=
  fringe gaps1911 (all_cons (each79 edge1911_37_00 edge1911_37_01 edge1911_37_10 edge1911_37_11) (all_cons (each79 edge1911_77_00 edge1911_77_01 edge1911_77_10 edge1911_77_11) (all_nil)))
theorem gaps1912 : gapCheck KT84.Tab86.r1912.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 23, 22, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 85, 23, 86, 31, 14, 5, 32, 16, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 86, 22, 85, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [41, 73]=true := by decide +kernel
theorem edge1912_41_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1912.val 41) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1912_41_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1912.val 41) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1912_41_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1912.val 41) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1912_41_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1912.val 41) true true :=
  edge (sites:=[⟨171,173,31,43,KT84.Top87.e116464⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116464 KT84.Top87.top15) rfl) (all_nil))
theorem edge1912_73_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1912.val 73) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1912_73_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1912.val 73) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1912_73_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1912.val 73) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1912_73_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1912.val 73) true true :=
  edge (sites:=[⟨171,173,139,75,KT84.Top87.e116465⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116465 KT84.Top87.top15) rfl) (all_nil))
theorem fringe1912 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1912.val :=
  fringe gaps1912 (all_cons (each79 edge1912_41_00 edge1912_41_01 edge1912_41_10 edge1912_41_11) (all_cons (each79 edge1912_73_00 edge1912_73_01 edge1912_73_10 edge1912_73_11) (all_nil)))
theorem gaps1913 : gapCheck KT84.Tab86.r1913.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 16, 15, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 85, 16, 86, 33, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 85, 15, 86, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [43, 82]=true := by decide +kernel
theorem edge1913_43_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1913.val 43) false false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1913_43_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1913.val 43) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1913_43_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1913.val 43) true false :=
  edge (sites:=[⟨171,38,173,45,KT84.Top87.e116467⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116467 KT84.Top87.top15) rfl) (all_nil))
theorem edge1913_43_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1913.val 43) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1913_82_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1913.val 82) false false :=
  edge (sites:=[⟨173,132,171,84,KT84.Top87.e116468⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116468 KT84.Top87.top15) rfl) (all_nil))
theorem edge1913_82_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1913.val 82) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1913_82_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1913.val 82) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1913_82_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1913.val 82) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1913 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1913.val :=
  fringe gaps1913 (all_cons (each79 edge1913_43_00 edge1913_43_01 edge1913_43_10 edge1913_43_11) (all_cons (each79 edge1913_82_00 edge1913_82_01 edge1913_82_10 edge1913_82_11) (all_nil)))
theorem gaps1914 : gapCheck KT84.Tab86.r1914.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 85, 33, 86, 25, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 42, 33, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 85, 42, 86, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1914 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1914.val :=
  fringe gaps1914 (all_nil)
theorem gaps1915 : gapCheck KT84.Tab86.r1915.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 26, 25, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 85, 25, 86, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 86, 26, 85, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [45, 71]=true := by decide +kernel
theorem edge1915_45_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1915.val 45) false false :=
  edge (sites:=[⟨173,25,171,47,KT84.Top87.e116471⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116471 KT84.Top87.top15) rfl) (all_nil))
theorem edge1915_45_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1915.val 45) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1915_45_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1915.val 45) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1915_45_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1915.val 45) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1915_71_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1915.val 71) false false :=
  edge (sites:=[⟨173,145,171,73,KT84.Top87.e116472⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116472 KT84.Top87.top15) rfl) (all_nil))
theorem edge1915_71_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1915.val 71) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1915_71_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1915.val 71) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1915_71_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1915.val 71) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1915 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1915.val :=
  fringe gaps1915 (all_cons (each79 edge1915_45_00 edge1915_45_01 edge1915_45_10 edge1915_45_11) (all_cons (each79 edge1915_71_00 edge1915_71_01 edge1915_71_10 edge1915_71_11) (all_nil)))
theorem gaps1916 : gapCheck KT84.Tab86.r1916.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 25, 24, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 85, 25, 86, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 85, 24, 86, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1916 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1916.val :=
  fringe gaps1916 (all_nil)
theorem gaps1917 : gapCheck KT84.Tab86.r1917.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 25, 24, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 85, 25, 86, 34, 35, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 85, 24, 86, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1917 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1917.val :=
  fringe gaps1917 (all_nil)
theorem gaps1918 : gapCheck KT84.Tab86.r1918.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 85, 34, 86, 35, 10, 36, 20, 7, 37, 18, 34, 38, 39, 1, 30, 40, 12, 28, 36, 9, 41, 86, 38, 85, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1918 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1918.val :=
  fringe gaps1918 (all_nil)
theorem gaps1919 : gapCheck KT84.Tab86.r1919.val [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 85, 35, 86, 10, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 9, 86, 41, 85, 38, 26, 33, 42, 3, 31, 22, 40, 29, 41, 35, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] []=true := by decide +kernel
theorem fringe1919 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1919.val :=
  fringe gaps1919 (all_nil)
theorem gaps1920 : gapCheck KT84.Tab86.r1920.val [1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12, 13, 14, 4, 15, 16, 17, 18, 19, 8, 20, 21, 13, 22, 23, 2, 24, 25, 26, 17, 27, 6, 21, 28, 11, 29, 30, 23, 31, 14, 5, 32, 16, 33, 25, 34, 35, 85, 10, 86, 36, 20, 7, 37, 18, 38, 34, 39, 1, 30, 40, 12, 28, 36, 86, 9, 85, 41, 38, 26, 33, 42, 3, 31, 22, 40, 29, 35, 41, 19, 37, 27, 32, 15, 42, 24, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 46, 57, 58, 59, 60, 61, 50, 62, 63, 55, 64, 65, 44, 66, 67, 68, 59, 69, 48, 63, 70, 53, 71, 72, 65, 73, 56, 47, 74, 58, 75, 67, 76, 77, 52, 78, 62, 49, 79, 60, 80, 76, 81, 43, 72, 82, 54, 70, 78, 51, 83, 80, 68, 75, 84, 45, 73, 64, 82, 71, 77, 83, 61, 79, 69, 74, 57, 84, 66, 81] [51, 65]=true := by decide +kernel
theorem edge1920_51_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1920.val 51) false false :=
  edge (sites:=[⟨173,13,171,53,KT84.Top87.e116474⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116474 KT84.Top87.top15) rfl) (all_nil))
theorem edge1920_51_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1920.val 51) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1920_51_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1920.val 51) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1920_51_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1920.val 51) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1920_65_00 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1920.val 65) false false :=
  edge (sites:=[⟨173,157,171,67,KT84.Top87.e116475⟩]) (by decide +kernel) (all_cons (Reach.top (KT84.Top87.m116475 KT84.Top87.top15) rfl) (all_nil))
theorem edge1920_65_01 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1920.val 65) false true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1920_65_10 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1920.val 65) true false :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem edge1920_65_11 : Edge KT84.Tab86.table KT84.Top87.peaks (cut KT84.Tab86.r1920.val 65) true true :=
  edge (sites:=[]) (by decide +kernel) (all_nil)
theorem fringe1920 : Fringe KT84.Tab86.table KT84.Top87.peaks KT84.Tab86.r1920.val :=
  fringe gaps1920 (all_cons (each79 edge1920_51_00 edge1920_51_01 edge1920_51_10 edge1920_51_11) (all_cons (each79 edge1920_65_00 edge1920_65_01 edge1920_65_10 edge1920_65_11) (all_nil)))
#print axioms fringe1892
#print axioms fringe1893
#print axioms fringe1894
#print axioms fringe1895
#print axioms fringe1896
#print axioms fringe1897
#print axioms fringe1898
#print axioms fringe1899
#print axioms fringe1900
#print axioms fringe1901
#print axioms fringe1902
#print axioms fringe1903
#print axioms fringe1904
#print axioms fringe1905
#print axioms fringe1906
#print axioms fringe1907
#print axioms fringe1908
#print axioms fringe1909
#print axioms fringe1910
#print axioms fringe1911
#print axioms fringe1912
#print axioms fringe1913
#print axioms fringe1914
#print axioms fringe1915
#print axioms fringe1916
#print axioms fringe1917
#print axioms fringe1918
#print axioms fringe1919
#print axioms fringe1920
end KT84.Edge87
