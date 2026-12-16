import Reject16
namespace KT84.Bad17
open KT84.Surface H7.Raw
open KamuiKnot.Sphere (FaceTable faceNext checkFaces)
set_option maxRecDepth 50000
set_option maxHeartbeats 24000000

def bad : H7.Raw.Diagram :=
  ⟨[85,86,-85,-86] ++ d84.visits,d84.hands ++ [1,-1]⟩
def small : FaceTable := [[0, 289, 176, 121, 8, 2, 4, 7, 123, 82, 155, 102, 119, 175, 291, 250, 323, 270, 287, 343, 5, 3], [1, 6], [9, 60, 84, 124], [10, 122, 174, 62], [11, 147, 86, 59], [12, 61, 172, 145], [13, 36, 88, 148], [14, 146, 170, 38], [15, 90, 35], [16, 37, 168, 92], [17, 73, 53, 33, 89], [18, 91, 166, 71], [19, 110, 51, 74], [20, 72, 164, 112], [21, 49, 109], [22, 111, 162, 47], [23, 134, 107, 50], [24, 48, 160, 136], [25, 105, 133], [26, 135, 158, 103], [27, 78, 131, 106], [28, 104, 156, 80], [29, 129, 77], [30, 79, 154, 127], [31, 54, 75, 130], [32, 128, 152, 56], [34, 55, 150, 87], [39, 94, 167], [40, 169, 144, 96], [41, 69, 165, 93], [42, 95, 142, 67], [43, 114, 163, 70], [44, 68, 140, 116], [45, 161, 113], [46, 115, 138, 159], [52, 108, 132, 76], [57, 85, 149], [58, 151, 126, 83], [63, 98, 143, 171], [64, 173, 120, 100], [65, 141, 97], [66, 99, 118, 139], [81, 125, 153], [101, 157, 137, 117], [177, 228, 252, 292], [178, 290, 342, 230], [179, 315, 254, 227], [180, 229, 340, 313], [181, 204, 256, 316], [182, 314, 338, 206], [183, 258, 203], [184, 205, 336, 260], [185, 241, 221, 201, 257], [186, 259, 334, 239], [187, 278, 219, 242], [188, 240, 332, 280], [189, 217, 277], [190, 279, 330, 215], [191, 302, 275, 218], [192, 216, 328, 304], [193, 273, 301], [194, 303, 326, 271], [195, 246, 299, 274], [196, 272, 324, 248], [197, 297, 245], [198, 247, 322, 295], [199, 222, 243, 298], [200, 296, 320, 224], [202, 223, 318, 255], [207, 262, 335], [208, 337, 312, 264], [209, 237, 333, 261], [210, 263, 310, 235], [211, 282, 331, 238], [212, 236, 308, 284], [213, 329, 281], [214, 283, 306, 327], [220, 276, 300, 244], [225, 253, 317], [226, 319, 294, 251], [231, 266, 311, 339], [232, 341, 288, 268], [233, 309, 265], [234, 267, 286, 307], [249, 293, 321], [269, 325, 305, 285]]

theorem negative : ¬ Valid bad := by
  intro h
  obtain ⟨_,t,pass⟩ := h
  have cycle : checkFaces (faceNext (diagram bad)) small = true := by decide +kernel
  have cover : (List.range (4*(diagram bad).cw.length)).all (fun p => small.flatten.contains p) = true :=
    by decide +kernel
  apply Reject16.few (g:=diagram bad) (s:=small) (by decide +kernel) cycle _ (by decide +kernel) pass
  intro p hp
  simpa using List.all_eq_true.mp cover p hp

def left (k : Nat) := 2*((k+167)%168)+1
def right (k : Nat) := 2*k
def splits (k : Nat) := faces84.all fun w => !(w.contains (left k) && w.contains (right k))

theorem distinct (k : Nat) (hk : k < 168) (f : List Nat) (m : f ∈ faces84) :
    left k ∈ f → right k ∉ f := by
  have test : (List.range 168).all splits = true := by decide +kernel
  have ok := List.all_eq_true.mp (List.all_eq_true.mp test k (List.mem_range.mpr hk)) f m
  intro h r
  simp [h,r] at ok

#print axioms negative
#print axioms distinct
end KT84.Bad17
