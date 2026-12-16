import Picture
import Knots84

/- The picture of knot00: regular, and it spells the diagram d84. -/
namespace KT84.Unknot84
open H7.Raw H7.Raw.Local KT84.Picture
open KT84.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def spots : List Spot := [
  ⟨0,115,1,true⟩,⟨0,49,2,true⟩,⟨0,142,3,true⟩,⟨0,22,4,true⟩,⟨1,81,5,false⟩,⟨2,64,6,true⟩,
  ⟨3,100,7,true⟩,⟨4,36,8,false⟩,⟨7,129,9,false⟩,⟨12,97,10,true⟩,⟨14,67,11,true⟩,⟨16,123,12,false⟩,
  ⟨19,41,13,false⟩,⟨20,79,14,true⟩,⟨22,0,4,false⟩,⟨25,164,15,false⟩,⟨27,82,16,true⟩,⟨28,60,17,false⟩,
  ⟨31,104,18,false⟩,⟨35,160,19,true⟩,⟨36,4,8,true⟩,⟨37,99,20,false⟩,⟨40,65,21,false⟩,⟨41,19,13,true⟩,
  ⟨42,145,22,true⟩,⟨46,75,23,false⟩,⟨49,0,2,false⟩,⟨52,164,24,false⟩,⟨58,86,25,false⟩,⟨59,136,26,true⟩,
  ⟨60,28,17,true⟩,⟨61,162,27,false⟩,⟨64,2,6,false⟩,⟨65,40,21,true⟩,⟨65,124,28,true⟩,⟨67,14,11,false⟩,
  ⟨70,149,29,false⟩,⟨74,121,30,true⟩,⟨75,46,23,true⟩,⟨76,143,31,false⟩,⟨79,20,14,false⟩,⟨81,1,5,true⟩,
  ⟨81,163,32,true⟩,⟨82,27,16,false⟩,⟨85,137,33,false⟩,⟨86,58,25,true⟩,⟨87,106,34,true⟩,⟨91,155,35,false⟩,
  ⟨97,12,10,false⟩,⟨99,127,36,true⟩,⟨99,37,20,true⟩,⟨100,3,7,false⟩,⟨103,161,37,false⟩,⟨104,31,18,true⟩,
  ⟨105,133,38,true⟩,⟨106,87,34,false⟩,⟨112,164,39,false⟩,⟨115,0,1,false⟩,⟨121,74,30,false⟩,⟨122,148,40,true⟩,
  ⟨123,16,12,true⟩,⟨124,65,28,false⟩,⟨127,99,36,false⟩,⟨129,7,9,true⟩,⟨129,157,41,true⟩,⟨133,105,38,false⟩,
  ⟨136,59,26,false⟩,⟨137,85,33,true⟩,⟨139,164,42,false⟩,⟨142,0,3,false⟩,⟨143,76,31,true⟩,⟨145,42,22,false⟩,
  ⟨148,122,40,false⟩,⟨149,70,29,true⟩,⟨155,91,35,true⟩,⟨157,129,41,false⟩,⟨160,35,19,false⟩,⟨161,103,37,true⟩,
  ⟨162,61,27,true⟩,⟨163,81,32,false⟩,⟨164,25,15,true⟩,⟨164,139,42,true⟩,⟨164,52,24,true⟩,⟨164,112,39,true⟩,
  ⟨165,280,43,true⟩,⟨165,214,44,true⟩,⟨165,307,45,true⟩,⟨165,187,46,true⟩,⟨166,246,47,false⟩,⟨167,229,48,true⟩,
  ⟨168,265,49,true⟩,⟨169,201,50,false⟩,⟨172,294,51,false⟩,⟨177,262,52,true⟩,⟨180,232,53,true⟩,⟨181,288,54,false⟩,
  ⟨184,206,55,false⟩,⟨185,244,56,true⟩,⟨187,165,46,false⟩,⟨190,329,57,false⟩,⟨192,247,58,true⟩,⟨193,225,59,false⟩,
  ⟨196,269,60,false⟩,⟨200,325,61,true⟩,⟨201,169,50,true⟩,⟨202,264,62,false⟩,⟨205,230,63,false⟩,⟨206,184,55,true⟩,
  ⟨207,310,64,true⟩,⟨211,240,65,false⟩,⟨214,165,44,false⟩,⟨217,329,66,false⟩,⟨223,251,67,false⟩,⟨224,301,68,true⟩,
  ⟨225,193,59,true⟩,⟨226,327,69,false⟩,⟨229,167,48,false⟩,⟨230,205,63,true⟩,⟨230,289,70,true⟩,⟨232,180,53,false⟩,
  ⟨235,314,71,false⟩,⟨239,286,72,true⟩,⟨240,211,65,true⟩,⟨241,308,73,false⟩,⟨244,185,56,false⟩,⟨246,166,47,true⟩,
  ⟨246,328,74,true⟩,⟨247,192,58,false⟩,⟨250,302,75,false⟩,⟨251,223,67,true⟩,⟨252,271,76,true⟩,⟨256,320,77,false⟩,
  ⟨262,177,52,false⟩,⟨264,292,78,true⟩,⟨264,202,62,true⟩,⟨265,168,49,false⟩,⟨268,326,79,false⟩,⟨269,196,60,true⟩,
  ⟨270,298,80,true⟩,⟨271,252,76,false⟩,⟨277,329,81,false⟩,⟨280,165,43,false⟩,⟨286,239,72,false⟩,⟨287,313,82,true⟩,
  ⟨288,181,54,true⟩,⟨289,230,70,false⟩,⟨292,264,78,false⟩,⟨294,172,51,true⟩,⟨294,322,83,true⟩,⟨298,270,80,false⟩,
  ⟨301,224,68,false⟩,⟨302,250,75,true⟩,⟨304,329,84,false⟩,⟨307,165,45,false⟩,⟨308,241,73,true⟩,⟨310,207,64,false⟩,
  ⟨313,287,82,false⟩,⟨314,235,71,true⟩,⟨320,256,77,true⟩,⟨322,294,83,false⟩,⟨325,200,61,false⟩,⟨326,268,79,true⟩,
  ⟨327,226,69,true⟩,⟨328,246,74,false⟩,⟨329,190,57,true⟩,⟨329,304,84,true⟩,⟨329,217,66,true⟩,⟨329,277,81,true⟩]

theorem rows000 : rows knot00 spots 0 33 = true := by decide +kernel
theorem rows033 : rows knot00 spots 33 33 = true := by decide +kernel
theorem rows066 : rows knot00 spots 66 33 = true := by decide +kernel
theorem rows099 : rows knot00 spots 99 33 = true := by decide +kernel
theorem rows132 : rows knot00 spots 132 33 = true := by decide +kernel
theorem rows165 : rows knot00 spots 165 33 = true := by decide +kernel
theorem rows198 : rows knot00 spots 198 33 = true := by decide +kernel
theorem rows231 : rows knot00 spots 231 33 = true := by decide +kernel
theorem rows264 : rows knot00 spots 264 33 = true := by decide +kernel
theorem rows297 : rows knot00 spots 297 33 = true := by decide +kernel

theorem rows_all : ∀ i, i < 330 → row knot00 spots i = true := by
  intro i hi
  by_cases h0 : i < 33
  · exact rows_get 33 0 rows000 i (by omega) (by omega)
  by_cases h33 : i < 66
  · exact rows_get 33 33 rows033 i (by omega) (by omega)
  by_cases h66 : i < 99
  · exact rows_get 33 66 rows066 i (by omega) (by omega)
  by_cases h99 : i < 132
  · exact rows_get 33 99 rows099 i (by omega) (by omega)
  by_cases h132 : i < 165
  · exact rows_get 33 132 rows132 i (by omega) (by omega)
  by_cases h165 : i < 198
  · exact rows_get 33 165 rows165 i (by omega) (by omega)
  by_cases h198 : i < 231
  · exact rows_get 33 198 rows198 i (by omega) (by omega)
  by_cases h231 : i < 264
  · exact rows_get 33 231 rows231 i (by omega) (by omega)
  by_cases h264 : i < 297
  · exact rows_get 33 264 rows264 i (by omega) (by omega)
  by_cases h297 : i < 330
  · exact rows_get 33 297 rows297 i (by omega) (by omega)
  omega

theorem tests : Tests knot00 d84 spots where
  len := by decide +kernel
  rows := rows_all
  each := by decide +kernel
  two := by decide +kernel
  next := by decide +kernel
  size := by decide +kernel
  word := by decide +kernel

theorem regular : Generic knot00 := generic tests
theorem spells : Reads knot00 d84 := reads tests

#print axioms regular
#print axioms spells
end KT84.Unknot84
