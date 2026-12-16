import KT84Cycles_K93

/- KT03 R21 K94. Adding the two crossings of a move II at two edges of one
   face keeps the sphere check. The large record has some table of cycles.
   Its length is found by removing the eight new darts (K90) and comparing
   with the old table after one exchange. No Euler bound is used and no
   polygon file is imported. -/
namespace KT84.Lens
open H7.Raw H7.Raw.Local KT84.Surface
open KT84.Swap KT84.Shrink KT84.Unlens KT84.Cycles
open KT84.Peel (labelsOK)
open KT84.FixedInsert (two)
open KT84.LocalInventory (Occurs append_hits zero_hits)
open KamuiKnot.Sphere (faceNext)
open KamuiKnot.Sphere.LabelRotation (remap)
open KT84.Ports19 (u v stops)
open KT84.Register25 (tiny)
open KT84.Map23 (B)
open KT84.CutMark (cut)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

/-! ## The incidence of the larger record -/

theorem count_remap (N m : Nat) (s : Bool) (w : List KamuiKnot.Sphere.Visit) :
    segOccurrences (segVisitMatches (N+m) s) (w.map (remap (fun k => N+k))) =
      segOccurrences (segVisitMatches m s) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have b : (N+x.label == N+m) = (x.label == m) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      omega
    have e : segVisitMatches (N+m) s (remap (fun k => N+k) x) = segVisitMatches m s x := by
      show ((N+x.label == N+m) && (x.over == s)) = ((x.label == m) && (x.over == s))
      rw [b]
    simp only [List.map_cons,segOccurrences,ih,e]

theorem outer {D : KamuiKnot.Sphere.Diagram} (occ : Occurs D) (g : Nat) (p h r : Bool) :
    Occurs (KT84.Splice27.add D g p h r) := by
  let a := (tiny p h r).visits.map (remap (fun k => D.cw.length+k))
  have whole := List.take_append_drop g D.visits
  have wa := List.take_append_drop 2 a
  have small := tiny_occ p h r
  have origin : ∀ z, z ∈ a → ∃ t, t ∈ (tiny p h r).visits ∧ z.label = D.cw.length+t.label := by
    intro z hz
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hz
    refine ⟨t,ht,?_⟩
    rw [← e] <;> rfl
  have parts : ∀ z, z ∈ (KT84.Splice27.add D g p h r).visits → z ∈ D.visits ∨ z ∈ a := by
    intro z hz
    change z ∈ a.take 2 ++ (D.visits.take g ++ (a.drop 2 ++ D.visits.drop g)) at hz
    rcases List.mem_append.mp hz with k | k
    · exact Or.inr (List.mem_of_mem_take k)
    · rcases List.mem_append.mp k with k | k
      · exact Or.inl (List.mem_of_mem_take k)
      · rcases List.mem_append.mp k with k | k
        · exact Or.inr (List.mem_of_mem_drop k)
        · exact Or.inl (List.mem_of_mem_drop k)
  have total : ∀ f : KamuiKnot.Sphere.Visit → Bool,
      segOccurrences f (KT84.Splice27.add D g p h r).visits =
        segOccurrences f D.visits+segOccurrences f a := by
    intro f
    change segOccurrences f
      (a.take 2 ++ (D.visits.take g ++ (a.drop 2 ++ D.visits.drop g))) = _
    rw [append_hits,append_hits,append_hits]
    have x := append_hits f (D.visits.take g) (D.visits.drop g)
    have y := append_hits f (a.take 2) (a.drop 2)
    rw [whole] at x
    rw [wa] at y
    omega
  have size : (KT84.Splice27.add D g p h r).cw.length = D.cw.length+2 := by
    simp [KT84.Splice27.add]
  constructor
  · intro z hz
    rw [size]
    rcases parts z hz with k | k
    · obtain ⟨x,y⟩ := occ.labels z k
      exact ⟨x,by omega⟩
    · obtain ⟨t,ht,e⟩ := origin z k
      obtain ⟨x,y⟩ := small.labels t ht
      have y' : t.label ≤ 2 := y
      exact ⟨by omega,by omega⟩
  · intro z hz s
    rw [total]
    rcases parts z hz with k | k
    · have o := occ.once z k s
      have l := (occ.labels z k).2
      have none' := zero_hits (f := segVisitMatches z.label s) (w := a) (by
        intro x hx
        obtain ⟨t,ht,e⟩ := origin x hx
        have pos := (small.labels t ht).1
        have ne : x.label ≠ z.label := by omega
        simp [segVisitMatches,ne])
      omega
    · obtain ⟨t,ht,e⟩ := origin z k
      have pos := (small.labels t ht).1
      have o := small.once t ht s
      have c := count_remap D.cw.length t.label s (tiny p h r).visits
      rw [← e] at c
      have c' : segOccurrences (segVisitMatches z.label s) a =
        segOccurrences (segVisitMatches t.label s) (tiny p h r).visits := c
      have none' := zero_hits (f := segVisitMatches z.label s) (w := D.visits) (by
        intro x hx
        have l := (occ.labels x hx).2
        have ne : x.label ≠ z.label := by omega
        simp [segVisitMatches,ne])
      omega

/-! ## The insertion at the beginning -/

theorem crossed {d : Diagram} (val : Valid d) {g : Nat} (short : g < d.visits.length) :
    0 < crossings d := by
  apply Nat.pos_of_ne_zero
  intro z
  have e := KT84.KinkValid.empty (KT84.Inventory.labels val) z
  have none' : d.visits.length = 0 := by
    rw [e] <;> rfl
  omega

theorem high_valid {d : Diagram} {g : Nat} {p h r : Bool} (val : Valid d)
    (short : g < d.visits.length)
    (fit : ∀ table, KamuiKnot.Sphere.check (diagram d) table = true →
      KT84.InsertFace.Fits d table g p h r) : Valid (two d 0 g p h r) := by
  have oD := KT84.LocalInventory.of_valid val
  have some' := crossed val short
  have span := KT84.StoredFold.span val some'
  have card : (diagram d).cw.length = crossings d := by simp [diagram,crossings]
  have long : (diagram d).visits.length = d.visits.length := by simp [diagram]
  have highC : (KT84.Splice27.add (diagram d) g p h r).cw.length =
      (diagram d).cw.length+2 := by simp [KT84.Splice27.add]
  have short' : g < (diagram d).visits.length := by omega
  have highV : (KT84.Splice27.add (diagram d) g p h r).visits.length =
      (diagram d).visits.length+4 := by
    simp [KT84.Splice27.add,tiny]
    omega
  have nz : (diagram d).cw.length ≠ 0 := by omega
  have oE := outer oD g p h r
  obtain ⟨T,ok⟩ := val.2
  have room := fit T ok
  obtain ⟨P,num⟩ := to_part nz ok
  have W := wired oD oE rfl highV short' (KT84.Splice27.outside short' p h r)
    (KT84.Splice27.inside short' p h r)
  obtain ⟨t,Q⟩ := face_part oE (by omega) (by omega)
  have finish : t.length = (KT84.Splice27.add (diagram d) g p h r).cw.length+2 →
      Valid (two d 0 g p h r) := by
    intro l
    refine ⟨KT84.FixedInsert.signed val 0 g p h r,t,?_⟩
    rw [KT84.InsertFace.geometry]
    exact of_part (by omega) oE (by omega) Q l
  have range : 4*(KT84.Splice27.add (diagram d) g p h r).cw.length =
      2*((diagram d).visits.length+4) := by omega
  have Q' := Q
  rw [range] at Q'
  have Z := removed short' W Q'
  have count := rest_length (K g) (S g) t
  rw [lost short' W Q'] at count
  have back : 4*(diagram d).cw.length = 2*(diagram d).visits.length := by omega
  rw [back] at P
  obtain ⟨hu,hv,differ,equal⟩ := sides p h r (decide (g=0))
  cases k : (decide (g=0) && r) with
  | true =>
    have kk := k
    simp only [Bool.and_eq_true] at kk
    obtain ⟨k1,k2⟩ := kk
    have st : (stops p h r (decide (g=0))).length = 2 := by
      rw [k1,k2,(loner p h).2.1] <;> rfl
    rw [equal k] at Z
    have Z' := part_congr Z (fun x _ => trade_same (faceNext (diagram d)) _ x)
    have l := same_length Z' P
    exact finish (by omega)
  | false =>
    have st : (stops p h r (decide (g=0))).length = 1 := by
      rw [single p h r _ k] <;> rfl
    have ne : B (diagram d).visits.length g (u p h r (decide (g=0))) ≠
        B (diagram d).visits.length g (v p h r (decide (g=0))) :=
      fun e => differ k (port_inj short' hu hv e)
    obtain ⟨s,Y,change'⟩ := swap P (KT84.Wiring26.port_lt short' hu)
      (KT84.Wiring26.port_lt short' hv) ne
    have l := same_length Z Y
    rcases change' with ⟨x,_⟩ | ⟨_,apart,_⟩
    · exact finish (by omega)
    · exfalso
      rcases room with ⟨g0,r1⟩ | ⟨w,hw,hu',hv'⟩
      · simp [g0,r1] at k
      · rw [← long] at hu' hv'
        exact apart w hw hu' hv'

/-! ## Any two places -/

/-- Move II upward at two edges of one face. -/
theorem up_two {lo hi : Diagram} {i j : Nat} {p h r : Bool} (val : Valid lo)
    (signs : validSigns hi = true) (lab : labelsOK hi) (le : i ≤ j)
    (cap : j < lo.visits.length)
    (word : View hi (addII (decode lo) (crossings lo) i (j-i) p h r))
    (fit : ∀ table, KamuiKnot.Sphere.check (diagram (cut lo i)) table = true →
      KT84.InsertFace.Fits (cut lo i) table (j-i) p h r) : Valid hi := by
  have old := KT84.Inventory.labels val
  have cl := KT84.KinkValid.cut_labels old i
  have cs : validSigns (cut lo i) = true := val.1
  have low : Valid (cut lo i) := KT84.Representative.valid val (KT84.CutMark.same lo i) cs cl
  have long : (cut lo i).visits.length = lo.visits.length := by
    simp [cut] <;> omega
  have dl : (decode lo).length = lo.visits.length := by simp [decode]
  have span := KT84.StoredFold.span val (crossed val cap)
  have new := high_valid low (show j-i < (cut lo i).visits.length by omega) fit
  have site : Gap (i+(j-i)) (decode lo) := Or.inr (by omega)
  have first := KT84.TwoBirth.front (n := crossings lo) site p h r
  have idn : Same (two (cut lo i) 0 (j-i) p h r) hi := by
    refine ⟨?_,?_⟩
    · rw [KT84.FixedInsert.decoded (cut lo i) (Nat.zero_le _) p h r cl,Nat.sub_zero,
        KT84.CutMark.decoded]
      exact Orbit.sym (Orbit.chain word.1 first)
    · have c : crossings (two (cut lo i) 0 (j-i) p h r) = crossings lo+2 := by
        simp [two,cut,crossings]
      have a := word.2
      have b := addII_length (decode lo) (crossings lo) i (j-i) p h r
      omega
  exact KT84.Representative.valid new idn signs lab

#print axioms outer
#print axioms high_valid
#print axioms up_two
end KT84.Lens
