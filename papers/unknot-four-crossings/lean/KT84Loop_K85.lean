import KT84Unloop_K84

/- KT03 R19 K85. Adding the crossing of a move I keeps the sphere check.
   The converse of KT84.Uncurl.valid: one new face consists of a single
   dart, and the other three new darts are inserted after the darts 0 and
   2L-1 of the old table. No polygon file is imported. -/
namespace KT84.KinkValid
open H7.Raw H7.Raw.Local KT84.Surface
open KT84.Peel (mark labelsOK sign)
open KT84.CutMark (cut)
open KT84.Equivalence (same_sym)
open KT84.LocalInventory (Occurs append_hits)
open KT84.FaceTableMap (flat)
open KT84.Bypass (old)
open KT84.Reverse (J)
open KamuiKnot.Sphere (faceNext incidenceOK checkFaces checkWalk FaceTable)
open KamuiKnot.Sphere.LabelRotation (R)
set_option maxHeartbeats 4000000

/-! ## Inserting darts into a walk -/

def Chain (f : Nat → Option Nat) : Nat → List Nat → Nat → Prop
  | c, [], y => f c = some y
  | c, t::r, y => f c = some t ∧ Chain f t r y

theorem chain_stop {f : Nat → Option Nat} {a : Nat} (l : List Nat) :
    ∀ c, Chain f c l a → checkWalk f a c l = true := by
  induction l with
  | nil =>
    intro c h
    have e : f c = some a := h
    simp [checkWalk,e]
  | cons t r ih =>
    intro c h
    obtain ⟨e,k⟩ := h
    simp [checkWalk,e,ih t k]

theorem chain_go {f : Nat → Option Nat} {a t : Nat} {r : List Nat} (l : List Nat) :
    ∀ c, Chain f c l t → checkWalk f a t r = true → checkWalk f a c (l ++ t::r) = true := by
  induction l with
  | nil =>
    intro c h k
    have e : f c = some t := h
    simp [checkWalk,e,k]
  | cons u l ih =>
    intro c h k
    obtain ⟨e,m⟩ := h
    simp [checkWalk,e,ih u m k]

theorem face_cons {f : Nat → Option Nat} {a : Nat} {w : List Nat} {t : FaceTable}
    (k : checkWalk f a a w = true) (rest : checkFaces f t = true) :
    checkFaces f ((a::w)::t) = true := by
  simp [checkFaces,k,rest]

def grow (ins : Nat → List Nat) (x : Nat) : List Nat := x :: ins x

theorem grow_cons (ins : Nat → List Nat) (x : Nat) (w : List Nat) :
    (x::w).flatMap (grow ins) = x :: (ins x ++ w.flatMap (grow ins)) := by
  rw [List.flatMap_cons] <;> rfl

theorem grow_walk {f F : Nat → Option Nat} {ins : Nat → List Nat}
    (good : ∀ x y, F x = some y → Chain f x (ins x) y) (a : Nat) (w : List Nat) :
    ∀ c, checkWalk F a c w = true →
      checkWalk f a c (ins c ++ w.flatMap (grow ins)) = true := by
  induction w with
  | nil =>
    intro c h
    have e : F c = some a := by simpa [checkWalk] using h
    have k := chain_stop (ins c) c (good c a e)
    simpa using k
  | cons t w ih =>
    intro c h
    by_cases e : F c = some t
    · have tail : checkWalk F a t w = true := by simpa [checkWalk,e] using h
      rw [grow_cons]
      exact chain_go (ins c) c (good c t e) (ih t tail)
    · simp [checkWalk,e] at h

theorem grow_faces {f F : Nat → Option Nat} {ins : Nat → List Nat}
    (good : ∀ x y, F x = some y → Chain f x (ins x) y) (t : FaceTable)
    (ok : checkFaces F t = true) :
    checkFaces f (t.map (fun w => w.flatMap (grow ins))) = true := by
  induction t with
  | nil => rfl
  | cons u t ih =>
    cases u with
    | nil => simp [checkFaces] at ok
    | cons a w =>
      by_cases valid : checkWalk F a a w = true
      · have tail : checkFaces F t = true := by simpa [checkFaces,valid] using ok
        have k := grow_walk good a w a valid
        have rest := ih tail
        rw [List.map_cons]
        show checkFaces f ((a::w).flatMap (grow ins) :: _) = true
        rw [grow_cons]
        exact face_cons k rest
      · simp [checkFaces,valid] at ok

theorem grow_flat (ins : Nat → List Nat) (t : FaceTable) :
    flat (t.map (fun w => w.flatMap (grow ins))) = (flat t).flatMap (grow ins) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    show a.flatMap (grow ins) ++ flat (t.map (fun w => w.flatMap (grow ins))) =
      (a ++ flat t).flatMap (grow ins)
    rw [ih,List.flatMap_append]

/-! ## Counting -/

/-- A is inserted after dart 0 and B after dart z. -/
def plug (z : Nat) (A B : List Nat) (x : Nat) : List Nat :=
  if x = 0 then A else if x = z then B else []

theorem plug_zero (z : Nat) (A B : List Nat) : plug z A B 0 = A := by
  simp [plug]

theorem plug_last {z : Nat} (nz : z ≠ 0) (A B : List Nat) : plug z A B z = B := by
  simp [plug,nz]

theorem plug_else {z x : Nat} (a : x ≠ 0) (b : x ≠ z) (A B : List Nat) :
    plug z A B x = [] := by
  simp [plug,a,b]

theorem occ_cons (f : Nat → Bool) (x : Nat) (w : List Nat) :
    segOccurrences f (x::w) = (if f x = true then 1 else 0)+segOccurrences f w := rfl

theorem hit (x p : Nat) : (if (x == p) = true then 1 else 0 : Nat) = if x = p then 1 else 0 := by
  by_cases h : x = p
  · simp [h]
  · simp [h]

theorem one_hit (x p : Nat) :
    segOccurrences (fun q => q == p) [x] = if x = p then 1 else 0 := by
  by_cases h : x = p
  · simp [segOccurrences,h]
  · simp [segOccurrences,h]

theorem two_hit (x y p : Nat) : segOccurrences (fun q => q == p) [x,y] =
    (if x = p then 1 else 0)+(if y = p then 1 else 0) := by
  have a : segOccurrences (fun q => q == p) [x,y] =
      (if (x == p) = true then 1 else 0)+segOccurrences (fun q => q == p) [y] := rfl
  rw [a,one_hit,hit]

theorem grow_count {z : Nat} (nz : z ≠ 0) (A B : List Nat) (p : Nat) (w : List Nat) :
    segOccurrences (fun q => q == p) (w.flatMap (grow (plug z A B))) =
      segOccurrences (fun q => q == p) w +
      segOccurrences (fun q => q == 0) w * segOccurrences (fun q => q == p) A +
      segOccurrences (fun q => q == z) w * segOccurrences (fun q => q == p) B := by
  induction w with
  | nil => simp [segOccurrences]
  | cons x w ih =>
    rw [grow_cons,occ_cons _ x (plug z A B x ++ w.flatMap (grow (plug z A B))),append_hits,ih,
      occ_cons _ x w,occ_cons _ x w,occ_cons _ x w]
    show (if (x == p) = true then 1 else 0 : Nat)+(_+_) =
      (if (x == p) = true then 1 else 0 : Nat)+_+((if (x == 0) = true then 1 else 0 : Nat)+_)*_+
        ((if (x == z) = true then 1 else 0 : Nat)+_)*_
    rw [hit x p,hit x 0,hit x z,Nat.add_mul,Nat.add_mul]
    by_cases a : x = 0
    · have b : x ≠ z := by omega
      rw [ite_eq_left a,ite_eq_right b,a,plug_zero,Nat.one_mul,Nat.zero_mul]
      omega
    · by_cases b : x = z
      · rw [ite_eq_right a,ite_eq_left b,b,plug_last nz,Nat.one_mul,Nat.zero_mul]
        omega
      · rw [ite_eq_right a,ite_eq_right b,plug_else a b,Nat.zero_mul,Nat.zero_mul]
        have e : segOccurrences (fun q => q == p) ([] : List Nat) = 0 := rfl
        rw [e]
        omega

theorem grow_length {z : Nat} (nz : z ≠ 0) (A B : List Nat) (w : List Nat) :
    (w.flatMap (grow (plug z A B))).length = w.length +
      segOccurrences (fun q => q == 0) w * A.length +
      segOccurrences (fun q => q == z) w * B.length := by
  induction w with
  | nil => simp [segOccurrences]
  | cons x w ih =>
    have e : ((x::w).flatMap (grow (plug z A B))).length =
        ((plug z A B x).length+(w.flatMap (grow (plug z A B))).length)+1 := by
      rw [grow_cons,List.length_cons,List.length_append]
    rw [e,ih,occ_cons _ x w,occ_cons _ x w,List.length_cons]
    show (_+_)+1 = (_+1)+((if (x == 0) = true then 1 else 0 : Nat)+_)*_+
        ((if (x == z) = true then 1 else 0 : Nat)+_)*_
    rw [hit x 0,hit x z,Nat.add_mul,Nat.add_mul]
    by_cases a : x = 0
    · have b : x ≠ z := by omega
      rw [ite_eq_left a,ite_eq_right b,a,plug_zero,Nat.one_mul,Nat.zero_mul]
      omega
    · by_cases b : x = z
      · rw [ite_eq_right a,ite_eq_left b,b,plug_last nz,Nat.one_mul,Nat.zero_mul]
        omega
      · rw [ite_eq_right a,ite_eq_right b,plug_else a b,Nat.zero_mul,Nat.zero_mul,
          List.length_nil]
        omega

theorem occ_le (f : Nat → Bool) (w : List Nat) : segOccurrences f w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons x w ih =>
    rw [occ_cons,List.length_cons]
    split <;> omega

/-- A table that is filled by the darts below N has no other dart. -/
theorem above {w : List Nat} {N : Nat} (tot : segOccurrences (old N) w = w.length) {p : Nat}
    (big : N ≤ p) : segOccurrences (fun q => q == p) w = 0 := by
  have all : ∀ j, segOccurrences (old (N+j)) w = w.length := by
    intro j
    induction j with
    | zero => exact tot
    | succ j ih =>
      have s := KT84.Bypass.split_at w (N+j)
      have l := occ_le (old (N+j+1)) w
      show segOccurrences (old (N+j+1)) w = w.length
      omega
  have s := KT84.Bypass.split_at w (N+(p-N))
  have l := occ_le (old (N+(p-N)+1)) w
  have a := all (p-N)
  rw [show N+(p-N) = p by omega] at s l a
  omega

/-! ## The new successor -/

theorem links {d : Diagram} {s h : Bool} (occ : Occurs (diagram (mark d s h)))
    (lab : labelsOK d) (pos : 0 < crossings d) {L : Nat} (len : d.visits.length = L)
    (wide : 0 < L) : ∃ A B m,
      ((A = [2*L] ∧ B = [2*L+2,2*L+3] ∧ m = 2*L+1) ∨
        (A = [2*L+1,2*L] ∧ B = [2*L+3] ∧ m = 2*L+2)) ∧
      faceNext (diagram (mark d s h)) m = some m ∧
      ∀ x y, faceNext (diagram d) x = some y →
        Chain (faceNext (diagram (mark d s h))) x (plug (2*L-1) A B x) y := by
  have long : (mark d s h).visits.length = L+2 := by simp [mark,len]
  have small : (diagram d).visits.length = L := by simpa [diagram] using len
  have nz : 2*L-1 ≠ 0 := by omega
  have G (p : Nat) (cap : p < 2*(L+2)) :
      faceNext (diagram (mark d s h)) p = R (diagram (mark d s h)) (J (mark d s h) p) :=
    KT84.InverseFamily.face_rule _ _ (by omega)
  have g (p : Nat) (cap : p < 2*L) : faceNext (diagram d) p = R (diagram d) (J d p) :=
    KT84.InverseFamily.face_rule _ _ (by omega)
  have g0 : faceNext (diagram d) 0 = R (diagram d) (2*L-1) := by
    rw [g 0 (by omega),KT84.Uncurl.mate_first d (by omega),len]
  have gl : faceNext (diagram d) (2*L-1) = R (diagram d) 0 := by
    have m := KT84.Uncurl.mate_last d (by omega)
    rw [len] at m
    rw [g (2*L-1) (by omega),m]
  have G0 : faceNext (diagram (mark d s h)) 0 = R (diagram (mark d s h)) (2*L+3) := by
    have m := KT84.Uncurl.mate_first (mark d s h) (by omega)
    rw [long] at m
    rw [G 0 (by omega),m,show 2*(L+2)-1 = 2*L+3 by omega]
  have Gl : faceNext (diagram (mark d s h)) (2*L-1) = R (diagram (mark d s h)) (2*L) := by
    rw [G (2*L-1) (by omega),KT84.Uncurl.mate_odd _ (by omega) (by omega),
      show 2*L-1+1 = 2*L by omega]
  have rot {p : Nat} (cap : p < 2*L) : R (diagram (mark d s h)) p = R (diagram d) p :=
    KT84.Uncurl.rotation occ lab (by omega)
  have n0 : faceNext (diagram (mark d s h)) (2*L) = R (diagram d) (2*L-1) := by
    rw [G (2*L) (by omega),KT84.Uncurl.mate_even _ (by omega) (by omega) (by omega),
      rot (by omega)]
  have n1 : faceNext (diagram (mark d s h)) (2*L+1) = R (diagram (mark d s h)) (2*L+2) := by
    rw [G (2*L+1) (by omega),KT84.Uncurl.mate_odd _ (by omega) (by omega)]
  have n2 : faceNext (diagram (mark d s h)) (2*L+2) = R (diagram (mark d s h)) (2*L+1) := by
    rw [G (2*L+2) (by omega),KT84.Uncurl.mate_even _ (by omega) (by omega) (by omega),
      show 2*L+2-1 = 2*L+1 by omega]
  have n3 : faceNext (diagram (mark d s h)) (2*L+3) = R (diagram d) 0 := by
    have m := KT84.Uncurl.mate_last (mark d s h) (by omega)
    rw [long,show 2*(L+2)-1 = 2*L+3 by omega] at m
    rw [G (2*L+3) (by omega),m,rot (by omega)]
  have inside : ∀ {x y : Nat}, faceNext (diagram d) x = some y → x ≠ 0 → x ≠ 2*L-1 →
      faceNext (diagram (mark d s h)) x = some y := by
    intro x y e a b
    have cap := KT84.UndoSwap.port_bound e
    rw [len] at cap
    have i : KT84.ProjectIII.Interior d x := ⟨by omega,by omega⟩
    exact (KT84.ProjectIII.face_mark i s h lab pos).trans e
  rcases KT84.Uncurl.corners occ len with ⟨c0,c2,c1,c3⟩ | ⟨c0,c3,c1,c2⟩
  · refine ⟨[2*L],[2*L+2,2*L+3],2*L+1,Or.inl ⟨rfl,rfl,rfl⟩,n1.trans c2,?_⟩
    intro x y e
    by_cases a : x = 0
    · rw [a] at e ⊢
      rw [plug_zero]
      exact ⟨G0.trans c3,n0.trans (g0.symm.trans e)⟩
    · by_cases b : x = 2*L-1
      · rw [b] at e ⊢
        rw [plug_last nz]
        exact ⟨Gl.trans c0,n2.trans c1,n3.trans (gl.symm.trans e)⟩
      · rw [plug_else a b]
        exact inside e a b
  · refine ⟨[2*L+1,2*L],[2*L+3],2*L+2,Or.inr ⟨rfl,rfl,rfl⟩,n2.trans c1,?_⟩
    intro x y e
    by_cases a : x = 0
    · rw [a] at e ⊢
      rw [plug_zero]
      exact ⟨G0.trans c3,n1.trans c2,n0.trans (g0.symm.trans e)⟩
    · by_cases b : x = 2*L-1
      · rw [b] at e ⊢
        rw [plug_last nz]
        exact ⟨Gl.trans c0,n3.trans (gl.symm.trans e)⟩
      · rw [plug_else a b]
        exact inside e a b

/-! ## The new table -/

theorem darts {e : KamuiKnot.Sphere.Diagram} {t : FaceTable} (nz : e.cw.length ≠ 0)
    (inc : incidenceOK e t = true) : (flat t).length = 4*e.cw.length := by
  simp only [incidenceOK,ite_eq_right nz,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    List.mem_range] at inc
  exact inc.1.2

theorem once_more {N T p a b c m : Nat} (cap : p < N+4) (lo : p < N → T = 1)
    (hi : N ≤ p → T = 0)
    (kind : (a = N ∧ b = N+2 ∧ c = N+3 ∧ m = N+1) ∨ (a = N ∧ b = N+1 ∧ c = N+3 ∧ m = N+2)) :
    (if m = p then 1 else 0)+(T+(if a = p then 1 else 0)+(if b = p then 1 else 0)+
      (if c = p then 1 else 0)) = 1 := by
  have T' : (p < N ∧ T = 1) ∨ (N ≤ p ∧ T = 0) := by
    by_cases k : p < N
    · exact Or.inl ⟨k,lo k⟩
    · exact Or.inr ⟨by omega,hi (by omega)⟩
  split <;> split <;> split <;> split <;> omega

theorem mark_valid {d : Diagram} (v : Valid d) (pos : 0 < crossings d) (s h : Bool) :
    Valid (mark d s h) := by
  have lab : labelsOK d := KT84.Inventory.labels v
  have occ := KT84.LocalInventory.mark (KT84.LocalInventory.of_valid v) s h
  have span := KT84.StoredFold.span v pos
  obtain ⟨L,len⟩ : ∃ L, d.visits.length = L := ⟨_,rfl⟩
  have two : L = 2*crossings d := by omega
  have card : (diagram d).cw.length = crossings d := by simp [diagram,crossings]
  have card' : (diagram (mark d s h)).cw.length = crossings d+1 := by
    simp [diagram,crossings,mark]
  have signs := mark_signs v.1 s h
  obtain ⟨A,B,m,kind,fixed,good⟩ := links occ lab pos len (by omega)
  obtain ⟨_,t,ok⟩ := v
  have inc := (KamuiKnot.Sphere.check_sound _ _ ok).1
  have walks : checkFaces (faceNext (diagram d)) t = true := by
    simpa [KamuiKnot.Sphere.check,inc] using ok
  have nzd : (diagram d).cw.length ≠ 0 := by omega
  obtain ⟨num,once⟩ := KT84.Uncurl.parts nzd inc
  have long := darts nzd inc
  rw [card] at num once long
  have nz : 2*L-1 ≠ 0 := by omega
  have one0 := once 0 (by omega)
  have one1 := once (2*L-1) (by omega)
  have tot : segOccurrences (old (2*L)) (flat t) = (flat t).length := by
    rw [KT84.Bypass.below (flat t) (2*L) (fun p hp => once p (by omega))]
    omega
  have faces := grow_faces good t walks
  let T : FaceTable := [m] :: t.map (fun w => w.flatMap (grow (plug (2*L-1) A B)))
  have flatT : flat T = m :: (flat t).flatMap (grow (plug (2*L-1) A B)) := by
    show [m] ++ flat (t.map (fun w => w.flatMap (grow (plug (2*L-1) A B)))) = _
    rw [grow_flat] <;> rfl
  have walkT : checkFaces (faceNext (diagram (mark d s h))) T = true := by
    have k : checkWalk (faceNext (diagram (mark d s h))) m m [] = true := by
      simp [checkWalk,fixed]
    exact face_cons k faces
  have again : incidenceOK (diagram (mark d s h)) T = true := by
    apply KT84.Uncurl.build (by omega) occ
    · rw [card']
      have k : (diagram (mark d s h)).visits.length = L+2 := by simp [diagram,mark,len]
      omega
    · rw [card']
      show (t.map (fun w => w.flatMap (grow (plug (2*L-1) A B)))).length+1 = _
      rw [List.length_map]
      omega
    · rw [card',flatT,List.length_cons,grow_length nz,one0,one1]
      rcases kind with ⟨a,b,_⟩ | ⟨a,b,_⟩
      · have x : A.length = 1 := by rw [a] <;> rfl
        have y : B.length = 2 := by rw [b] <;> rfl
        omega
      · have x : A.length = 2 := by rw [a] <;> rfl
        have y : B.length = 1 := by rw [b] <;> rfl
        omega
    · intro p hp
      rw [card'] at hp
      rw [flatT,occ_cons,grow_count nz,one0,one1,Nat.one_mul,Nat.one_mul]
      have lo : p < 2*L → segOccurrences (fun q => q == p) (flat t) = 1 :=
        fun k => once p (by omega)
      have hi : 2*L ≤ p → segOccurrences (fun q => q == p) (flat t) = 0 := above tot
      rcases kind with ⟨a,b,c⟩ | ⟨a,b,c⟩
      · have x : segOccurrences (fun q => q == p) A = if 2*L = p then 1 else 0 := by
          rw [a,one_hit]
        have y : segOccurrences (fun q => q == p) B =
            (if 2*L+2 = p then 1 else 0)+(if 2*L+3 = p then 1 else 0) := by
          rw [b,two_hit]
        have z : (if (m == p) = true then 1 else 0 : Nat) = if m = p then 1 else 0 := hit m p
        have k := once_more (by omega) lo hi (a := 2*L) (b := 2*L+2) (c := 2*L+3) (m := m)
          (Or.inl ⟨rfl,rfl,rfl,c⟩)
        rw [x,y]
        show (if (m == p) = true then 1 else 0 : Nat)+_ = 1
        rw [z]
        omega
      · have x : segOccurrences (fun q => q == p) A =
            (if 2*L+1 = p then 1 else 0)+(if 2*L = p then 1 else 0) := by
          rw [a,two_hit]
        have y : segOccurrences (fun q => q == p) B = if 2*L+3 = p then 1 else 0 := by
          rw [b,one_hit]
        have z : (if (m == p) = true then 1 else 0 : Nat) = if m = p then 1 else 0 := hit m p
        have k := once_more (by omega) lo hi (a := 2*L) (b := 2*L+1) (c := 2*L+3) (m := m)
          (Or.inr ⟨rfl,rfl,rfl,c⟩)
        rw [x,y]
        show (if (m == p) = true then 1 else 0 : Nat)+_ = 1
        rw [z]
        omega
  refine ⟨signs,T,?_⟩
  unfold KamuiKnot.Sphere.check
  rw [ite_eq_left again]
  exact walkT

theorem first_kink (s h : Bool) : Valid (mark ⟨[],[]⟩ s h) := by
  cases s <;> cases h
  · exact ⟨rfl,[[0,1],[2],[3]],by decide +kernel⟩
  · exact ⟨rfl,[[0],[1],[2,3]],by decide +kernel⟩
  · exact ⟨rfl,[[0],[1],[2,3]],by decide +kernel⟩
  · exact ⟨rfl,[[0,1],[2],[3]],by decide +kernel⟩

/-- Move I upward. -/
theorem up_one {hi lo : Diagram} (s : Down hi lo) (size : crossings hi = crossings lo+1)
    (v : Valid lo) (signs : validSigns hi = true) (lab : labelsOK hi) : Valid hi := by
  have low : labelsOK lo := KT84.Inventory.labels v
  obtain ⟨k,p,h,t⟩ := place s size low
  have vc : Valid (cut lo k) :=
    KT84.Representative.valid v (KT84.CutMark.same lo k) v.1 (cut_labels low k)
  have vm : Valid (mark (cut lo k) p h) := by
    by_cases zero : crossings lo = 0
    · have e : cut lo k = ⟨[],[]⟩ := empty (cut_labels low k) zero
      rw [e]
      exact first_kink p h
    · have c : crossings (cut lo k) = crossings lo := rfl
      exact mark_valid vc (by omega) p h
  exact KT84.Representative.valid vm (same_sym t) signs lab

#print axioms grow_faces
#print axioms links
#print axioms mark_valid
#print axioms first_kink
#print axioms up_one
end KT84.KinkValid
