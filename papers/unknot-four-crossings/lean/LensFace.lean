import LensPut
import KT84Unlens_K90
import Explicit28b

/- TwoFace, part 4. Darts and faces. A face of the record gives a coat in
   the sense of K101. Two sides with the same bit for every coat lie on
   one face, and the record cut at the first place has the ports of
   InsertFace there. The last theorem is TwoFace from Paint. -/
namespace KT84.FaceII
open H7.Raw H7.Raw.Local KT84.Surface KT84.Actual
open KT84.CutMark (cut)
open KamuiKnot.Sphere (faceNext FaceTable)
set_option maxHeartbeats 4000000

/-! ## Darts -/

theorem side_zero (N : Nat) : sideDart N 0 true = 4*N-1 := by
  show (if 0 = 0 then 4*N-1 else 2*0-1) = 4*N-1
  rw [ite_eq_left rfl]

theorem side_left {N k : Nat} (h : ¬k = 0) : sideDart N k true = 2*k-1 := by
  show (if k = 0 then 4*N-1 else 2*k-1) = 2*k-1
  rw [ite_eq_right h]

theorem side_right {N k : Nat} (h : ¬k = 2*N) : sideDart N k false = 2*k := by
  show (if k = 2*N then 0 else 2*k) = 2*k
  rw [ite_eq_right h]

theorem side_last (N : Nat) : sideDart N (2*N) false = 0 := by
  show (if 2*N = 2*N then 0 else 2*(2*N)) = 0
  rw [ite_eq_left rfl]

theorem side_lt {N k : Nat} (pos : 0 < N) (hk : k ≤ 2*N) (s : Bool) :
    sideDart N k s < 4*N := by
  cases s
  · by_cases h : k = 2*N
    · rw [h,side_last]
      omega
    · rw [side_right h]
      omega
  · by_cases h : k = 0
    · rw [h,side_zero]
      omega
    · rw [side_left h]
      omega

theorem side_end {N : Nat} (pos : 0 < N) (s : Bool) : sideDart N (2*N) s = sideDart N 0 s := by
  cases s
  · rw [side_last,side_right (show ¬0 = 2*N by omega)]
  · rw [side_left (show ¬2*N = 0 by omega),side_zero]
    omega

/-! ## Coats -/

/-- The bit of a side tells whether its dart is in the list. -/
def coat (N : Nat) (w : List Nat) : Coat := fun k s => decide (sideDart N k s ∈ w)

theorem tint_coat {N p : Nat} (w : List Nat) (hp : p < 4*N) :
    (coat N w).tint p = decide (p ∈ w) := by
  unfold Coat.tint
  by_cases odd : p%2 = 1
  · rw [ite_eq_left odd]
    have e : sideDart N ((p+1)/2) true = p := by
      rw [side_left (show ¬(p+1)/2 = 0 by omega)]
      omega
    show decide (sideDart N ((p+1)/2) true ∈ w) = decide (p ∈ w)
    rw [e]
  · rw [ite_eq_right odd]
    have e : sideDart N (p/2) false = p := by
      rw [side_right (show ¬p/2 = 2*N by omega)]
      omega
    show decide (sideDart N (p/2) false ∈ w) = decide (p ∈ w)
    rw [e]

/-- A dart is on one face only. -/
theorem one_face {t : List (List Nat)} (once : ∀ p, t.flatten.count p ≤ 1) {w z : List Nat}
    {p : Nat} (hw : w ∈ t) (hz : z ∈ t) (pw : p ∈ w) (pz : p ∈ z) : w = z := by
  induction t with
  | nil => cases hw
  | cons a t ih =>
    have total : ∀ q, a.count q+t.flatten.count q ≤ 1 := by
      intro q
      have k := once q
      rw [List.flatten_cons,List.count_append] at k
      exact k
    have far : p ∈ a → ∀ x, x ∈ t → ¬p ∈ x := by
      intro pa x hx px
      have k1 := List.count_pos_iff.mpr pa
      have k2 := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨x,hx,px⟩)
      have k3 := total p
      omega
    rcases List.mem_cons.mp hw with e | e
    · rcases List.mem_cons.mp hz with k | k
      · rw [e,k]
      · rw [e] at pw
        exact absurd pz (far pw z k)
    · rcases List.mem_cons.mp hz with k | k
      · rw [k] at pz
        exact absurd pw (far pz w e)
      · exact ih (fun q => Nat.le_trans (Nat.le_add_left _ _) (total q)) e k

theorem faces {d : Diagram} (pos : 0 < crossings d) {t : FaceTable}
    (ok : KamuiKnot.Sphere.check (diagram d) t = true) :
    KT84.Swap.Part (faceNext (diagram d)) (4*crossings d) t := by
  have card : (diagram d).cw.length = crossings d := by simp [diagram,crossings]
  have k := (KT84.Shrink.to_part (by rw [card]; omega) ok).1
  rw [card] at k
  exact k

theorem face_even {d : Diagram} (v : Valid d) (pos : 0 < crossings d) {t : FaceTable}
    (P : KT84.Swap.Part (faceNext (diagram d)) (4*crossings d) t) {w : List Nat}
    (hw : w ∈ t) : Even d (coat (crossings d) w) := by
  constructor
  · intro s
    show decide (sideDart (crossings d) (2*crossings d) s ∈ w) =
      decide (sideDart (crossings d) 0 s ∈ w)
    rw [side_end pos]
  · intro p q h
    have cap : p < 4*crossings d := by
      have a := KT84.UndoSwap.port_bound h
      rw [KT84.StoredFold.span v pos] at a
      omega
    obtain ⟨x,hx,px⟩ := KT84.Swap.part_cover P cap
    have qx := KT84.Swap.loop_go (P.loops x hx) h px
    rw [tint_coat w cap,tint_coat w (KT84.Swap.part_lt P hx qx)]
    apply decide_eq_decide.mpr
    constructor
    · intro pw
      exact KT84.Swap.loop_go (P.loops w hw) h pw
    · intro qw
      rw [one_face (KT84.Swap.part_le P) hw hx qw qx]
      exact px

/-- Sides with the same bit for every coat are on one face. -/
theorem glued {d : Diagram} (v : Valid d) (pos : 0 < crossings d) {t : FaceTable}
    (ok : KamuiKnot.Sphere.check (diagram d) t = true) {k1 k2 : Nat} {s1 s2 : Bool}
    (hk : k1 ≤ 2*crossings d) (bits : ∀ m : Coat, Even d m → m k1 s1 = m k2 s2) :
    ∃ w, w ∈ t ∧ sideDart (crossings d) k1 s1 ∈ w ∧ sideDart (crossings d) k2 s2 ∈ w := by
  have P := faces pos ok
  obtain ⟨w,hw,x⟩ := KT84.Swap.part_cover P (side_lt pos hk s1)
  have k : decide (sideDart (crossings d) k1 s1 ∈ w) =
      decide (sideDart (crossings d) k2 s2 ∈ w) := bits _ (face_even v pos P hw)
  rw [decide_eq_true x] at k
  exact ⟨w,hw,x,of_decide_eq_true k.symm⟩

/-! ## The record cut at the first place -/

theorem cut_len {d : Diagram} {i N : Nat} (sp : d.visits.length = 2*N) (hi : i ≤ 2*N) :
    (cut d i).visits.length = 2*N := by
  show (d.visits.drop i ++ d.visits.take i).length = 2*N
  rw [List.length_append,List.length_drop,List.length_take,sp]
  omega

theorem cut_zero (d : Diagram) : cut d 0 = d := by
  have e : d.visits.drop 0 ++ d.visits.take 0 = d.visits := by
    rw [List.drop_zero,List.take_zero,List.append_nil]
  exact congrArg (fun l => (⟨l,d.hands⟩ : Diagram)) e

theorem cut_back {d : Diagram} {i N : Nat} (sp : d.visits.length = 2*N) :
    cut (cut d i) (2*N-i) = d := by
  have l : (d.visits.drop i).length = 2*N-i := by rw [List.length_drop,sp]
  have e : (d.visits.drop i ++ d.visits.take i).drop (2*N-i) ++
      (d.visits.drop i ++ d.visits.take i).take (2*N-i) = d.visits := by
    rw [List.drop_left' l,List.take_left' l,List.take_append_drop]
  exact congrArg (fun l => (⟨l,d.hands⟩ : Diagram)) e

theorem still (n x : Nat) : KT84.CyclicPorts.T 0 n x = x := by
  unfold KT84.CyclicPorts.T KT84.Offsets.shift
  rw [ite_eq_right (show ¬x/2 < 0 by omega)]
  by_cases h : x/2 < 0+n
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- A table of the cut record comes from a table of the record. -/
theorem back {d : Diagram} (v : Valid d) (pos : 0 < crossings d) {i : Nat}
    (hi : i < 2*crossings d) {t' : FaceTable}
    (ok : KamuiKnot.Sphere.check (diagram (cut d i)) t' = true) :
    ∃ t : FaceTable, KamuiKnot.Sphere.check (diagram d) t = true ∧
      ∀ w, w ∈ t → ∃ w', w' ∈ t' ∧
        ∀ x, x ∈ w → KT84.CyclicPorts.T i (2*crossings d-i) x ∈ w' := by
  have sp := KT84.StoredFold.span v pos
  by_cases z : i = 0
  · rw [z,cut_zero] at ok
    refine ⟨t',ok,fun w hw => ⟨w,hw,fun x hx => ?_⟩⟩
    rw [z,still]
    exact hx
  · have len := cut_len (d := d) sp (Nat.le_of_lt hi)
    have v' : Valid (cut d i) := KT84.Representative.valid v (KT84.CutMark.same d i)
      (show validSigns (cut d i) = true from v.1) (KT84.CutMark.valid_labels v i)
    have cap : 2*crossings d-i < (cut d i).visits.length := by
      rw [len]
      omega
    have k := KT84.Explicit28.rotated v' ok (show 0 < crossings (cut d i) from pos) cap
    have es : (cut d i).visits.length-(2*crossings d-i) = i := by
      rw [len]
      omega
    rw [cut_back sp,es] at k
    refine ⟨_,k,?_⟩
    intro w hw
    obtain ⟨w',hw',e⟩ := List.mem_map.mp hw
    refine ⟨w',hw',?_⟩
    intro x hx
    rw [← e] at hx
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp hx
    rw [← ey,KT84.SphereTransport.undoT]
    exact hy

/-! ## Ports -/

theorem turn_low {i n k : Nat} (h : k < i) (s : Nat) (hs : s < 2) :
    KT84.CyclicPorts.T i n (2*k+s) = 2*(k+n)+s := by
  unfold KT84.CyclicPorts.T KT84.Offsets.shift
  have e : (2*k+s)/2 = k := by omega
  rw [e,ite_eq_left h]
  omega

theorem turn_high {i n k : Nat} (h : ¬k < i) (h' : k < i+n) (s : Nat) (hs : s < 2) :
    KT84.CyclicPorts.T i n (2*k+s) = 2*(k-i)+s := by
  unfold KT84.CyclicPorts.T KT84.Offsets.shift
  have e : (2*k+s)/2 = k := by omega
  rw [e,ite_eq_right h,ite_eq_left h']
  omega

theorem turn_first {N i : Nat} (hi : i < 2*N) (s : Bool) :
    KT84.CyclicPorts.T i (2*N-i) (sideDart N i s) = if s = true then 2*(2*N)-1 else 0 := by
  cases s
  · show KT84.CyclicPorts.T i (2*N-i) (sideDart N i false) = 0
    have k := turn_high (i := i) (n := 2*N-i) (k := i) (by omega) (by omega) 0 (by omega)
    rw [side_right (show ¬i = 2*N by omega)]
    exact k.trans (by omega)
  · show KT84.CyclicPorts.T i (2*N-i) (sideDart N i true) = 2*(2*N)-1
    by_cases z : i = 0
    · rw [z,side_zero,still]
      omega
    · have k := turn_low (i := i) (n := 2*N-i) (k := i-1) (by omega) 1 (by omega)
      rw [show 2*(i-1)+1 = 2*i-1 by omega] at k
      rw [side_left z,k]
      omega

theorem turn_second {N i g : Nat} (hi : i+g < 2*N) (hg : 0 < g) (s : Bool) :
    KT84.CyclicPorts.T i (2*N-i) (sideDart N (i+g) s) =
      if s = true then 2*g-1 else 2*g := by
  cases s
  · show KT84.CyclicPorts.T i (2*N-i) (sideDart N (i+g) false) = 2*g
    have k := turn_high (i := i) (n := 2*N-i) (k := i+g) (by omega) (by omega) 0 (by omega)
    rw [side_right (show ¬i+g = 2*N by omega)]
    exact k.trans (by omega)
  · show KT84.CyclicPorts.T i (2*N-i) (sideDart N (i+g) true) = 2*g-1
    have k := turn_high (i := i) (n := 2*N-i) (k := i+g-1) (by omega) (by omega) 1 (by omega)
    rw [show 2*(i+g-1)+1 = 2*(i+g)-1 by omega] at k
    rw [side_left (show ¬i+g = 0 by omega),k]
    omega

theorem port_first (n g : Nat) (p h r : Bool) :
    KT84.Map23.B n g (KT84.Ports19.u p h r false) =
      if (!((p == h) != r)) = true then 2*n-1 else 0 := by
  cases p <;> cases h <;> cases r <;> rfl

theorem port_second (n g : Nat) (p h r : Bool) :
    KT84.Map23.B n g (KT84.Ports19.v p h r false) =
      if (p == h) = true then 2*g-1 else 2*g := by
  cases p <;> cases h <;> rfl

theorem port_same (n g : Nat) (p h : Bool) :
    KT84.Map23.B n g (KT84.Ports19.u p h false true) = 2*n-1 ∧
      KT84.Map23.B n g (KT84.Ports19.v p h false true) = 0 := ⟨rfl,rfl⟩

theorem fits_of {d : Diagram} (v : Valid d) (pos : 0 < crossings d) {i g : Nat}
    {p h r : Bool} (hi : i+g < 2*crossings d)
    (bits : ∀ m : Coat, Even d m → m i (!((p == h) != r)) = m (i+g) (p == h))
    {t' : FaceTable} (ok : KamuiKnot.Sphere.check (diagram (cut d i)) t' = true) :
    KT84.InsertFace.Fits (cut d i) t' g p h r := by
  have sp := KT84.StoredFold.span v pos
  have len := cut_len (d := d) (i := i) sp (by omega)
  by_cases free : g = 0 ∧ r = true
  · exact Or.inl free
  refine Or.inr ?_
  obtain ⟨t,ht,tr⟩ := back v pos (show i < 2*crossings d by omega) ok
  obtain ⟨w,hw,x1,x2⟩ := glued v pos ht (show i ≤ 2*crossings d by omega) bits
  obtain ⟨w',hw',go⟩ := tr w hw
  have y1 := go _ x1
  have y2 := go _ x2
  rw [turn_first (show i < 2*crossings d by omega)] at y1
  refine ⟨w',hw',?_⟩
  rw [len]
  by_cases z : g = 0
  · have rf : r = false := by
      cases r
      · rfl
      · exact absurd ⟨z,rfl⟩ free
    rw [z] at y2
    have y3 : KT84.CyclicPorts.T i (2*crossings d-i) (sideDart (crossings d) i (p == h)) ∈ w' :=
      y2
    rw [turn_first (show i < 2*crossings d by omega)] at y3
    rw [rf] at y1 ⊢
    rw [decide_eq_true z,(port_same _ _ p h).1,(port_same _ _ p h).2]
    cases hp : p == h
    · rw [hp] at y1 y3
      exact ⟨y1,y3⟩
    · rw [hp] at y1 y3
      exact ⟨y3,y1⟩
  · rw [turn_second hi (by omega)] at y2
    rw [decide_eq_false z,port_first,port_second]
    exact ⟨y1,y2⟩

/-! ## The two strands change their roles -/

def swap2 (N k : Nat) : Nat := if k = N+1 then N+2 else if k = N+2 then N+1 else k

theorem swap2_one (N : Nat) : swap2 N (N+1) = N+2 := by
  unfold swap2
  rw [ite_eq_left rfl]

theorem swap2_two (N : Nat) : swap2 N (N+2) = N+1 := by
  unfold swap2
  rw [ite_eq_right (show ¬N+2 = N+1 by omega),ite_eq_left rfl]

theorem swap2_low {N k : Nat} (h : k ≤ N) : swap2 N k = k := by
  unfold swap2
  rw [ite_eq_right (show ¬k = N+1 by omega),ite_eq_right (show ¬k = N+2 by omega)]

theorem swap2_twice (N k : Nat) : swap2 N (swap2 N k) = k := by
  by_cases h1 : k = N+1
  · rw [h1,swap2_one,swap2_two]
  · by_cases h2 : k = N+2
    · rw [h2,swap2_two,swap2_one]
    · have e : swap2 N k = k := by
        unfold swap2
        rw [ite_eq_right h1,ite_eq_right h2]
      rw [e,e]

theorem swap2_inj {N a b : Nat} (h : swap2 N a = swap2 N b) : a = b := by
  have k := congrArg (swap2 N) h
  rw [swap2_twice,swap2_twice] at k
  exact k

theorem pair_map (f : Nat → Nat) (a b : Nat) (p h k : Bool) :
    (pair a b p h k).map (renamed f) = pair (f a) (f b) p h k := rfl

theorem low_map {N : Nat} {X : Word} (small : ∀ x, x ∈ X → x.name ≤ N) :
    X.map (renamed (swap2 N)) = X := by
  have e : X.map (renamed (swap2 N)) = X.map id := by
    apply List.map_congr_left
    intro x hx
    exact congrArg (fun k => (⟨k,x.over,x.hand⟩ : Visit)) (swap2_low (small x hx))
  rw [e,List.map_id]

/-- The strand that comes first may be called the bent one. -/
theorem roles {A B C : Word} {N : Nat} (p h r : Bool) (sA : ∀ x, x ∈ A → x.name ≤ N)
    (sB : ∀ x, x ∈ B → x.name ≤ N) (sC : ∀ x, x ∈ C → x.name ≤ N) :
    Orbit (A ++ (mates (N+1) (N+2) p h (!h) r ++ (B ++ (pair (N+1) (N+2) p h (!h) ++ C))))
      (A ++ (pair (N+1) (N+2) (!p) (h != r) (!(h != r)) ++
        (B ++ (mates (N+1) (N+2) (!p) (h != r) (!(h != r)) r ++ C)))) := by
  cases r
  · cases p <;> cases h <;> exact Orbit.refl _
  · have k := Orbit.relabel
      (A ++ (pair (N+2) (N+1) (!p) (!h) h ++ (B ++ (pair (N+1) (N+2) p h (!h) ++ C))))
      (swap2 N) (fun u _ v _ e => swap2_inj e)
    rw [List.map_append,List.map_append,List.map_append,List.map_append,pair_map,pair_map,
      swap2_one,swap2_two,low_map sA,low_map sB,low_map sC] at k
    cases p <;> cases h <;> exact k

/-! ## Facing -/

theorem flip_one : ∀ p h r : Bool, (!(((!p) == (h != r)) != r)) = (p == h) := by decide
theorem flip_two : ∀ p h r : Bool, ((!p) == (h != r)) = (!((p == h) != r)) := by decide
theorem must_true : ∀ x r : Bool, (!(x != r)) = x → r = true := by decide

theorem small_names {d : Diagram} (v : Valid d) : ∀ x, x ∈ decode d → x.name ≤ crossings d := by
  intro x hx
  obtain ⟨z,hz,e⟩ := List.mem_map.mp hx
  rw [← e]
  exact (KT84.Inventory.labels v z hz).2

theorem span_of {d : Diagram} (ll : (decode d).length = 2*crossings d) :
    d.visits.length = 2*crossings d := by
  rw [← ll]
  exact (List.length_map _).symm

theorem addII_parts {w A B C : Word} (e : w = A ++ (B ++ C)) (n : Nat) (p h r : Bool) :
    addII w n A.length B.length p h r =
      A ++ (pair (n+1) (n+2) p h (!h) ++ (B ++ (mates (n+1) (n+2) p h (!h) r ++ C))) := by
  unfold addII
  rw [e,List.take_left,List.drop_left,List.take_left,List.drop_left]
  simp only [List.append_assoc]

theorem facing_in {d e : Diagram} (v : Valid d) (pos : 0 < crossings d)
    (size : crossings e = crossings d+2) {A B C : Word} {p h r : Bool}
    (dd : decode d = A ++ (B ++ C)) (ll : (decode d).length = 2*crossings d)
    (lt : A.length+B.length < 2*crossings d)
    (o : Orbit (decode e) (A ++ (pair (crossings d+1) (crossings d+2) p h (!h) ++
      (B ++ (mates (crossings d+1) (crossings d+2) p h (!h) r ++ C)))))
    (bits : ∀ m : Coat, Even d m →
      m A.length (!((p == h) != r)) = m (A.length+B.length) (p == h)) : Facing d e := by
  have sub : A.length+B.length-A.length = B.length := by omega
  have sp := span_of ll
  refine Or.inr ⟨A.length,A.length+B.length,p,h,r,by omega,by omega,?_,?_⟩
  · rw [sub]
    refine ⟨?_,?_⟩
    · rw [addII_parts dd]
      exact o
    · rw [addII_length,ll,size]
      omega
  · intro table ok
    rw [sub]
    exact fits_of v pos lt bits ok

theorem facing {d e : Diagram} (v : Valid d) (size : crossings e = crossings d+2)
    {A B C : Word} {p h r : Bool} (dd : decode d = A ++ (B ++ C))
    (ll : (decode d).length = 2*crossings d)
    (o : Orbit (decode e) (A ++ (pair (crossings d+1) (crossings d+2) p h (!h) ++
      (B ++ (mates (crossings d+1) (crossings d+2) p h (!h) r ++ C)))))
    (bits : ∀ m : Coat, Even d m →
      m A.length (!((p == h) != r)) = m (A.length+B.length) (p == h)) : Facing d e := by
  have tot : A.length+(B.length+C.length) = 2*crossings d := by
    rw [← ll,dd,List.length_append,List.length_append]
  have sp := span_of ll
  by_cases none : crossings d = 0
  · have vis : d.visits = [] := List.eq_nil_of_length_eq_zero (by omega)
    have a0 : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    have b0 : B = [] := List.eq_nil_of_length_eq_zero (by omega)
    have c0 : C = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ev : Even d (fun _ s => s) := by
      constructor
      · intro s
        rfl
      · intro x y hh
        have k := KT84.UndoSwap.port_bound hh
        exact absurd k (by omega)
    have k : (!((p == h) != r)) = (p == h) := bits _ ev
    have rt := must_true _ _ k
    rw [a0,b0,c0,none,rt] at o
    refine Or.inl ⟨vis,p,h,?_,?_⟩
    · have w : addII [] 0 0 0 p h true = [] ++ (pair (0+1) (0+2) p h (!h) ++
          ([] ++ (mates (0+1) (0+2) p h (!h) true ++ []))) := addII_parts (A := []) (B := [])
        (C := []) (w := []) rfl 0 p h true
      rw [w]
      exact o
    · rw [addII_length,size,none] <;> rfl
  have pos : 0 < crossings d := by omega
  by_cases lt : A.length+B.length < 2*crossings d
  · exact facing_in v pos size dd ll lt o bits
  have c0 : C = [] := List.eq_nil_of_length_eq_zero (by omega)
  have full : A.length+B.length = 2*crossings d := by omega
  rw [c0] at dd o
  by_cases empty : B.length = 0
  · have b0 : B = [] := List.eq_nil_of_length_eq_zero empty
    rw [b0] at dd o
    have dd' : decode d = [] ++ ([] ++ A) :=
      dd.trans (by simp only [List.append_nil,List.nil_append])
    have o1 := o.chain (Orbit.cut _ _)
    refine facing_in (A := []) (B := []) (C := A) (p := p) (h := h) (r := r)
      v pos size dd' ll ?_ ?_ ?_
    · show 0+0 < 2*crossings d
      omega
    · simpa only [List.append_nil,List.nil_append,List.append_assoc] using o1
    · intro m ev
      have k := bits m ev
      rw [full,show A.length = 2*crossings d by omega] at k
      exact (ev.wrap _).symm.trans (k.trans (ev.wrap _))
  · have dd' : decode d = [] ++ (A ++ B) :=
      dd.trans (by simp only [List.append_nil,List.nil_append])
    have inside : ∀ x, x ∈ A ++ B → x.name ≤ crossings d := by
      intro x hx
      refine small_names v x ?_
      rw [dd',List.nil_append]
      exact hx
    have shape : A ++ (pair (crossings d+1) (crossings d+2) p h (!h) ++
        (B ++ (mates (crossings d+1) (crossings d+2) p h (!h) r ++ []))) =
        (A ++ (pair (crossings d+1) (crossings d+2) p h (!h) ++ B)) ++
          mates (crossings d+1) (crossings d+2) p h (!h) r := by
      simp only [List.append_nil,List.append_assoc]
    rw [shape] at o
    have o1 := o.chain (Orbit.cut _ _)
    have turn := roles (A := []) (B := A) (C := B) (N := crossings d) p h r
      (fun x hx => absurd hx List.not_mem_nil)
      (fun x hx => inside x (List.mem_append_left _ hx))
      (fun x hx => inside x (List.mem_append_right _ hx))
    simp only [List.nil_append] at turn
    refine facing_in (A := []) (B := A) (C := B) (p := !p) (h := h != r) (r := r)
      v pos size dd' ll ?_ ?_ ?_
    · show 0+A.length < 2*crossings d
      omega
    · simp only [List.nil_append]
      exact o1.chain turn
    · intro m ev
      have k := bits m ev
      rw [full] at k
      show m 0 (!(((!p) == (h != r)) != r)) = m (0+A.length) ((!p) == (h != r))
      rw [flip_one,flip_two,Nat.zero_add]
      exact (k.trans (ev.wrap _)).symm

/-! ## TwoFace -/

theorem placed (paint : Paint) {P Q : Knot} {d e : Diagram} (gp : Generic P) (gq : Generic Q)
    (two : Two P Q) (rd : Reads P d) (v : Valid d) (re : Reads Q e) :
    ∃ (A B C : Word) (p h r : Bool), decode d = A ++ (B ++ C) ∧
      (decode d).length = 2*crossings d ∧
      Orbit (decode e) (A ++ (pair (crossings d+1) (crossings d+2) p h (!h) ++
        (B ++ (mates (crossings d+1) (crossings d+2) p h (!h) r ++ C)))) ∧
      ∀ m : Coat, Even d m →
        m A.length (!((p == h) != r)) = m (A.length+B.length) (p == h) := by
  obtain ⟨i,c,f,b,touch,apart,cl,cr,side⟩ := two
  have free := bare touch apart
  have site := b.site
  obtain ⟨hf,nf,_⟩ := (touch f).mpr rfl
  obtain ⟨m1,m2⟩ := edge_moved b hf nf
  have q0 : vert Q i = vert P i := bend_low b (Nat.le_refl i)
  have q1 : vert Q (i+1) = c := bend_mid b
  have q2 : vert Q (i+1+1) = vert P (i+1) := bend_high b (Nat.lt_succ_self i) site
  obtain ⟨_,_,⟨s,t,x,y,ps,pt,px,py,hl⟩,_⟩ := crosses_symm cl
  obtain ⟨_,_,⟨s',t',x',y',ps',pt',px',py',hr⟩,_⟩ := crosses_symm cr
  have el : mix s t (vert P f) (vert P (f+1)) = mix x y (vert P i) c := by
    have k : mix s t (vert Q (moved i f)) (vert Q (moved i f+1)) =
        mix x y (vert Q i) (vert Q (i+1)) := hl
    rw [m1,m2,q0,q1] at k
    exact k
  have er : mix s' t' (vert P f) (vert P (f+1)) = mix x' y' c (vert P (i+1)) := by
    have k : mix s' t' (vert Q (moved i f)) (vert Q (moved i f+1)) =
        mix x' y' (vert Q (i+1)) (vert Q (i+1+1)) := hr
    rw [m1,m2,q1,q2] at k
    exact k
  obtain ⟨A0,T,z,pA,pT,st⟩ := seated gp (show i < P.length by omega) b.wide touch free
    ps pt px py px' py' el er
  obtain ⟨ne,s1,s2⟩ := lens_signs b.wide ps px py px' py' pT pA el er
  obtain ⟨A,B,C,p,h,dd,ll,ph,ways⟩ := lens_word (T := T) (A0 := A0) gp gq b touch apart cl cr
    side rd re ps ps' hl hr ne
  have hd : d2 Q i (moved i f) = det (vert P i) c (vert P (f+1)) := by
    unfold d2
    rw [q0,q1,m2]
  rw [hd] at ph
  rw [← ph] at s1 s2
  obtain ⟨r,er'⟩ : ∃ r, decide (t'*s < t*s') = r := ⟨_,rfl⟩
  rw [er'] at s2 ways
  have u1 : decide (0 < det (vert P f) (vert P (f+1)) (spot P i A0 1)) = (p == h) := s1
  have u2 : decide (0 < det (vert P i) (vert P (i+1)) (spot P f (T*s+s') (T*t+t'))) =
      (!((p == h) != r)) := s2
  have bits : ∀ m : Coat, Even d m → m (place P i A0 1) (!((p == h) != r)) =
      m (place P f (T*s+s') (T*t+t')) (p == h) := by
    intro m ev
    have k := same_bit paint gp st rd ev
    rw [u1,u2] at k
    exact k
  have small := small_names v
  rw [dd] at small
  rcases ways with ⟨k1,k2,o⟩ | ⟨k1,k2,o⟩
  · refine ⟨A,B,C,p,h,r,dd,ll,o,?_⟩
    intro m ev
    rw [k2,k1]
    exact bits m ev
  · have turn := roles (A := A) (B := B) (C := C) (N := crossings d) p h r
      (fun x hx => small x (List.mem_append_left _ hx))
      (fun x hx => small x (List.mem_append_right _ (List.mem_append_left _ hx)))
      (fun x hx => small x (List.mem_append_right _ (List.mem_append_right _ hx)))
    refine ⟨A,B,C,!p,h != r,r,dd,ll,o.chain turn,?_⟩
    intro m ev
    rw [flip_one,flip_two,k2,k1]
    exact (bits m ev).symm

/-- The facing sides of a move II lie on one face, if Paint holds. -/
theorem two_face (paint : Paint) : TwoFace := by
  intro P Q d e gp gq two rd v re
  obtain ⟨A,B,C,p,h,r,dd,ll,o,bits⟩ := placed paint gp gq two rd v re
  exact facing v (two_lens P Q d e gp gq two rd re).2 dd ll o bits

#print axioms glued
#print axioms fits_of
#print axioms facing
#print axioms two_face
end KT84.FaceII
