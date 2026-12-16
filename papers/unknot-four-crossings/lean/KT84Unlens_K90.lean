import KT84Shrink_K89
import KT84Unloop_K84

/- KT03 R20 K90. Removing the two crossings of a move II keeps the sphere
   check. The old darts that remain follow the old successor with the two
   ports u and v exchanged. Exchanging them back changes the number of
   faces by one, and the Euler bound leaves only one possibility.
   No polygon file is imported. -/
namespace KT84.Unlens
open H7.Raw H7.Raw.Local KT84.Surface
open KT84.Swap KT84.Shrink
open KT84.Peel (labelsOK)
open KT84.FixedInsert (two)
open KT84.LocalInventory (Occurs append_hits zero_hits)
open KamuiKnot.Sphere (faceNext)
open KamuiKnot.Sphere.LabelRotation (R Register remap)
open KT84.Ports19 (next spin u v exch follow stops lensA lensB ports)
open KT84.Register25 (tiny tiny_ok chart arrow)
open KT84.Map23 (shift fresh T JF B L endpoint shift_inj fresh_inj)
open KT84.Ports (adjacent)
open KT84.CutMark (cut)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

/-! ## The incidence of the smaller record -/

theorem tiny_occ (p h r : Bool) : Occurs (tiny p h r) := by
  have lab := KamuiKnot.Sphere.Inventory.certified (tiny_ok p h r)
  exact ⟨lab,fun a ha s => KamuiKnot.Sphere.LabelRotation.inventory (tiny_ok p h r)
    (lab a ha).1 (lab a ha).2 s⟩

theorem new_label (N : Nat) (p h r : Bool) :
    ∀ x ∈ (tiny p h r).visits.map (remap (fun k => N+k)), N < x.label := by
  intro x hx
  obtain ⟨t,ht,e⟩ := List.mem_map.mp hx
  have k := (KamuiKnot.Sphere.Inventory.certified (tiny_ok p h r) t ht).1
  rw [← e]
  show N < N+t.label
  omega

theorem inner {d : Diagram} {g : Nat} {p h r : Bool}
    (occ : Occurs (KT84.Splice27.add (diagram d) g p h r)) (lab : labelsOK d) :
    Occurs (diagram d) := by
  have card : (diagram d).cw.length = crossings d := by simp [diagram,crossings]
  have bound' : ∀ z ∈ (diagram d).visits, 0 < z.label ∧ z.label ≤ (diagram d).cw.length := by
    intro z hz
    rw [card]
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact lab y hy
  refine ⟨bound',?_⟩
  intro z hz s
  let a := (tiny p h r).visits.map (remap (fun k => (diagram d).cw.length+k))
  have whole := List.take_append_drop g (diagram d).visits
  have big : z ∈ (KT84.Splice27.add (diagram d) g p h r).visits := by
    show z ∈ a.take 2 ++ ((diagram d).visits.take g ++ (a.drop 2 ++ (diagram d).visits.drop g))
    rw [← whole] at hz
    rcases List.mem_append.mp hz with k | k
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl k)))
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr
        (List.mem_append.mpr (Or.inr k)))))
  have one := occ.once z big s
  change segOccurrences (segVisitMatches z.label s)
    (a.take 2 ++ ((diagram d).visits.take g ++ (a.drop 2 ++ (diagram d).visits.drop g))) = 1 at one
  rw [append_hits,append_hits,append_hits] at one
  have miss : ∀ x ∈ a, segVisitMatches z.label s x = false := by
    intro x hx
    have k := new_label (diagram d).cw.length p h r x hx
    have l := (bound' z hz).2
    have ne : x.label ≠ z.label := by omega
    simp [segVisitMatches,ne]
  have n1 := zero_hits (f := segVisitMatches z.label s) (w := a.take 2)
    (fun x hx => miss x (List.mem_of_mem_take hx))
  have n2 := zero_hits (f := segVisitMatches z.label s) (w := a.drop 2)
    (fun x hx => miss x (List.mem_of_mem_drop hx))
  have sum := append_hits (segVisitMatches z.label s) ((diagram d).visits.take g)
    ((diagram d).visits.drop g)
  rw [whole] at sum
  omega

/-! ## The sixteen port charts -/

def land (p h r s : Bool) (i : Nat) : Nat := follow (next p h r s) (stops p h r s) 10 i

theorem flow : ∀ p h r s : Bool, ∀ i : Fin 8,
    (next p h r s (4+i.val) < 4 ∧ land p h r s (4+i.val) = next p h r s (4+i.val)) ∨
    (4 ≤ next p h r s (4+i.val) ∧ next p h r s (4+i.val) < 12 ∧
      (land p h r s (4+i.val) = land p h r s (next p h r s (4+i.val)) ∨
        (4 ≤ land p h r s (4+i.val) ∧ 4 ≤ land p h r s (next p h r s (4+i.val))))) := by
  decide +kernel

theorem entry : ∀ p h r s : Bool, ∀ i : Fin 4, i.val < ports s →
    exch (u p h r s) (v p h r s) i.val < 4 ∧
    ((next p h r s i.val < 4 ∧ next p h r s i.val = exch (u p h r s) (v p h r s) i.val) ∨
    (4 ≤ next p h r s i.val ∧ next p h r s i.val < 12 ∧
      land p h r s (next p h r s i.val) = exch (u p h r s) (v p h r s) i.val)) := by
  decide +kernel

theorem sunk : ∀ p h r s : Bool, ∀ i : Fin 8, land p h r s (4+i.val) < 12 ∧
    (land p h r s (4+i.val) < 4 ∨ land p h r s (4+i.val) ∈ stops p h r s) := by
  decide +kernel

theorem lens : ∀ p h r s : Bool, next p h r s (lensA p h r) = lensB p h ∧
    next p h r s (lensB p h) = lensA p h r ∧ 4 ≤ lensA p h r ∧ lensA p h r < 12 ∧
    4 ≤ lensB p h ∧ lensB p h < 12 := by
  decide +kernel

def lone (p h : Bool) : Nat := if p == h then 7 else 8

theorem loner : ∀ p h : Bool, next p h true true (lone p h) = lone p h ∧
    stops p h true true = [lensA p h true,lone p h] ∧ lensA p h true ≠ lone p h ∧
    4 ≤ lone p h ∧ lone p h < 12 := by
  decide +kernel

theorem single : ∀ p h r s : Bool, (s && r) = false → stops p h r s = [lensA p h r] := by
  decide +kernel

theorem sides : ∀ p h r s : Bool, u p h r s < ports s ∧ v p h r s < ports s ∧
    ((s && r) = false → u p h r s ≠ v p h r s) ∧
    ((s && r) = true → u p h r s = v p h r s) := by
  decide +kernel

/-! ## Coordinates -/

variable {n g : Nat}

theorem B0 (n g : Nat) : B n g 0 = 2*n-1 := rfl
theorem B1 (n g : Nat) : B n g 1 = 0 := rfl
theorem B2 (n g : Nat) : B n g 2 = 2*g-1 := rfl
theorem B3 (n g : Nat) : B n g 3 = 2*g := rfl

theorem ports_four {i : Nat} {s : Bool} (h : i < ports s) : i < 4 := by
  unfold ports at h
  split at h <;> omega

theorem port_inj (gn : g < n) {i j : Nat} (hi : i < ports (decide (g=0)))
    (hj : j < ports (decide (g=0))) (e : B n g i = B n g j) : i = j := by
  have i4 := ports_four hi
  have j4 := ports_four hj
  have ci : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have cj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  by_cases z : g = 0
  · have i2 : i < 2 := by simpa [ports,z] using hi
    have j2 : j < 2 := by simpa [ports,z] using hj
    rcases ci with a | a | a | a <;> rcases cj with b | b | b | b <;> rw [a,b] at e ⊢ <;>
      (try simp only [B0,B1,B2,B3] at e) <;> omega
  · rcases ci with a | a | a | a <;> rcases cj with b | b | b | b <;> rw [a,b] at e ⊢ <;>
      (try simp only [B0,B1,B2,B3] at e) <;> omega

theorem L_new (n g : Nat) (i : Nat) : L n g (4+i) = if i < 4 then i else i+2*g := by
  unfold L
  rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,KT84.Map23.inner]

theorem L_old (n g : Nat) {i : Nat} (h : i < 4) : L n g i = T g (B n g i) := by
  unfold L
  exact ite_eq_left h

theorem L_lt {i : Nat} (gn : g < n) (lo : 4 ≤ i) (hi : i < 12) : L n g i < 2*(n+4) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = 4+j := ⟨i-4,by omega⟩
  rw [L_new]
  split <;> omega

theorem L_inj {i j : Nat} (li : 4 ≤ i) (lj : 4 ≤ j) (e : L n g i = L n g j) : i = j := by
  obtain ⟨a,rfl⟩ : ∃ a, i = 4+a := ⟨i-4,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, j = 4+b := ⟨j-4,by omega⟩
  rw [L_new,L_new] at e
  split at e <;> split at e <;> omega

/-- The old darts in the larger record. -/
def K (g x : Nat) : Bool := decide ((4 ≤ x ∧ x < 2*g+4) ∨ 2*g+8 ≤ x)
def S (g x : Nat) : Nat := if x < 2*g+4 then x-4 else x-8
def ix (g x : Nat) : Nat := if x < 4 then x else x-2*g

theorem K_T (g a : Nat) : K g (T g a) = true := by
  rw [KT84.Map23.old]
  unfold K
  apply decide_eq_true
  split <;> omega

theorem K_L {i : Nat} (lo : 4 ≤ i) (hi : i < 12) : K g (L n g i) = false := by
  obtain ⟨j,rfl⟩ : ∃ j, i = 4+j := ⟨i-4,by omega⟩
  rw [L_new]
  unfold K
  apply decide_eq_false
  split <;> omega

theorem ix_L {i : Nat} (hi : i < 8) : ix g (L n g (4+i)) = i := by
  rw [L_new]
  unfold ix
  by_cases h : i < 4
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h]
    split <;> omega

theorem new_dart {x : Nat} (k : K g x = false) : ix g x < 8 ∧ x = L n g (4+ix g x) := by
  have h : ¬((4 ≤ x ∧ x < 2*g+4) ∨ 2*g+8 ≤ x) := of_decide_eq_false k
  rw [L_new]
  unfold ix
  by_cases a : x < 4
  · rw [ite_eq_left a,ite_eq_left a]
    exact ⟨by omega,rfl⟩
  · rw [ite_eq_right a,ite_eq_right (by omega)]
    exact ⟨by omega,by omega⟩

theorem S_T (x a : Nat) (k : K g x = true) : S g x = a ↔ x = T g a := by
  have h : (4 ≤ x ∧ x < 2*g+4) ∨ 2*g+8 ≤ x := of_decide_eq_true k
  rw [KT84.Map23.old]
  unfold S
  split <;> split <;> omega

theorem T_lim (gn : g < n) (a : Nat) : T g a < 2*(n+4) ↔ a < 2*n := by
  rw [KT84.Map23.old]
  split <;> omega

/-! ## The wiring, without a check of the smaller record -/

structure Wired (F f : Nat → Option Nat) (n g : Nat) (p h r : Bool) : Prop where
  ordinary : ∀ x, x < 2*n → (∀ j, j < ports (decide (g=0)) → x ≠ B n g j) →
    f (T g x) = (F x).map (T g)
  wire : ∀ i, i < 12 → (i < ports (decide (g=0)) ∨ 4 ≤ i) →
    f (L n g i) = if next p h r (decide (g=0)) i < 4
      then (F (B n g (next p h r (decide (g=0)) i))).map (T g)
      else some (L n g (next p h r (decide (g=0)) i))

theorem wired {D E : KamuiKnot.Sphere.Diagram} {p h r : Bool} (oD : Occurs D) (oE : Occurs E)
    (lengthD : D.visits.length = n) (lengthE : E.visits.length = n+4) (gn : g < n)
    (reg : Register D E (shift g) id)
    (small : Register (tiny p h r) E (fresh g) (fun i => D.cw.length+i)) :
    Wired (faceNext D) (faceNext E) n g p h r := by
  have base (i : Nat) (hi : i < 2*n) :
      R E (T g (adjacent (2*n) i)) = (faceNext D i).map (T g) := by
    rw [arrow D (by omega),lengthD]
    exact KT84.LocalRotation.conjugate oD oE (shift_inj g) reg
      (by rw [lengthD]; exact KT84.Wiring26.adj_lt hi)
  constructor
  · intro x hx away
    have ub : T g x < 2*E.visits.length := by
      rw [lengthE]
      exact (T_lim gn x).mpr hx
    rw [arrow E ub,lengthE,KT84.Map23.ordinary gn hx (fun j hj => away j hj)]
    exact base x hx
  · intro i hi act
    have m := KT84.Map23.edge gn hi act
    have k := KT84.Map23.step p h r (decide (g=0)) ⟨i,hi⟩ act
    dsimp only at k m
    rw [arrow E (by rw [lengthE]; exact m.1),lengthE,m.2]
    rcases k with ⟨bound',eq⟩ | ⟨lb,ub,eq,lb',ub'⟩
    · have cap : endpoint (decide (g=0)) i < 4 := ports_four bound'
      rw [eq,ite_eq_left cap,ite_eq_left cap]
      exact base _ (KT84.Wiring26.port_lt gn bound')
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      let a := endpoint (decide (g=0)) i - 4
      have lim : a < 8 := by
        dsimp only [a]
        omega
      have z := KT84.LocalRotation.conjugate (tiny_occ p h r) oE (fresh_inj g) small
        (p := a) (by simpa [tiny] using lim)
      have c : R (tiny p h r) a = some (spin p h r a - 4) := chart p h r ⟨a,lim⟩
      rw [c] at z
      unfold L
      rw [ite_eq_right (Nat.not_lt.mpr lb'),eq]
      exact z

/-! ## The first old dart on the way -/

def out (F : Nat → Option Nat) (n g : Nat) (p h r : Bool) (i : Nat) : Option Nat :=
  if land p h r (decide (g=0)) i < 4
    then (F (B n g (land p h r (decide (g=0)) i))).map (T g) else none

def go (F : Nat → Option Nat) (n g : Nat) (p h r : Bool) (x : Nat) : Option Nat :=
  if K g x = true then some x else out F n g p h r (4+ix g x)

theorem go_old {F : Nat → Option Nat} {p h r : Bool} {x : Nat} (k : K g x = true) :
    go F n g p h r x = some x := by
  unfold go
  exact ite_eq_left k

theorem go_new {F : Nat → Option Nat} {p h r : Bool} {i : Nat} (lo : 4 ≤ i) (hi : i < 12) :
    go F n g p h r (L n g i) = out F n g p h r i := by
  obtain ⟨j,rfl⟩ : ∃ j, i = 4+j := ⟨i-4,by omega⟩
  unfold go
  rw [K_L lo hi,ix_L (by omega)] <;> simp

theorem mapped {o : Option Nat} {f : Nat → Nat} {y : Nat} (h : o.map f = some y) :
    ∃ w, o = some w ∧ f w = y := by
  cases o with
  | none => simp at h
  | some w => exact ⟨w,rfl,Option.some.inj h⟩

theorem trade_port {F : Nat → Option Nat} (gn : g < n) (p h r : Bool) {i : Nat}
    (hi : i < ports (decide (g=0))) :
    trade F (B n g (u p h r (decide (g=0)))) (B n g (v p h r (decide (g=0)))) (B n g i) =
      F (B n g (exch (u p h r (decide (g=0))) (v p h r (decide (g=0))) i)) := by
  obtain ⟨hu,hv,_,_⟩ := sides p h r (decide (g=0))
  unfold exch
  by_cases a : i = u p h r (decide (g=0))
  · rw [ite_eq_left a,a,trade_a]
  · by_cases b : i = v p h r (decide (g=0))
    · have ne : B n g (u p h r (decide (g=0))) ≠ B n g (v p h r (decide (g=0))) :=
        fun e => a (b.trans (port_inj gn hu hv e).symm)
      rw [ite_eq_right a,ite_eq_left b,b,trade_b F ne]
    · rw [ite_eq_right a,ite_eq_right b]
      exact trade_o F (fun e => a (port_inj gn hi hu e)) (fun e => b (port_inj gn hi hv e))

/-- The table without the eight new darts. -/
theorem removed {F f : Nat → Option Nat} {p h r : Bool} (gn : g < n)
    (W : Wired F f n g p h r) {t : List (List Nat)} (P : Part f (2*(n+4)) t) :
    Part (trade F (B n g (u p h r (decide (g=0)))) (B n g (v p h r (decide (g=0)))))
      (2*n) (rest (K g) (S g) t) := by
  refine shrink (go := go F n g p h r) (T := T g) P (fun x _ k => go_old k) ?_ ?_
    (fun x a k => S_T x a k) (K_T g) (T_lim gn)
  · intro x _ k y e
    obtain ⟨i8,ex⟩ := new_dart (n := n) k
    have wire := W.wire (4+ix g x) (by omega) (Or.inr (by omega))
    rw [← ex,e] at wire
    have left : go F n g p h r x = out F n g p h r (4+ix g x) := by
      unfold go
      rw [k] <;> simp
    rw [left]
    rcases flow p h r (decide (g=0)) ⟨ix g x,i8⟩ with ⟨a,b⟩ | ⟨a,a',b⟩
    · dsimp only at a b
      rw [ite_eq_left a] at wire
      obtain ⟨w,_,ey⟩ := mapped wire.symm
      have ky : K g y = true := ey ▸ K_T g w
      rw [go_old ky,wire]
      unfold out
      rw [b,ite_eq_left a]
    · dsimp only at a a' b
      rw [ite_eq_right (by omega)] at wire
      have ey := Option.some.inj wire
      rw [ey,go_new a a']
      unfold out
      rcases b with b | ⟨b,b'⟩
      · rw [b]
      · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · intro x cx k y e z hz
    obtain ⟨a,ha⟩ : ∃ a, S g x = a := ⟨_,rfl⟩
    have ex := (S_T x a k).mp ha
    have cap : a < 2*n := (T_lim gn a).mp (ex ▸ cx)
    have finish : ∀ w, z = T g w → S g z = w := fun w ew => (S_T z w (ew ▸ K_T g w)).mpr ew
    rw [ha]
    rw [ex] at e
    by_cases at_port : ∃ i, i < ports (decide (g=0)) ∧ a = B n g i
    · obtain ⟨i,hi,ea⟩ := at_port
      have i4 := ports_four hi
      have wire := W.wire i (by omega) (Or.inl hi)
      rw [L_old n g i4,← ea,e] at wire
      rw [ea,trade_port gn p h r hi]
      obtain ⟨e4,q⟩ := entry p h r (decide (g=0)) ⟨i,i4⟩ hi
      dsimp only at e4 q
      rcases q with ⟨q,q'⟩ | ⟨q,q',l⟩
      · rw [ite_eq_left q,q'] at wire
        obtain ⟨w,fw,ey⟩ := mapped wire.symm
        rw [← ey,go_old (K_T g w)] at hz
        rw [fw,finish w (Option.some.inj hz).symm]
      · rw [ite_eq_right (by omega)] at wire
        rw [Option.some.inj wire,go_new q q'] at hz
        unfold out at hz
        rw [l,ite_eq_left e4] at hz
        obtain ⟨w,fw,ez⟩ := mapped hz
        rw [fw,finish w ez.symm]
    · have far : ∀ j, j < ports (decide (g=0)) → a ≠ B n g j :=
        fun j hj i => at_port ⟨j,hj,i⟩
      have wire := W.ordinary a cap far
      rw [e] at wire
      obtain ⟨w,fw,ey⟩ := mapped wire.symm
      rw [← ey,go_old (K_T g w)] at hz
      obtain ⟨hu,hv,_,_⟩ := sides p h r (decide (g=0))
      rw [trade_o F (far _ hu) (far _ hv),fw,finish w (Option.some.inj hz).symm]

/-! ## The faces that disappear -/

theorem sink {F f : Nat → Option Nat} {p h r : Bool} (W : Wired F f n g p h r)
    {w : List Nat} (l : Loop f w) (none' : ∀ x, x ∈ w → K g x = false) (st : List Nat)
    (m : Nat) : ∀ i, 4 ≤ i → i < 12 → L n g i ∈ w →
      follow (next p h r (decide (g=0))) st m i < 12 →
      4 ≤ follow (next p h r (decide (g=0))) st m i ∧
        L n g (follow (next p h r (decide (g=0))) st m i) ∈ w := by
  induction m with
  | zero =>
    intro i _ _ _ bad
    have e : follow (next p h r (decide (g=0))) st 0 i = 100 := rfl
    rw [e] at bad
    omega
  | succ m ih =>
    intro i lo hi mem cap
    obtain ⟨q,e,hq⟩ := loop_next l mem
    rw [W.wire i hi (Or.inr lo)] at e
    obtain ⟨j,ej⟩ : ∃ j, next p h r (decide (g=0)) i = j := ⟨_,rfl⟩
    have unroll : follow (next p h r (decide (g=0))) st (m+1) i =
        if j < 4 ∨ j ∈ st then j else follow (next p h r (decide (g=0))) st m j := by
      rw [← ej] <;> rfl
    rw [ej] at e
    by_cases low : j < 4
    · rw [ite_eq_left low] at e
      obtain ⟨y,_,ey⟩ := mapped e
      have k := none' q hq
      rw [← ey,K_T g y] at k
      cases k
    · rw [ite_eq_right low] at e
      have jm : L n g j ∈ w := by
        rw [Option.some.inj e]
        exact hq
      have j12 : j < 12 := by
        obtain ⟨c,rfl⟩ : ∃ c, i = 4+c := ⟨i-4,by omega⟩
        rcases flow p h r (decide (g=0)) ⟨c,by omega⟩ with ⟨a,_⟩ | ⟨_,a,_⟩
        · dsimp only at a
          omega
        · dsimp only at a
          omega
      rw [unroll] at cap ⊢
      by_cases halt : j < 4 ∨ j ∈ st
      · rw [ite_eq_left halt]
        exact ⟨by omega,jm⟩
      · rw [ite_eq_right halt] at cap ⊢
        exact ih j (by omega) j12 jm cap

theorem filter_once (q : List Nat → Bool) (x : Nat) (t : List (List Nat)) :
    (t.filter q).flatten.count x ≤ t.flatten.count x := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons w t ih =>
    cases k : q w with
    | true =>
      rw [List.filter_cons_of_pos k,List.flatten_cons,List.flatten_cons,List.count_append,
        List.count_append]
      omega
    | false =>
      rw [List.filter_cons_of_neg (by simp [k]),List.flatten_cons,List.count_append]
      omega

/-- A closed set of new darts gives a face that disappears. -/
theorem gone {F f : Nat → Option Nat} {p h r : Bool} (gn : g < n) (W : Wired F f n g p h r)
    {t : List (List Nat)} (P : Part f (2*(n+4)) t) {a b : Nat}
    (la : 4 ≤ a) (ha : a < 12) (lb : 4 ≤ b) (hb : b < 12)
    (ab : next p h r (decide (g=0)) a = b) (ba : next p h r (decide (g=0)) b = a) :
    ∃ w, w ∈ t.filter (fun w => !keeps (K g) w) ∧ L n g a ∈ w ∧
      ∀ x, x ∈ w → x = L n g a ∨ x = L n g b := by
  obtain ⟨w,hw,aw⟩ := part_cover P (L_lt (g := g) gn la ha)
  have fa : f (L n g a) = some (L n g b) := by
    rw [W.wire a ha (Or.inr la),ab,ite_eq_right (by omega)]
  have fb : f (L n g b) = some (L n g a) := by
    rw [W.wire b hb (Or.inr lb),ba,ite_eq_right (by omega)]
  have closed : ∀ x, (x = L n g a ∨ x = L n g b) → ∀ q, f x = some q →
      (q = L n g a ∨ q = L n g b) := by
    intro x hx q e
    rcases hx with i | i
    · rw [i,fa] at e
      exact Or.inr (Option.some.inj e).symm
    · rw [i,fb] at e
      exact Or.inl (Option.some.inj e).symm
  have all := loop_in (S := fun x => x = L n g a ∨ x = L n g b) closed (P.loops w hw) aw
    (Or.inl rfl)
  refine ⟨w,List.mem_filter.mpr ⟨hw,?_⟩,aw,all⟩
  have none' : keeps (K g) w = false := by
    cases k : keeps (K g) w with
    | false => rfl
    | true =>
      obtain ⟨x,hx,kx⟩ := List.any_eq_true.mp k
      rcases all x hx with i | i
      · rw [i,K_L la ha] at kx
        cases kx
      · rw [i,K_L lb hb] at kx
        cases kx
  show (!keeps (K g) w) = true
  rw [none'] <;> rfl

theorem lost {F f : Nat → Option Nat} {p h r : Bool} (gn : g < n) (W : Wired F f n g p h r)
    {t : List (List Nat)} (P : Part f (2*(n+4)) t) :
    (t.filter (fun w => !keeps (K g) w)).length = (stops p h r (decide (g=0))).length := by
  have up := budget (t.filter (fun w => !keeps (K g) w))
    ((stops p h r (decide (g=0))).map (L n g))
    (fun x => Nat.le_trans (filter_once _ x t) (part_le P x)) (by
      intro w hw
      obtain ⟨wt,nk⟩ := List.mem_filter.mp hw
      have none' : ∀ x, x ∈ w → K g x = false := by
        intro x hx
        cases k : K g x with
        | false => rfl
        | true =>
          have yes : keeps (K g) w = true := List.any_eq_true.mpr ⟨x,hx,k⟩
          have nk' : (!keeps (K g) w) = true := nk
          rw [yes] at nk'
          cases nk'
      obtain ⟨a,l,e,_⟩ := P.loops w wt
      have aw : a ∈ w := by
        rw [e]
        exact List.mem_cons.mpr (Or.inl rfl)
      obtain ⟨i8,ex⟩ := new_dart (n := n) (none' a aw)
      obtain ⟨cap,ends⟩ := sunk p h r (decide (g=0)) ⟨ix g a,i8⟩
      dsimp only at cap ends
      obtain ⟨lo,mem⟩ := sink W (P.loops w wt) none' (stops p h r (decide (g=0))) 10
        (4+ix g a) (by omega) (by omega) (by rw [← ex]; exact aw) cap
      refine ⟨_,mem,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
      rcases ends with k | k
      · exfalso
        have lo' : 4 ≤ land p h r (decide (g=0)) (4+ix g a) := lo
        omega
      · exact k)
  rw [List.length_map] at up
  obtain ⟨n1,n2,a4,a12,b4,b12⟩ := lens p h r (decide (g=0))
  obtain ⟨w,hw,aw,_⟩ := gone gn W P a4 a12 b4 b12 n1 n2
  have one := List.length_pos_of_mem hw
  cases k : (decide (g=0) && r) with
  | false =>
    have st := single p h r _ k
    rw [st] at up ⊢
    simp only [List.length_cons,List.length_nil] at up ⊢
    omega
  | true =>
    have kk := k
    simp only [Bool.and_eq_true] at kk
    obtain ⟨k1,k2⟩ := kk
    obtain ⟨m1,st,ne,m4,m12⟩ := loner p h
    have m1' : next p h r (decide (g=0)) (lone p h) = lone p h := by
      rw [k1,k2]
      exact m1
    have st' : stops p h r (decide (g=0)) = [lensA p h true,lone p h] := by
      rw [k1,k2]
      exact st
    obtain ⟨z,hz,_,same'⟩ := gone gn W P m4 m12 m4 m12 m1' m1'
    have wz : w ≠ z := by
      intro e
      rw [e] at aw
      have i : L n g (lensA p h r) = L n g (lone p h) := by
        rcases same' _ aw with i | i <;> exact i
      have j := L_inj a4 m4 i
      rw [k2] at j
      exact ne j
    have nd : [w,z].Nodup := by simp [wz]
    have two' := nodup_le nd (t.filter (fun w => !keeps (K g) w)) (by
      intro x hx
      rcases List.mem_cons.mp hx with e | hx
      · rw [e]
        exact hw
      · rcases List.mem_cons.mp hx with e | hx
        · rw [e]
          exact hz
        · cases hx)
    rw [st'] at up ⊢
    simp only [List.length_cons,List.length_nil] at up two' ⊢
    omega

/-! ## The removal -/

theorem trade_same (F : Nat → Option Nat) (a x : Nat) : F x = trade F a a x := by
  by_cases e : x = a
  · rw [e,trade_a]
  · rw [trade_o F e e]

theorem trade_twice (F : Nat → Option Nat) {a b : Nat} (ne : a ≠ b) (x : Nat) :
    F x = trade (trade F a b) a b x := by
  by_cases e : x = a
  · rw [e,trade_a,trade_b F ne]
  · by_cases i : x = b
    · rw [i,trade_b _ ne,trade_a]
    · rw [trade_o _ e i,trade_o F e i]

theorem low_valid {d : Diagram} {g : Nat} {p h r : Bool} (signs : validSigns d = true)
    (lab : labelsOK d) (short : g < d.visits.length) (val : Valid (two d 0 g p h r)) :
    Valid d := by
  have oE := KT84.LocalInventory.of_valid val
  have span := KT84.StoredFold.span val (by simp [two,crossings])
  have cardE : crossings (two d 0 g p h r) = crossings d+2 := by simp [two,crossings]
  rw [KT84.InsertFace.geometry] at oE
  obtain ⟨_,t,ok⟩ := val
  rw [KT84.InsertFace.geometry] at ok
  have card : (diagram d).cw.length = crossings d := by simp [diagram,crossings]
  have long : (diagram d).visits.length = d.visits.length := by simp [diagram]
  have highC : (KT84.Splice27.add (diagram d) g p h r).cw.length =
      (diagram d).cw.length+2 := by simp [KT84.Splice27.add]
  have short' : g < (diagram d).visits.length := by omega
  have highV : (KT84.Splice27.add (diagram d) g p h r).visits.length =
      (diagram d).visits.length+4 := by
    simp [KT84.Splice27.add,tiny]
    omega
  have sameV : (two d 0 g p h r).visits.length =
      (KT84.Splice27.add (diagram d) g p h r).visits.length := by
    rw [← KT84.InsertFace.geometry]
    simp [diagram]
  have size : (diagram d).visits.length = 2*(diagram d).cw.length := by omega
  have pos : 0 < (diagram d).cw.length := by omega
  have oD := inner oE lab
  obtain ⟨P,num⟩ := to_part (by omega) ok
  have range : 4*(KT84.Splice27.add (diagram d) g p h r).cw.length =
      2*((diagram d).visits.length+4) := by omega
  rw [range] at P
  have W := wired oD oE rfl highV short' (KT84.Splice27.outside short' p h r)
    (KT84.Splice27.inside short' p h r)
  have Q := removed short' W P
  have count := rest_length (K g) (S g) t
  rw [lost short' W P] at count
  have back : 2*(diagram d).visits.length = 4*(diagram d).cw.length := by omega
  have nz : (diagram d).cw.length ≠ 0 := by omega
  obtain ⟨hu,hv,differ,equal⟩ := sides p h r (decide (g=0))
  cases k : (decide (g=0) && r) with
  | true =>
    have kk := k
    simp only [Bool.and_eq_true] at kk
    obtain ⟨k1,k2⟩ := kk
    have st : (stops p h r (decide (g=0))).length = 2 := by
      rw [k1,k2,(loner p h).2.1] <;> rfl
    rw [equal k] at Q
    have Q' := part_congr Q (fun x _ => trade_same (faceNext (diagram d)) _ x)
    rw [back] at Q'
    exact ⟨signs,_,of_part nz oD size Q' (by omega)⟩
  | false =>
    have st : (stops p h r (decide (g=0))).length = 1 := by
      rw [single p h r _ k] <;> rfl
    have ne : B (diagram d).visits.length g (u p h r (decide (g=0))) ≠
        B (diagram d).visits.length g (v p h r (decide (g=0))) :=
      fun e => differ k (port_inj short' hu hv e)
    obtain ⟨s,Z,change'⟩ := swap Q (KT84.Wiring26.port_lt short' hu)
      (KT84.Wiring26.port_lt short' hv) ne
    have Z' := part_congr Z (fun x _ => trade_twice (faceNext (diagram d)) ne x)
    rw [back] at Z'
    have cap := KT84.Shrink.bound oD size pos Z'
    exact ⟨signs,s,of_part nz oD size Z' (by
      rcases change' with ⟨x,_⟩ | ⟨x,_⟩ <;> omega)⟩

/-! ## Any place in the word -/

theorem arrange {lo hi : Diagram} (lab : labelsOK lo) {w : Word} {i g : Nat} (p h r : Bool)
    (bs : Base lo w) (site : Gap (i+g) w)
    (birth : View hi (addII w (crossings lo) i g p h r)) :
    ∃ k, View hi (addII (decode (cut lo k)) (crossings lo) 0 g p h r) := by
  let a := w.take i
  let b := w.drop i
  have splitW : a ++ b = w := List.take_append_drop _ _
  have q := bs.1.1.chain (splitW ▸ Orbit.cut a b)
  obtain ⟨_,⟨l,s,src,rfl⟩,f,j,dst,back⟩ := KT84.Normal.single_cut q
  let k := l.length
  have view : decode (cut lo k) = s ++ l := by simp [KT84.CutMark.decoded,src,k]
  have low : Bounded (s ++ l) (crossings lo) := by
    intro x hx
    have old : x ∈ l ++ s :=
      (KT84.Normal.cut_mem (show KT84.Normal.Cut (l++s) (s++l) from ⟨l,s,rfl,rfl⟩) _).mpr hx
    rw [← src] at old
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp old
    exact (lab z hz).2
  have high : Bounded (b ++ a) (crossings lo) := by
    intro x hx
    have old : x ∈ a ++ b :=
      (KT84.Normal.cut_mem (show KT84.Normal.Cut (a++b) (b++a) from ⟨a,b,rfl,rfl⟩) _).mpr hx
    exact bs.2 x (splitW ▸ old)
  have ren := KT84.TwoBirth.rename_new (g := g) p h r dst back low high
  have first := KT84.TwoBirth.front (n := crossings lo) site p h r
  have eq := (birth.1.chain first).chain ren.sym
  refine ⟨k,?_⟩
  rw [view]
  exact ⟨eq,(orbit_length (first.chain ren.sym)).symm.trans birth.2⟩

theorem two_signs {d : Diagram} (signs : validSigns d = true) (g : Nat) (p h r : Bool) :
    validSigns (two d 0 g p h r) = true := by
  cases h <;> simpa [validSigns,two,KT84.Peel.sign] using signs

theorem from_birth {lo hi : Diagram} {w : Word} {i g : Nat} {p h r : Bool}
    (pos : 0 < crossings lo) (size : crossings hi = crossings lo+2) (val : Valid hi)
    (signs : validSigns lo = true) (lab : labelsOK lo) (src : Base lo w)
    (site : Gap (i+g) w) (dst : View hi (addII w (crossings lo) i g p h r)) : Valid lo := by
  obtain ⟨k,view⟩ := arrange lab p h r src site dst
  have cl := KT84.KinkValid.cut_labels lab k
  have card : crossings (cut lo k) = crossings lo := rfl
  have cs : validSigns (cut lo k) = true := signs
  have idn : Same hi (two (cut lo k) 0 g p h r) := by
    refine ⟨?_,?_⟩
    · rw [KT84.FixedInsert.decoded (cut lo k) (Nat.zero_le g) p h r cl,Nat.sub_zero,card]
      exact view.1
    · have c : crossings (two (cut lo k) 0 g p h r) = crossings (cut lo k)+2 := by
        simp [two,crossings]
      omega
  have vt := KT84.Representative.valid val idn (two_signs cs g p h r)
    (KT84.FixedInsert.range cl 0 g p h r)
  have len : (decode lo).length = w.length := orbit_length src.1.1
  have len2 : w.length = 2*crossings lo := src.1.2
  have len3 : (cut lo k).visits.length = (decode lo).length := by
    simp [cut,decode] <;> omega
  have short : g < (cut lo k).visits.length := by
    unfold Gap at site
    omega
  have vc : Valid (cut lo k) := low_valid cs cl short vt
  exact KT84.Representative.valid vc (KT84.Equivalence.same_sym (KT84.CutMark.same lo k))
    signs lab

/-- Move II downward. -/
theorem down_two {hi lo : Diagram} (s : Down hi lo) (size : crossings hi = crossings lo+2)
    (val : Valid hi) (signs : validSigns lo = true) (lab : labelsOK lo) : Valid lo := by
  by_cases zero : crossings lo = 0
  · rw [KT84.KinkValid.empty lab zero]
    exact ⟨rfl,[],rfl⟩
  have e : Up lo hi := H7.Raw.Local.undo s
  cases e with
  | one src _ dst =>
    exfalso
    have a := src.1.2
    have b := dst.2
    rw [addI_length] at b
    omega
  | two src site dst =>
    exact from_birth (by omega) size val signs lab src site dst

#print axioms removed
#print axioms lost
#print axioms low_valid
#print axioms down_two
end KT84.Unlens
