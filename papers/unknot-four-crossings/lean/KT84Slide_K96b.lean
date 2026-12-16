import KT84Cycles_K93
import LocalCarry

/- KT03 R22 K96b. Move III keeps the sphere check. The six darts at the
   three moved edges are deleted on both sides. The two face maps then
   agree, and each side loses exactly one cycle, its own triangle.
   No Euler bound is used and no polygon file is imported. -/
namespace KT84.Slide
open KT84.Swap KT84.Cycles
open KT84.Shrink (keeps split_length)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

/-! ## Two maps that agree after a deletion -/

/-- f has the cycle p q r, and K is false exactly at p q r a b c. From a, b
    or c the map f goes back to K at once. One step of f and one step of g
    from a place of K differ by at most one further step. -/
structure Half (f g : Nat → Option Nat) (K : Nat → Bool) (p q r a b c : Nat) : Prop where
  one : f p = some q
  two : f q = some r
  three : f r = some p
  inner : ∀ x, x ∈ [p,q,r] → K x = false
  outer : ∀ x, x ∈ [a,b,c] → K x = false
  gone : ∀ x, K x = false → x ∈ [p,q,r] ∨ x ∈ [a,b,c]
  out : ∀ x, x ∈ [a,b,c] → ∃ e, f x = some e ∧ K e = true
  meet : ∀ x y z, K x = true → f x = some y → g x = some z →
    (y = z ∧ K y = true) ∨ (y ∈ [a,b,c] ∧ f y = some z ∧ K z = true) ∨
      (z ∈ [p,q,r] ∧ g z = some y ∧ K y = true)

theorem cases3 {x a b c : Nat} (h : x ∈ [a,b,c]) : x = a ∨ x = b ∨ x = c := by
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using h

theorem mem3 {x a b c : Nat} (h : x = a ∨ x = b ∨ x = c) : x ∈ [a,b,c] := by
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using h

section
variable {f g : Nat → Option Nat} {K : Nat → Bool} {p q r a b c : Nat}

theorem turn3 (H : Half f g K p q r a b c) {x y : Nat} (h : x ∈ [p,q,r])
    (e : f x = some y) : y ∈ [p,q,r] := by
  rcases cases3 h with i | i | i <;> rw [i] at e
  · exact mem3 (Or.inr (Or.inl (Option.some.inj (e.symm.trans H.one))))
  · exact mem3 (Or.inr (Or.inr (Option.some.inj (e.symm.trans H.two))))
  · exact mem3 (Or.inl (Option.some.inj (e.symm.trans H.three)))

theorem next3 (H : Half f g K p q r a b c) {x : Nat} (h : x ∈ [p,q,r]) :
    ∃ y, f x = some y := by
  rcases cases3 h with i | i | i <;> rw [i]
  · exact ⟨q,H.one⟩
  · exact ⟨r,H.two⟩
  · exact ⟨p,H.three⟩

theorem apart3 (H : Half f g K p q r a b c) {x : Nat} (h : x ∈ [p,q,r]) : x ∉ [a,b,c] := by
  intro m
  obtain ⟨e,i,k⟩ := H.out x m
  have z := H.inner e (turn3 H h i)
  rw [k] at z
  cases z

/-- The place of K reached from x. -/
def go (f : Nat → Option Nat) (K : Nat → Bool) (l : List Nat) (x : Nat) : Nat :=
  if K x = true then x else if x ∈ l then (f x).getD 0 else 0

theorem go_keep {l : List Nat} {x : Nat} (k : K x = true) : go f K l x = x := by
  simp [go,k]

theorem go_out {l : List Nat} {x e : Nat} (k : K x = false) (m : x ∈ l)
    (i : f x = some e) : go f K l x = e := by
  simp [go,k,m,i]

theorem go_in {l : List Nat} {x : Nat} (k : K x = false) (m : x ∉ l) : go f K l x = 0 := by
  simp [go,k,m]

theorem pass (H : Half f g K p q r a b c) {x y : Nat} (k : K x = false)
    (e : f x = some y) : go f K [a,b,c] x = go f K [a,b,c] y := by
  rcases H.gone x k with m | m
  · have m' := turn3 H m e
    rw [go_in k (apart3 H m),go_in (H.inner y m') (apart3 H m')]
  · obtain ⟨z,i,kz⟩ := H.out x m
    have j : z = y := Option.some.inj (i.symm.trans e)
    rw [j] at kz
    rw [go_out k m e,go_keep kz]

theorem half_le {M : Nat} {s t : List (List Nat)} (H : Half f g K p q r a b c)
    (A : Part f M s) (B : Part g M t) :
    (t.filter (keeps K)).length ≤ (s.filter (keeps K)).length := by
  have k := budget (t.filter (keeps K))
    ((s.filter (keeps K)).map (fun v => (v.filter K).headD 0))
    (fun x => Nat.le_trans (KT84.Unlens.filter_once _ x t) (part_le B x)) (by
      intro w hw
      obtain ⟨wt,some'⟩ := List.mem_filter.mp hw
      obtain ⟨x,xw,kx⟩ := List.any_eq_true.mp some'
      obtain ⟨v,hv,xv⟩ := part_cover A (part_lt B wt xw)
      have start : go f K [a,b,c] x ∈ w := by
        rw [go_keep kx]
        exact xw
      have all : ∀ y, y ∈ v → go f K [a,b,c] y ∈ w := by
        refine loop_in (S := fun y => go f K [a,b,c] y ∈ w) ?_ (A.loops v hv) xv start
        intro y hy z e
        have hy' : go f K [a,b,c] y ∈ w := hy
        show go f K [a,b,c] z ∈ w
        cases ky : K y with
        | false =>
          rw [← pass H ky e]
          exact hy'
        | true =>
          rw [go_keep ky] at hy'
          obtain ⟨z',e',zw⟩ := loop_next (B.loops w wt) hy'
          rcases H.meet y z z' ky e e' with ⟨i,kz⟩ | ⟨m,i,_⟩ | ⟨_,i,kz⟩
          · rw [go_keep kz,i]
            exact zw
          · rw [go_out (H.outer z m) m i]
            exact zw
          · rw [go_keep kz]
            exact loop_go (B.loops w wt) i zw
      have xf : x ∈ v.filter K := List.mem_filter.mpr ⟨xv,kx⟩
      cases e : v.filter K with
      | nil =>
        rw [e] at xf
        cases xf
      | cons u l =>
        have uf : u ∈ v.filter K := by
          rw [e]
          exact List.mem_cons.mpr (Or.inl rfl)
        obtain ⟨uv,ku⟩ := List.mem_filter.mp uf
        have uw := all u uv
        rw [go_keep ku] at uw
        have yes : keeps K v = true := List.any_eq_true.mpr ⟨x,xv,kx⟩
        have front : (v.filter K).headD 0 = u := by
          rw [e] <;> rfl
        exact ⟨u,uw,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,yes⟩,front⟩⟩)
  rw [List.length_map] at k
  exact k

theorem half_lost {M : Nat} {s : List (List Nat)} (H : Half f g K p q r a b c)
    (A : Part f M s) (cap : p < M) : (s.filter (fun w => !keeps K w)).length = 1 := by
  have up := budget (s.filter (fun w => !keeps K w)) [p]
    (fun x => Nat.le_trans (KT84.Unlens.filter_once _ x s) (part_le A x)) (by
      intro w hw
      obtain ⟨ws,nk⟩ := List.mem_filter.mp hw
      have none' : ∀ x, x ∈ w → K x = false := by
        intro x hx
        cases k : K x with
        | false => rfl
        | true =>
          have yes : keeps K w = true := List.any_eq_true.mpr ⟨x,hx,k⟩
          have nk' : (!keeps K w) = true := nk
          rw [yes] at nk'
          cases nk'
      obtain ⟨x,l,e,_⟩ := A.loops w ws
      have xw : x ∈ w := by
        rw [e]
        exact List.mem_cons.mpr (Or.inl rfl)
      have L := A.loops w ws
      refine ⟨p,?_,List.mem_cons.mpr (Or.inl rfl)⟩
      rcases H.gone x (none' x xw) with m | m
      · rcases cases3 m with i | i | i <;> rw [i] at xw
        · exact xw
        · exact loop_go L H.three (loop_go L H.two xw)
        · exact loop_go L H.three xw
      · exfalso
        obtain ⟨z,i,k⟩ := H.out x m
        have n := none' z (loop_go L i xw)
        rw [k] at n
        cases n)
  obtain ⟨w,hw,pw⟩ := part_cover A cap
  have all := loop_in (S := fun x => x ∈ [p,q,r]) (fun x hx y e => turn3 H hx e)
    (A.loops w hw) pw (mem3 (Or.inl rfl))
  have dead : (!keeps K w) = true := by
    cases k : keeps K w with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨x,hx,kx⟩ := List.any_eq_true.mp k
      have n := H.inner x (all x hx)
      rw [kx] at n
      cases n
  have pos := List.length_pos_of_mem (List.mem_filter.mpr ⟨hw,dead⟩ :
    w ∈ s.filter (fun w => !keeps K w))
  change _ ≤ 1 at up
  omega

theorem half_same {M : Nat} {s t : List (List Nat)} (H : Half f g K p q r a b c)
    (G : Half g f K a b c p q r) (A : Part f M s) (B : Part g M t) (cp : p < M)
    (ca : a < M) : t.length = s.length := by
  have x := split_length (keeps K) s
  have y := split_length (keeps K) t
  rw [half_lost H A cp] at x
  rw [half_lost G B ca] at y
  have u := half_le H A B
  have v := half_le G B A
  omega

end

/-! ## The twelve darts of a triangle -/

/-- J turns an edge round, E takes the dart opposite at a crossing, R is the
    rotation at crossings and L the exchange of places. The triangle has the
    darts p, q, r and their other ends a, b, c. -/
structure Wheel (M : Nat) (R f g : Nat → Option Nat) (J E L : Nat → Nat)
    (p q r a b c : Nat) : Prop where
  twiceE : ∀ x, E (E x) = x
  capE : ∀ x, x < M → E x < M
  twiceJ : ∀ x, x < M → J (J x) = x
  capJ : ∀ x, x < M → J x < M
  spin : ∀ x y, x < M → R x = some y → y < M ∧ R y = some (E x)
  low : ∀ x, x < M → f x = R (J x)
  lim : ∀ x y, f x = some y → x < M
  high : ∀ x, x < M → g x = (R (L (J x))).map L
  cp : p < M
  cq : q < M
  cr : r < M
  ja : J p = a
  jb : J q = b
  jc : J r = c
  fp : f p = some q
  fq : f q = some r
  fr : f r = some p
  lp : L p = E a
  lq : L q = E b
  lr : L r = E c
  la : L a = E p
  lb : L b = E q
  lc : L c = E r
  swapE : ∀ x, L (E x) = E (L x)
  fix : ∀ x, x ∉ [p,q,r,a,b,c] → E x ∉ [p,q,r,a,b,c] → L x = x
  far : ∀ x, x ∈ [p,q,r,a,b,c] → E x ∉ [p,q,r,a,b,c]

def kept (l : List Nat) (x : Nat) : Bool := decide (x ∉ l)

theorem kept_yes {l : List Nat} {x : Nat} : kept l x = true ↔ x ∉ l := by
  unfold kept
  exact decide_eq_true_iff

theorem kept_no {l : List Nat} {x : Nat} : kept l x = false ↔ x ∈ l := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    rw [kept_yes.mpr n] at h
    cases h
  · intro h
    cases k : kept l x with
    | false => rfl
    | true => exact absurd h (kept_yes.mp k)

section
variable {M : Nat} {R f g : Nat → Option Nat} {J E L : Nat → Nat} {p q r a b c : Nat}

theorem cases6 {x : Nat} (h : x ∈ [p,q,r,a,b,c]) :
    x = p ∨ x = q ∨ x = r ∨ x = a ∨ x = b ∨ x = c := by
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using h

theorem mem6 {x : Nat} (h : x = p ∨ x = q ∨ x = r ∨ x = a ∨ x = b ∨ x = c) :
    x ∈ [p,q,r,a,b,c] := by
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using h

/-- One entry of R gives the whole rotation at that crossing. -/
theorem round (W : Wheel M R f g J E L p q r a b c) {x y : Nat} (cx : x < M)
    (h : R x = some y) : R y = some (E x) ∧ R (E x) = some (E y) ∧ R (E y) = some x := by
  obtain ⟨cy,h1⟩ := W.spin x y cx h
  obtain ⟨cz,h2⟩ := W.spin y _ cy h1
  obtain ⟨_,h3⟩ := W.spin _ _ cz h2
  rw [W.twiceE] at h3
  exact ⟨h1,h2,h3⟩

theorem halves (W : Wheel M R f g J E L p q r a b c) :
    Half f g (kept [p,q,r,a,b,c]) p q r a b c ∧ Half g f (kept [p,q,r,a,b,c]) a b c p q r := by
  have ca : a < M := by
    rw [← W.ja]
    exact W.capJ p W.cp
  have cb : b < M := by
    rw [← W.jb]
    exact W.capJ q W.cq
  have cc : c < M := by
    rw [← W.jc]
    exact W.capJ r W.cr
  have ka : J a = p := by
    rw [← W.ja]
    exact W.twiceJ p W.cp
  have kb : J b = q := by
    rw [← W.jb]
    exact W.twiceJ q W.cq
  have kc : J c = r := by
    rw [← W.jc]
    exact W.twiceJ r W.cr
  have Ra : R a = some q := by
    rw [← W.ja,← W.low p W.cp]
    exact W.fp
  have Rb : R b = some r := by
    rw [← W.jb,← W.low q W.cq]
    exact W.fq
  have Rc : R c = some p := by
    rw [← W.jc,← W.low r W.cr]
    exact W.fr
  obtain ⟨Rq,REa,REq⟩ := round W ca Ra
  obtain ⟨Rr,REb,REr⟩ := round W cb Rb
  obtain ⟨Rp,REc,REp⟩ := round W cc Rc
  have lEp : L (E p) = a := by
    rw [W.swapE,W.lp,W.twiceE]
  have lEq : L (E q) = b := by
    rw [W.swapE,W.lq,W.twiceE]
  have lEr : L (E r) = c := by
    rw [W.swapE,W.lr,W.twiceE]
  have lEa : L (E a) = p := by
    rw [W.swapE,W.la,W.twiceE]
  have lEb : L (E b) = q := by
    rw [W.swapE,W.lb,W.twiceE]
  have lEc : L (E c) = r := by
    rw [W.swapE,W.lc,W.twiceE]
  -- one step of each map at the six darts
  have fa : f a = some (E c) := by
    rw [W.low a ca,ka,Rp]
  have fb : f b = some (E a) := by
    rw [W.low b cb,kb,Rq]
  have fc : f c = some (E b) := by
    rw [W.low c cc,kc,Rr]
  have gp : g p = some (E r) := by
    rw [W.high p W.cp,W.ja,W.la,REp,Option.map_some,W.lc]
  have gq : g q = some (E p) := by
    rw [W.high q W.cq,W.jb,W.lb,REq,Option.map_some,W.la]
  have gr : g r = some (E q) := by
    rw [W.high r W.cr,W.jc,W.lc,REr,Option.map_some,W.lb]
  have ga : g a = some b := by
    rw [W.high a ca,ka,W.lp,REa,Option.map_some,lEq]
  have gb : g b = some c := by
    rw [W.high b cb,kb,W.lq,REb,Option.map_some,lEr]
  have gc : g c = some a := by
    rw [W.high c cc,kc,W.lr,REc,Option.map_some,lEp]
  have op : E p ∉ [p,q,r,a,b,c] := W.far p (mem6 (Or.inl rfl))
  have oq : E q ∉ [p,q,r,a,b,c] := W.far q (mem6 (Or.inr (Or.inl rfl)))
  have or' : E r ∉ [p,q,r,a,b,c] := W.far r (mem6 (Or.inr (Or.inr (Or.inl rfl))))
  have oa : E a ∉ [p,q,r,a,b,c] := W.far a (mem6 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have ob : E b ∉ [p,q,r,a,b,c] :=
    W.far b (mem6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have oc : E c ∉ [p,q,r,a,b,c] :=
    W.far c (mem6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have inA : ∀ x, x ∈ [p,q,r] → kept [p,q,r,a,b,c] x = false := by
    intro x m
    have h : x ∈ [p,q,r] ++ [a,b,c] := List.mem_append.mpr (Or.inl m)
    exact kept_no.mpr h
  have inB : ∀ x, x ∈ [a,b,c] → kept [p,q,r,a,b,c] x = false := by
    intro x m
    have h : x ∈ [p,q,r] ++ [a,b,c] := List.mem_append.mpr (Or.inr m)
    exact kept_no.mpr h
  have split6 : ∀ x, kept [p,q,r,a,b,c] x = false → x ∈ [p,q,r] ∨ x ∈ [a,b,c] := by
    intro x k
    have m : x ∈ [p,q,r] ++ [a,b,c] := kept_no.mp k
    exact List.mem_append.mp m
  have meet : ∀ x y z, kept [p,q,r,a,b,c] x = true → f x = some y → g x = some z →
      (y = z ∧ kept [p,q,r,a,b,c] y = true) ∨
        (y ∈ [a,b,c] ∧ f y = some z ∧ kept [p,q,r,a,b,c] z = true) ∨
        (z ∈ [p,q,r] ∧ g z = some y ∧ kept [p,q,r,a,b,c] y = true) := by
    intro x y z kx ex ez
    have nx := kept_yes.mp kx
    have cx := W.lim x y ex
    rw [W.low x cx] at ex
    rw [W.high x cx] at ez
    obtain ⟨w,hw⟩ : ∃ w, J x = w := ⟨_,rfl⟩
    rw [hw] at ex ez
    have cw : w < M := by
      rw [← hw]
      exact W.capJ x cx
    have back : J w = x := by
      rw [← hw]
      exact W.twiceJ x cx
    have nw : w ∉ [p,q,r,a,b,c] := by
      intro m
      apply nx
      apply mem6
      rcases cases6 m with e | e | e | e | e | e <;> rw [e] at back
      · exact Or.inr (Or.inr (Or.inr (Or.inl (back.symm.trans W.ja))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (back.symm.trans W.jb)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (back.symm.trans W.jc)))))
      · exact Or.inl (back.symm.trans ka)
      · exact Or.inr (Or.inl (back.symm.trans kb))
      · exact Or.inr (Or.inr (Or.inl (back.symm.trans kc)))
    by_cases hE : E w ∈ [p,q,r,a,b,c]
    · have turnback : ∀ s, E w = s → w = E s := by
        intro s e
        rw [← e,W.twiceE]
      rcases cases6 hE with e | e | e | e | e | e
      · rw [turnback p e] at ex ez
        have iy : y = c := Option.some.inj (ex.symm.trans REp)
        rw [lEp,Ra,Option.map_some,W.lq] at ez
        have iz : E b = z := Option.some.inj ez
        rw [iy,← iz]
        exact Or.inr (Or.inl ⟨mem3 (Or.inr (Or.inr rfl)),fc,kept_yes.mpr ob⟩)
      · rw [turnback q e] at ex ez
        have iy : y = a := Option.some.inj (ex.symm.trans REq)
        rw [lEq,Rb,Option.map_some,W.lr] at ez
        have iz : E c = z := Option.some.inj ez
        rw [iy,← iz]
        exact Or.inr (Or.inl ⟨mem3 (Or.inl rfl),fa,kept_yes.mpr oc⟩)
      · rw [turnback r e] at ex ez
        have iy : y = b := Option.some.inj (ex.symm.trans REr)
        rw [lEr,Rc,Option.map_some,W.lp] at ez
        have iz : E a = z := Option.some.inj ez
        rw [iy,← iz]
        exact Or.inr (Or.inl ⟨mem3 (Or.inr (Or.inl rfl)),fb,kept_yes.mpr oa⟩)
      · rw [turnback a e] at ex ez
        have iy : y = E q := Option.some.inj (ex.symm.trans REa)
        rw [lEa,Rp,Option.map_some,lEc] at ez
        have iz : r = z := Option.some.inj ez
        rw [iy,← iz]
        exact Or.inr (Or.inr ⟨mem3 (Or.inr (Or.inr rfl)),gr,kept_yes.mpr oq⟩)
      · rw [turnback b e] at ex ez
        have iy : y = E r := Option.some.inj (ex.symm.trans REb)
        rw [lEb,Rq,Option.map_some,lEa] at ez
        have iz : p = z := Option.some.inj ez
        rw [iy,← iz]
        exact Or.inr (Or.inr ⟨mem3 (Or.inl rfl),gp,kept_yes.mpr or'⟩)
      · rw [turnback c e] at ex ez
        have iy : y = E p := Option.some.inj (ex.symm.trans REc)
        rw [lEc,Rr,Option.map_some,lEb] at ez
        have iz : q = z := Option.some.inj ez
        rw [iy,← iz]
        exact Or.inr (Or.inr ⟨mem3 (Or.inr (Or.inl rfl)),gq,kept_yes.mpr op⟩)
    · rw [W.fix w nw hE,ex,Option.map_some] at ez
      have Ry : R y = some (E w) := (W.spin w y cw ex).2
      have clash : ∀ s t, R s = some t → y = s → E w = t := by
        intro s t h e
        rw [e] at Ry
        exact Option.some.inj (Ry.symm.trans h)
      have undo : ∀ s, E w = E s → w = s := by
        intro s h
        have k := congrArg E h
        rw [W.twiceE,W.twiceE] at k
        exact k
      have flip : ∀ s, E y = s → y = E s := by
        intro s e
        rw [← e,W.twiceE]
      have ny : y ∉ [p,q,r,a,b,c] := by
        intro m
        rcases cases6 m with e | e | e | e | e | e
        · exact nw (mem6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (undo c (clash p _ Rp e))))))))
        · exact nw (mem6 (Or.inr (Or.inr (Or.inr (Or.inl (undo a (clash q _ Rq e)))))))
        · exact nw (mem6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (undo b (clash r _ Rr e))))))))
        · exact hE (mem6 (Or.inr (Or.inl (clash a q Ra e))))
        · exact hE (mem6 (Or.inr (Or.inr (Or.inl (clash b r Rb e)))))
        · exact hE (mem6 (Or.inl (clash c p Rc e)))
      have nEy : E y ∉ [p,q,r,a,b,c] := by
        intro m
        rcases cases6 m with e | e | e | e | e | e
        · exact hE (mem6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (clash _ c REp (flip p e))))))))
        · exact hE (mem6 (Or.inr (Or.inr (Or.inr (Or.inl (clash _ a REq (flip q e)))))))
        · exact hE (mem6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (clash _ b REr (flip r e))))))))
        · exact nw (mem6 (Or.inr (Or.inl (undo q (clash _ _ REa (flip a e))))))
        · exact nw (mem6 (Or.inr (Or.inr (Or.inl (undo r (clash _ _ REb (flip b e)))))))
        · exact nw (mem6 (Or.inl (undo p (clash _ _ REc (flip c e)))))
      rw [W.fix y ny nEy] at ez
      exact Or.inl ⟨Option.some.inj ez,kept_yes.mpr ny⟩
  refine ⟨⟨W.fp,W.fq,W.fr,inA,inB,split6,?_,meet⟩,
    ⟨ga,gb,gc,inB,inA,fun x k => (split6 x k).symm,?_,?_⟩⟩
  · intro x m
    rcases cases3 m with i | i | i <;> rw [i]
    · exact ⟨_,fa,kept_yes.mpr oc⟩
    · exact ⟨_,fb,kept_yes.mpr oa⟩
    · exact ⟨_,fc,kept_yes.mpr ob⟩
  · intro x m
    rcases cases3 m with i | i | i <;> rw [i]
    · exact ⟨_,gp,kept_yes.mpr or'⟩
    · exact ⟨_,gq,kept_yes.mpr op⟩
    · exact ⟨_,gr,kept_yes.mpr oq⟩
  · intro x z y kx ez ey
    rcases meet x y z kx ey ez with ⟨i,k⟩ | h | h
    · refine Or.inl ⟨i.symm,?_⟩
      rw [← i]
      exact k
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

end

/-! ## The incidence after the exchange -/

open H7.Raw KT84.Surface KT84.Kernel KT84.Ports KT84.UndoSwap KT84.Endpoints
open KT84.LocalInventory (Occurs)
open KT84.Shrink (count_none posts)
open KamuiKnot.Sphere (faceNext)
open KamuiKnot.Sphere.LabelRotation (R dartMap)

theorem hits_perm {u : KamuiKnot.Sphere.Visit → Bool} {l m : List KamuiKnot.Sphere.Visit}
    (h : List.Perm l m) : segOccurrences u l = segOccurrences u m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [segOccurrences,ih]
  | swap x y l =>
    simp only [segOccurrences]
    exact Nat.add_left_comm _ _ _
  | trans _ _ x y => exact x.trans y

theorem count_range (n k : Nat) : (List.range n).count k = if k < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.count_append,ih]
    by_cases e : k = n
    · rw [e]
      simp
    · have z : [n].count k = 0 := count_none (by simp [e])
      rw [z]
      split <;> split <;> omega

theorem range_perm {n : Nat} {s : Nat → Nat} (cap : ∀ i, i < n → s i < n)
    (inv : ∀ i, s (s i) = i) : List.Perm ((List.range n).map s) (List.range n) := by
  apply List.perm_iff_count.mpr
  intro k
  have e := KT84.Shrink.count_back (K := fun _ => true) (S := s) (T := s)
    (fun x y _ => ⟨fun h => by rw [← h,inv],fun h => by rw [h,inv]⟩) (fun _ => rfl) k
    (List.range n)
  have all : (List.range n).filter (fun _ => true) = List.range n := by simp
  rw [all] at e
  rw [e,count_range,count_range]
  by_cases h : k < n
  · rw [ite_eq_left h,ite_eq_left (cap k h)]
  · have h' : ¬s k < n := by
      intro t
      have u := cap _ t
      rw [inv] at u
      exact h u
    rw [ite_eq_right h,ite_eq_right h']

theorem perm_eq {l m : List Int} (h : l = m) : List.Perm l m := by
  subst h
  exact List.Perm.refl _

theorem flip_perm {d : Diagram} {i j k : Nat} (hi : i < d.visits.length)
    (hj : j < d.visits.length) (hk : k < d.visits.length) (free : (six d i j k).Nodup) :
    List.Perm (flip3 d i j k).visits d.visits := by
  have here : (List.range d.visits.length).map (KT84.Kernel.get d) = d.visits := by
    apply List.ext_getElem
    · simp
    · intro x h1 h2
      simp [KT84.Kernel.get,List.getElem?_eq_getElem h2]
  have there : (flip3 d i j k).visits =
      ((List.range d.visits.length).map (σ d i j k)).map (KT84.Kernel.get d) := by
    rw [List.map_map] <;> rfl
  have turned := (range_perm (n := d.visits.length) (s := σ d i j k)
    (fun x hx => switch_bounded hi (switch_bounded hj (switch_bounded hk hx)))
    (fun x => swap_twice d i j k x free)).map (KT84.Kernel.get d)
  exact (perm_eq there).trans (turned.trans (perm_eq here))

theorem flip_occ {d : Diagram} {i j k : Nat} (occ : Occurs (diagram d))
    (hi : i < d.visits.length) (hj : j < d.visits.length) (hk : k < d.visits.length)
    (free : (six d i j k).Nodup) : Occurs (diagram (flip3 d i j k)) := by
  have P : List.Perm (diagram (flip3 d i j k)).visits (diagram d).visits :=
    (flip_perm hi hj hk free).map _
  constructor
  · intro x hx
    exact occ.labels x (P.mem_iff.mp hx)
  · intro x hx s
    rw [hits_perm P]
    exact occ.once x (P.mem_iff.mp hx) s

/-! ## Places of the twelve darts -/

theorem inj_of {h : Nat → Nat} : ∀ l : List Nat, (l.map h).Nodup →
    ∀ x y, x ∈ l → y ∈ l → h x = h y → x = y := by
  intro l
  induction l with
  | nil =>
    intro _ x y hx
    cases hx
  | cons u l ih =>
    intro nd x y hx hy e
    rw [List.map_cons] at nd
    obtain ⟨n1,n2⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with i | i <;> rcases List.mem_cons.mp hy with j | j
    · exact i.trans j.symm
    · rw [i] at e
      exact absurd (List.mem_map.mpr ⟨y,j,e.symm⟩) n1
    · rw [j] at e
      exact absurd (List.mem_map.mpr ⟨x,i,e⟩) n1
    · exact ih n2 x y i j e

theorem spread {A A' B B' C C' x y z x' y' z' : Nat} (h : [A,A',B,B',C,C'].Nodup)
    (hx : (x = A ∧ x' = A') ∨ (x' = A ∧ x = A'))
    (hy : (y = B ∧ y' = B') ∨ (y' = B ∧ y = B'))
    (hz : (z = C ∧ z' = C') ∨ (z' = C ∧ z = C')) : [x,y,z,x',y',z'].Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    not_false_eq_true,List.nodup_nil,and_true] at h ⊢
  obtain ⟨⟨h1,h2,h3,h4,h5⟩,⟨h6,h7,h8,h9⟩,⟨h10,h11,h12⟩,⟨h13,h14⟩,h15⟩ := h
  rcases hx with ⟨i,i'⟩ | ⟨i,i'⟩ <;> rcases hy with ⟨j,j'⟩ | ⟨j,j'⟩ <;>
    rcases hz with ⟨k,k'⟩ | ⟨k,k'⟩ <;> rw [i,i',j,j',k,k'] <;>
    refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩ <;>
    first
      | assumption
      | (intro e; exact absurd e.symm (by assumption))

theorem near {x s : Nat} (h : x/2 = s/2) : x = s ∨ E x = s := by
  unfold E
  omega

theorem not_self (x : Nat) : E x ≠ x := by
  unfold E
  omega

theorem lift_twice {s : Nat → Nat} (inv : ∀ i, s (s i) = i) (x : Nat) :
    lift s (lift s x) = x := by
  have a : lift s x / 2 = s (x/2) := by
    unfold lift
    omega
  have b : lift s x % 2 = x%2 := by
    unfold lift
    omega
  show 2*s (lift s x / 2)+lift s x % 2 = x
  rw [a,b,inv]
  omega

theorem exch_fix {d : Diagram} {i x : Nat} (a : x ≠ i) (b : x ≠ after d i) :
    exch d i x = x := by
  unfold exch
  rw [ite_eq_right a,ite_eq_right b]

theorem again {g : KamuiKnot.Sphere.Diagram} (occ : Occurs g)
    (size : g.visits.length = 2*g.cw.length) {x y : Nat} (cap : x < 4*g.cw.length)
    (h : R g x = some y) : y < 4*g.cw.length ∧ R g y = some (E x) := by
  obtain ⟨O,U,P⟩ := posts occ size
  obtain ⟨z,cz,ez⟩ := turn_total P cap
  have zy : z = y := Option.some.inj (ez.symm.trans h)
  refine ⟨by omega,?_⟩
  obtain ⟨hk,s⟩ := P.back (x/2) (by omega)
  have s' := KT84.Genus.stays P hk s h
  obtain ⟨t,_,e⟩ := total_at P hk s'
  have ne := (P.range _ hk).2.2.1
  have it : t = E x := by
    unfold E
    rcases turn_rule P hk with rule | rule
    · have i := rule x y s h
      have j := rule y t s' e
      omega
    · have i := rule x y s h
      have j := rule y t s' e
      omega
  rw [e,it]

/-! ## Move III -/

theorem slide_valid {d : Diagram} {p q r : Nat} (val : Valid d)
    (ok : triangle d p q r = true) : Valid (output d p q r) := by
  have tri := ok
  simp only [triangle,Bool.and_eq_true,decide_eq_true_eq] at tri
  obtain ⟨⟨⟨⟨fp,fq,fr⟩,_⟩,free'⟩,_⟩ := tri
  have hp := port_bound fp
  have hq := port_bound fq
  have hr := port_bound fr
  obtain ⟨i,ei⟩ : ∃ i, edgeAt d.visits.length p = i := ⟨_,rfl⟩
  obtain ⟨j',ej⟩ : ∃ j', edgeAt d.visits.length q = j' := ⟨_,rfl⟩
  obtain ⟨k,ek⟩ : ∃ k, edgeAt d.visits.length r = k := ⟨_,rfl⟩
  rw [ei,ej,ek] at free'
  have free : (six d i j' k).Nodup := free'
  have hi : i < d.visits.length := ei ▸ edge_bound hp
  have hj : j' < d.visits.length := ej ▸ edge_bound hq
  have hk : k < d.visits.length := ek ▸ edge_bound hr
  have shape : output d p q r = flip3 d i j' k := by
    unfold output
    rw [ei,ej,ek]
  rw [shape]
  -- sizes
  have some' : 0 < crossings d := by
    apply Nat.pos_of_ne_zero
    intro z
    have e := KT84.KinkValid.empty (KT84.Inventory.labels val) z
    have none' : d.visits.length = 0 := by
      rw [e] <;> rfl
    omega
  have span := KT84.StoredFold.span val some'
  have card : (diagram d).cw.length = crossings d := by simp [diagram,crossings]
  have long : (diagram d).visits.length = d.visits.length := by simp [diagram]
  have card' : (diagram (flip3 d i j' k)).cw.length = (diagram d).cw.length := rfl
  have flat : (flip3 d i j' k).visits.length = d.visits.length := by simp [flip3]
  have long' : (diagram (flip3 d i j' k)).visits.length = d.visits.length := by
    simp [diagram,flip3]
  have occ := KT84.LocalInventory.of_valid val
  have occ' := flip_occ occ hi hj hk free
  have size : (diagram d).visits.length = 2*(diagram d).cw.length := by omega
  have full : 4*(diagram d).cw.length = 2*d.visits.length := by omega
  have inv : ∀ x, σ d i j' k (σ d i j' k x) = x := fun x => swap_twice d i j' k x free
  have cap : ∀ x, x < d.visits.length → σ d i j' k x < d.visits.length :=
    fun x hx => switch_bounded hi (switch_bounded hj (switch_bounded hk hx))
  -- the six places
  have ep : (p/2 = i ∧ KT84.Reverse.J d p/2 = after d i) ∨
      (KT84.Reverse.J d p/2 = i ∧ p/2 = after d i) := by
    have t := at_ends (d := d) ⟨p,hp⟩
    rw [← ei]
    exact t
  have eq' : (q/2 = j' ∧ KT84.Reverse.J d q/2 = after d j') ∨
      (KT84.Reverse.J d q/2 = j' ∧ q/2 = after d j') := by
    have t := at_ends (d := d) ⟨q,hq⟩
    rw [← ej]
    exact t
  have er : (r/2 = k ∧ KT84.Reverse.J d r/2 = after d k) ∨
      (KT84.Reverse.J d r/2 = k ∧ r/2 = after d k) := by
    have t := at_ends (d := d) ⟨r,hr⟩
    rw [← ek]
    exact t
  have nd : ([p,q,r,KT84.Reverse.J d p,KT84.Reverse.J d q,KT84.Reverse.J d r].map
      (fun x => x/2)).Nodup := spread free ep eq' er
  have lp := active_ports (d := d) ⟨p,hp⟩ free
    (show edgeAt d.visits.length p ∈ [i,j',k] from mem3 (Or.inl ei))
  have lq := active_ports (d := d) ⟨q,hq⟩ free
    (show edgeAt d.visits.length q ∈ [i,j',k] from mem3 (Or.inr (Or.inl ej)))
  have lr := active_ports (d := d) ⟨r,hr⟩ free
    (show edgeAt d.visits.length r ∈ [i,j',k] from mem3 (Or.inr (Or.inr ek)))
  have W : Wheel (4*(diagram d).cw.length) (R (diagram d)) (faceNext (diagram d))
      (faceNext (diagram (flip3 d i j' k))) (KT84.Reverse.J d) E (lift (σ d i j' k))
      p q r (KT84.Reverse.J d p) (KT84.Reverse.J d q) (KT84.Reverse.J d r) := by
    refine {
      twiceE := e_twice
      capE := ?_
      twiceJ := ?_
      capJ := ?_
      spin := fun x y hx h => again occ size hx h
      low := fun x hx => KT84.InverseFamily.face_rule d x (by omega)
      lim := ?_
      high := ?_
      cp := by omega
      cq := by omega
      cr := by omega
      ja := rfl
      jb := rfl
      jc := rfl
      fp := fp
      fq := fq
      fr := fr
      lp := lp.1
      lq := lq.1
      lr := lr.1
      la := lp.2
      lb := lq.2
      lc := lr.2
      swapE := lift_e _
      fix := ?_
      far := ?_ }
    · intro x hx
      unfold E
      omega
    · intro x hx
      exact congrArg Fin.val (j_twice (d := d) ⟨x,by omega⟩)
    · intro x hx
      have t := j_bound (d := d) ⟨x,by omega⟩
      change KT84.Reverse.J d x < 2*d.visits.length at t
      omega
    · intro x y h
      have t := port_bound h
      omega
    · intro x hx
      have hx' : x < 2*d.visits.length := by omega
      have t := j_bound (d := d) ⟨x,hx'⟩
      change KT84.Reverse.J d x < 2*d.visits.length at t
      have sameJ : KT84.Reverse.J (flip3 d i j' k) x = KT84.Reverse.J d x := by
        simp only [KT84.Reverse.J,flat]
      have u := cap (KT84.Reverse.J d x/2) (by omega)
      have low' : lift (σ d i j' k) (KT84.Reverse.J d x) < 2*(diagram d).visits.length := by
        unfold lift
        omega
      have c := KT84.LocalRotation.conjugate (pos := σ d i j' k) (name := id) occ occ'
        (fun m n e => (inv m).symm.trans ((congrArg (σ d i j' k) e).trans (inv n)))
        (KT84.SwapRotation.register hi hj hk free) low'
      have twice' : dartMap (σ d i j' k) (lift (σ d i j' k) (KT84.Reverse.J d x)) =
        KT84.Reverse.J d x := lift_twice inv _
      rw [twice'] at c
      rw [KT84.InverseFamily.face_rule (flip3 d i j' k) x (by omega),sameJ]
      exact c
    · intro x nx nEx
      have off : ∀ s, s ∈ [p,q,r,KT84.Reverse.J d p,KT84.Reverse.J d q,
          KT84.Reverse.J d r] → x/2 ≠ s/2 := by
        intro s hs e
        rcases near e with u | u
        · exact nx (by rw [u]; exact hs)
        · exact nEx (by rw [u]; exact hs)
      have o1 := off p (mem6 (Or.inl rfl))
      have o2 := off q (mem6 (Or.inr (Or.inl rfl)))
      have o3 := off r (mem6 (Or.inr (Or.inr (Or.inl rfl))))
      have o4 := off (KT84.Reverse.J d p) (mem6 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have o5 := off (KT84.Reverse.J d q) (mem6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have o6 := off (KT84.Reverse.J d r) (mem6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      have pair : ∀ {u v s t : Nat}, (u = s ∧ v = t) ∨ (v = s ∧ u = t) → x/2 ≠ u →
          x/2 ≠ v → x/2 ≠ s ∧ x/2 ≠ t := by
        intro u v s t h n m
        rcases h with ⟨a,b⟩ | ⟨a,b⟩
        · exact ⟨fun z => n (z.trans a.symm),fun z => m (z.trans b.symm)⟩
        · exact ⟨fun z => m (z.trans a.symm),fun z => n (z.trans b.symm)⟩
      obtain ⟨a1,a2⟩ := pair ep o1 o4
      obtain ⟨b1,b2⟩ := pair eq' o2 o5
      obtain ⟨c1,c2⟩ := pair er o3 o6
      have still : σ d i j' k (x/2) = x/2 := by
        unfold σ
        rw [exch_fix c1 c2,exch_fix b1 b2,exch_fix a1 a2]
      show 2*σ d i j' k (x/2)+x%2 = x
      rw [still]
      omega
    · intro x hx m
      have half : E x/2 = x/2 := e_half x
      exact not_self x (inj_of _ nd (E x) x m hx half)
  obtain ⟨H,G⟩ := halves W
  obtain ⟨T,good⟩ := val.2
  have nz : (diagram d).cw.length ≠ 0 := by omega
  obtain ⟨P,num⟩ := KT84.Shrink.to_part nz good
  have size' : (diagram (flip3 d i j' k)).visits.length =
      2*(diagram (flip3 d i j' k)).cw.length := by omega
  obtain ⟨t,Q⟩ := face_part occ' size' (by omega)
  have Q' : Part (faceNext (diagram (flip3 d i j' k))) (4*(diagram d).cw.length) t := Q
  have l := half_same H G P Q' W.cp (W.capJ p W.cp)
  have signs : validSigns (flip3 d i j' k) = true := val.1
  exact ⟨signs,t,KT84.Shrink.of_part (by omega) occ' size' Q (by omega)⟩

#print axioms half_same
#print axioms halves
#print axioms slide_valid
end KT84.Slide
