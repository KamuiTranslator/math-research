import KT84Swap_K87

/- KT03 R20 K88. The Euler bound for one closed line with n crossings:
   at most n+2 faces. The line passes 2n posts. Each crossing owns two
   posts, and a rotation R of their four ends. The edges are taken away
   one at a time from the end. Each time the number of cycles changes by
   one, and it grows whenever the edge led to a crossing not met before.
   Lists and numbers only; no diagram and no polygon. -/
namespace KT84.Genus
open KT84.Swap
set_option maxHeartbeats 2000000

/-- O k and U k are the two posts of crossing k, c i the crossing of post i.
    The ends of post i are the darts 2i and 2i+1. -/
structure Posts (n : Nat) (R : Nat → Option Nat) (O U c : Nat → Nat) : Prop where
  range : ∀ k, k < n → O k < 2*n ∧ U k < 2*n ∧ O k ≠ U k ∧ c (O k) = k ∧ c (U k) = k
  back : ∀ i, i < 2*n → c i < n ∧ (i = O (c i) ∨ i = U (c i))
  turn : ∀ k, k < n →
    (R (2*O k) = some (2*U k) ∧ R (2*U k) = some (2*O k+1) ∧
      R (2*O k+1) = some (2*U k+1) ∧ R (2*U k+1) = some (2*O k)) ∨
    (R (2*O k) = some (2*U k+1) ∧ R (2*U k+1) = some (2*O k+1) ∧
      R (2*O k+1) = some (2*U k) ∧ R (2*U k) = some (2*O k))

variable {n : Nat} {R : Nat → Option Nat} {O U c : Nat → Nat}

def At (O U : Nat → Nat) (k p : Nat) : Prop := p/2 = O k ∨ p/2 = U k

theorem four {k p : Nat} (h : At O U k p) :
    p = 2*O k ∨ p = 2*O k+1 ∨ p = 2*U k ∨ p = 2*U k+1 := by
  unfold At at h
  omega

theorem stays (P : Posts n R O U c) {k p : Nat} (hk : k < n) (h : At O U k p) {q : Nat}
    (e : R p = some q) : At O U k q := by
  have x : ∃ r, R p = some r ∧ At O U k r := by
    unfold At
    rcases P.turn k hk with ⟨a,b,c',d⟩ | ⟨a,b,c',d⟩ <;> rcases four h with i | i | i | i <;>
      rw [i]
    · exact ⟨_,a,by omega⟩
    · exact ⟨_,c',by omega⟩
    · exact ⟨_,b,by omega⟩
    · exact ⟨_,d,by omega⟩
    · exact ⟨_,a,by omega⟩
    · exact ⟨_,c',by omega⟩
    · exact ⟨_,d,by omega⟩
    · exact ⟨_,b,by omega⟩
  obtain ⟨r,k1,k2⟩ := x
  have i : r = q := Option.some.inj (k1.symm.trans e)
  exact i ▸ k2

/-- A cycle of R that meets crossing k contains the dart 2 O k. -/
theorem reach (P : Posts n R O U c) {k p : Nat} (hk : k < n) (h : At O U k p)
    {w : List Nat} (l : Loop R w) (hp : p ∈ w) : 2*O k ∈ w := by
  rcases P.turn k hk with ⟨a,b,c',d⟩ | ⟨a,b,c',d⟩
  · rcases four h with i | i | i | i <;> rw [i] at hp
    · exact hp
    · exact loop_go l d (loop_go l c' hp)
    · exact loop_go l d (loop_go l c' (loop_go l b hp))
    · exact loop_go l d hp
  · rcases four h with i | i | i | i <;> rw [i] at hp
    · exact hp
    · exact loop_go l d (loop_go l c' hp)
    · exact loop_go l d hp
    · exact loop_go l d (loop_go l c' (loop_go l b hp))

theorem few (P : Posts n R O U c) {t : List (List Nat)} (T : Part R (4*n) t) :
    t.length ≤ n := by
  have k := budget t ((List.range n).map (fun k => 2*O k)) (part_le T) (by
    intro w hw
    obtain ⟨a,l,e,_⟩ := T.loops w hw
    have aw : a ∈ w := by
      rw [e]
      exact List.mem_cons.mpr (Or.inl rfl)
    have cap := part_lt T hw aw
    obtain ⟨hk,site⟩ := P.back (a/2) (by omega)
    exact ⟨_,reach P hk site (T.loops w hw) aw,
      List.mem_map.mpr ⟨c (a/2),List.mem_range.mpr hk,rfl⟩⟩)
  rw [List.length_map,List.length_range] at k
  exact k

/-! ## Taking the edges away -/

/-- The other end of the edge at p, when only the first k edges are left. -/
def mate (k p : Nat) : Nat :=
  if p%2 = 1 ∧ p < 2*k then p+1 else if p%2 = 0 ∧ 0 < p ∧ p ≤ 2*k then p-1 else p

/-- All 2n edges. -/
def ring (n p : Nat) : Nat :=
  if p = 0 then 4*n-1 else if p = 4*n-1 then 0 else if p%2 = 1 then p+1 else p-1

/-- Post i is where the line meets its crossing for the first time. -/
def first (O U c : Nat → Nat) (i : Nat) : Bool := decide (i = min (O (c i)) (U (c i)))

def met (O U c : Nat → Nat) (k : Nat) : Nat := (List.range (k+1)).countP (first O U c)

theorem met_step (O U c : Nat → Nat) (k : Nat) : met O U c (k+1) = met O U c k+
    (if first O U c (k+1) = true then 1 else 0) := by
  unfold met
  rw [show List.range (k+1+1) = List.range (k+1) ++ [k+1] from List.range_succ,
    List.countP_append]
  cases h : first O U c (k+1) with
  | true => simp [h]
  | false => simp [h]

theorem met_zero (O U c : Nat → Nat) : met O U c 0 ≤ 1 := by
  have k : (List.range (0+1)).countP (first O U c) ≤ (List.range (0+1)).length :=
    List.countP_le_length (p := first O U c)
  rw [List.length_range] at k
  exact k

theorem met_all (P : Posts n R O U c) (pos : 0 < n) : n ≤ met O U c (2*n-1) := by
  have k := nodup_le (List.nodup_range : (List.range n).Nodup)
    (((List.range (2*n-1+1)).filter (first O U c)).map c) (by
      intro k hk
      have kn := List.mem_range.mp hk
      obtain ⟨a,b,_,e,f⟩ := P.range k kn
      have ck : c (min (O k) (U k)) = k := by
        rcases Nat.le_total (O k) (U k) with h | h
        · rw [Nat.min_eq_left h]
          exact e
        · rw [Nat.min_eq_right h]
          exact f
      refine List.mem_map.mpr ⟨min (O k) (U k),List.mem_filter.mpr ⟨?_,?_⟩,ck⟩
      · exact List.mem_range.mpr (by omega)
      · unfold first
        rw [ck]
        simp)
  rw [List.length_range,List.length_map,← List.countP_eq_length_filter] at k
  exact k

/-- When edge k led to a new crossing, its two ends are apart without it. -/
theorem fresh (P : Posts n R O U c) {k : Nat} (cap : k+1 < 2*n)
    (new : first O U c (k+1) = true) {w : List Nat}
    (l : Loop (fun p => R (mate k p)) w) (h : 2*k+1 ∈ w) : 2*k+2 ∉ w := by
  intro h2
  obtain ⟨hk,site⟩ := P.back (k+1) cap
  have low : k+1 = min (O (c (k+1))) (U (c (k+1))) := of_decide_eq_true new
  have closed : ∀ p, At O U (c (k+1)) p → ∀ q, R (mate k p) = some q →
      At O U (c (k+1)) q := by
    intro p hp q e
    have same : mate k p = p := by
      unfold At at hp
      unfold mate
      repeat' split
      all_goals omega
    rw [same] at e
    exact stays P hk hp e
  have start : At O U (c (k+1)) (2*k+2) := by
    unfold At
    omega
  have bad := loop_in closed l h2 start (2*k+1) h
  unfold At at bad
  omega

theorem peel (P : Posts n R O U c) {φ : Nat → Option Nat} {t : List (List Nat)}
    (pos : 0 < n) (link : ∀ p, p < 4*n → φ p = R (ring n p)) (T : Part φ (4*n) t) :
    ∀ j k, k+j+1 = 2*n → ∃ s, Part (fun p => R (mate k p)) (4*n) s ∧
      t.length+2*met O U c (2*n-1)+k ≤ s.length+2*n+2*met O U c k := by
  intro j
  induction j with
  | zero =>
    intro k hk
    obtain ⟨s,S,size⟩ := swap T (a := 4*n-1) (b := 0) (by omega) (by omega) (by omega)
    have ek : k = 2*n-1 := by omega
    refine ⟨s,part_congr S ?_,?_⟩
    · intro p hp
      show R (mate k p) = trade φ (4*n-1) 0 p
      by_cases a : p = 4*n-1
      · rw [a,trade_a,link 0 (by omega)]
        refine congrArg R ?_
        unfold mate ring
        repeat' split
        all_goals omega
      · by_cases b : p = 0
        · rw [b,trade_b φ (by omega),link (4*n-1) (by omega)]
          refine congrArg R ?_
          unfold mate ring
          repeat' split
          all_goals omega
        · rw [trade_o φ a b,link p hp]
          refine congrArg R ?_
          unfold mate ring
          repeat' split
          all_goals omega
    · rw [ek]
      rcases size with ⟨x,_⟩ | ⟨x,_⟩ <;> omega
  | succ j ih =>
    intro k hk
    obtain ⟨s,S,le⟩ := ih (k+1) (by omega)
    obtain ⟨r,Q,size⟩ := swap S (a := 2*k+1) (b := 2*k+2) (by omega) (by omega) (by omega)
    have Q' : Part (fun p => R (mate k p)) (4*n) r := by
      refine part_congr Q ?_
      intro p hp
      show R (mate k p) = trade (fun p => R (mate (k+1) p)) (2*k+1) (2*k+2) p
      by_cases a : p = 2*k+1
      · rw [a,trade_a]
        refine congrArg R ?_
        unfold mate
        repeat' split
        all_goals omega
      · by_cases b : p = 2*k+2
        · rw [b,trade_b _ (by omega)]
          refine congrArg R ?_
          unfold mate
          repeat' split
          all_goals omega
        · rw [trade_o _ a b]
          refine congrArg R ?_
          unfold mate
          repeat' split
          all_goals omega
    have grow := met_step O U c k
    refine ⟨r,Q',?_⟩
    by_cases new : first O U c (k+1) = true
    · rw [ite_eq_left new] at grow
      rcases size with ⟨x,_⟩ | ⟨_,_,w,hw,wa,wb⟩
      · omega
      · exact absurd wb (fresh P (by omega) new (Q'.loops w hw) wa)
    · rw [ite_eq_right new] at grow
      rcases size with ⟨x,_⟩ | ⟨x,_⟩ <;> omega

/-- The Euler bound. -/
theorem bound (P : Posts n R O U c) (pos : 0 < n) {φ : Nat → Option Nat}
    {t : List (List Nat)} (link : ∀ p, p < 4*n → φ p = R (ring n p))
    (T : Part φ (4*n) t) : t.length ≤ n+2 := by
  obtain ⟨s,S,le⟩ := peel P pos link T (2*n-1) 0 (by omega)
  have S' : Part R (4*n) s := by
    refine part_congr S ?_
    intro p _
    show R p = R (mate 0 p)
    refine congrArg R ?_
    unfold mate
    repeat' split
    all_goals omega
  have a := few P S'
  have b := met_zero O U c
  have d := met_all P pos
  omega

#print axioms few
#print axioms met_all
#print axioms bound
end KT84.Genus
