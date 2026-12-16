import KT84Words_K80b

/- KT03 R23 K98. Every regular picture has a reading: the crossings are
   sorted along the trip, and the pairs are numbered. ReadingExists of K72
   follows. Nothing about the sphere is claimed here. -/
namespace KT84.Actual
open H7.Raw H7.Raw.Local KT84.Surface
set_option maxHeartbeats 4000000

/-! ## Sorting -/

theorem put_in {α : Type} {r : α → α → Prop} {a : α} : ∀ m : List α, m.Pairwise r →
    m.Nodup → a ∉ m → (∀ x, x ∈ m → r a x ∨ r x a) →
    (∀ x, x ∈ m → ∀ y, y ∈ m → r a x → r x y → r a y) →
    ∃ k : List α, k.Nodup ∧ (∀ x, x ∈ k ↔ x = a ∨ x ∈ m) ∧ k.Pairwise r := by
  intro m
  induction m with
  | nil =>
    intro _ _ _ _ _
    refine ⟨[a],?_,?_,?_⟩
    · simp
    · intro x
      simp
    · simp
  | cons b m ih =>
    intro pw nd out tot tr
    obtain ⟨pb,pm⟩ := List.pairwise_cons.mp pw
    obtain ⟨nb,nm⟩ := List.nodup_cons.mp nd
    have bin : b ∈ b::m := List.mem_cons.mpr (Or.inl rfl)
    have ab : a ≠ b := fun e => out (List.mem_cons.mpr (Or.inl e))
    have am : a ∉ m := fun e => out (List.mem_cons_of_mem _ e)
    rcases tot b bin with h | h
    · refine ⟨a::b::m,List.nodup_cons.mpr ⟨out,nd⟩,fun x => List.mem_cons,?_⟩
      refine List.pairwise_cons.mpr ⟨?_,pw⟩
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · rw [e]
        exact h
      · exact tr b bin x hx h (pb x e)
    · obtain ⟨k,nk,mk,pk⟩ := ih pm nm am
        (fun x hx => tot x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => tr x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      refine ⟨b::k,List.nodup_cons.mpr ⟨?_,nk⟩,?_,List.pairwise_cons.mpr ⟨?_,pk⟩⟩
      · intro hb
        rcases (mk b).mp hb with e | e
        · exact ab e.symm
        · exact nb e
      · intro x
        constructor
        · intro hx
          rcases List.mem_cons.mp hx with e | e
          · exact Or.inr (List.mem_cons.mpr (Or.inl e))
          · rcases (mk x).mp e with e | e
            · exact Or.inl e
            · exact Or.inr (List.mem_cons_of_mem _ e)
        · intro hx
          rcases hx with e | e
          · exact List.mem_cons_of_mem _ ((mk x).mpr (Or.inl e))
          · rcases List.mem_cons.mp e with e | e
            · exact List.mem_cons.mpr (Or.inl e)
            · exact List.mem_cons_of_mem _ ((mk x).mpr (Or.inr e))
      · intro x hx
        rcases (mk x).mp hx with e | e
        · rw [e]
          exact h
        · exact pb x e

theorem sort_of {α : Type} {r : α → α → Prop} : ∀ l : List α, l.Nodup →
    (∀ x, x ∈ l → ∀ y, y ∈ l → x ≠ y → r x y ∨ r y x) →
    (∀ x, x ∈ l → ∀ y, y ∈ l → ∀ z, z ∈ l → r x y → r y z → r x z) →
    ∃ k : List α, k.Nodup ∧ (∀ x, x ∈ k ↔ x ∈ l) ∧ k.Pairwise r := by
  intro l
  induction l with
  | nil =>
    intro _ _ _
    exact ⟨[],List.nodup_nil,fun _ => Iff.rfl,List.Pairwise.nil⟩
  | cons a l ih =>
    intro nd tot tr
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    have ain : a ∈ a::l := List.mem_cons.mpr (Or.inl rfl)
    have up : ∀ {x}, x ∈ l → x ∈ a::l := fun h => List.mem_cons_of_mem _ h
    obtain ⟨m,nm,mm,pm⟩ := ih nl (fun x hx y hy => tot x (up hx) y (up hy))
      (fun x hx y hy z hz => tr x (up hx) y (up hy) z (up hz))
    have am : a ∉ m := fun h => na ((mm a).mp h)
    obtain ⟨k,nk,mk,pk⟩ := put_in (a := a) m pm nm am (by
        intro x hx
        exact tot a ain x (up ((mm x).mp hx)) (fun e => am (by rw [e]; exact hx)))
      (fun x hx y hy => tr a ain x (up ((mm x).mp hx)) y (up ((mm y).mp hy)))
    refine ⟨k,nk,?_,pk⟩
    intro x
    rw [mk,mm,List.mem_cons]

/-! ## The order of the trip -/

theorem before_total {P : Knot} (g : Generic P) {s t : Nat × Nat} (cs : Crosses P s.1 s.2)
    (ct : Crosses P t.1 t.2) (ne : s ≠ t) : Before P s t ∨ Before P t s := by
  by_cases h : s.1 < t.1
  · exact Or.inl (Or.inl h)
  by_cases h' : t.1 < s.1
  · exact Or.inr (Or.inl h')
  have e : s.1 = t.1 := by omega
  have ne' : s.2 ≠ t.2 := fun k => ne (Prod.ext e k)
  have ct' : Crosses P s.1 t.2 := by
    rw [e]
    exact ct
  obtain ⟨_,_,⟨a,b,c,d,pa,pb,pc,pd,hj⟩,_⟩ := id cs
  obtain ⟨_,_,⟨a',b',c',d',pa',pb',pc',pd',hk⟩,_⟩ := id ct'
  have k := g.double s.1 s.2 t.2 a b c d a' b' c' d' cs ct' ne' (by omega) (by omega) hj hk
  have k' : b*a' ≠ b'*a := by
    intro z
    apply k
    rw [Nat.mul_comm a b',Nat.mul_comm a' b]
    exact z.symm
  rcases Nat.lt_or_gt_of_ne k' with lt | lt
  · exact Or.inl (Or.inr ⟨e,a,b,c,d,a',b',c',d',by omega,by omega,hj,hk,lt⟩)
  · refine Or.inr (Or.inr ⟨e.symm,?_⟩)
    rw [← e]
    exact ⟨a',b',c',d',a,b,c,d,by omega,by omega,hk,hj,lt⟩

theorem rising {A B C D E F : Nat} (pB : 0 < B) (pD : 0 < D) (pF : 0 < F)
    (x : A*D < C*B) (y : C*F < E*D) : A*F < E*B := by
  have h1 : (A*D)*F < (C*B)*F := (Nat.mul_lt_mul_right pF).mpr x
  have h2 : (C*F)*B < (E*D)*B := (Nat.mul_lt_mul_right pB).mpr y
  have e1 : (A*D)*F = (A*F)*D := by ac_rfl
  have e2 : (C*B)*F = (C*F)*B := by ac_rfl
  have e3 : (E*D)*B = (E*B)*D := by ac_rfl
  rw [e1,e2] at h1
  rw [e3] at h2
  exact (Nat.mul_lt_mul_right pD).mp (Nat.lt_trans h1 h2)

theorem before_trans {P : Knot} {s t u : Nat × Nat} (cs : Crosses P s.1 s.2)
    (ct : Crosses P t.1 t.2) (cu : Crosses P u.1 u.2) (h : Before P s t)
    (k : Before P t u) : Before P s u := by
  rcases h with h | ⟨h,x⟩
  · rcases k with k | ⟨k,_⟩
    · exact Or.inl (Nat.lt_trans h k)
    · refine Or.inl ?_
      rw [← k]
      exact h
  · rcases k with k | ⟨k,y⟩
    · refine Or.inl ?_
      rw [h]
      exact k
    · refine Or.inr ⟨h.trans k,?_⟩
      have ct' : Crosses P s.1 t.2 := by
        rw [h]
        exact ct
      have cu' : Crosses P s.1 u.2 := by
        rw [h,k]
        exact cu
      rw [← h] at y
      have x' := (early_iff cs ct').mp x
      have y' := (early_iff ct' cu').mp y
      have ns := (signs_nonzero ((crosses_sg P _ _).mp cs).2.2).2.2.2
      have nt := (signs_nonzero ((crosses_sg P _ _).mp ct').2.2).2.2.2
      have nu := (signs_nonzero ((crosses_sg P _ _).mp cu').2.2).2.2.2
      exact (early_iff cs cu').mpr
        (rising (Int.natAbs_pos.mpr ns) (Int.natAbs_pos.mpr nt) (Int.natAbs_pos.mpr nu) x' y')

/-! ## Numbers for the pairs -/

/-- Place of x in the list. -/
def serial (x : Nat × Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | a::l => if a = x then 0 else serial x l+1

theorem serial_get {x : Nat × Nat} (l : List (Nat × Nat)) (h : x ∈ l) :
    l[serial x l]? = some x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : a = x
    · have z : serial x (a::l) = 0 := by simp [serial,e]
      rw [z,e] <;> rfl
    · have z : serial x (a::l) = serial x l+1 := by simp [serial,e]
      have m : x ∈ l := by
        rcases List.mem_cons.mp h with i | i
        · exact absurd i.symm e
        · exact i
      rw [z]
      exact ih m

theorem serial_lt {x : Nat × Nat} {l : List (Nat × Nat)} (h : x ∈ l) :
    serial x l < l.length := by
  apply Classical.byContradiction
  intro n
  have k := serial_get l h
  have big : l.length ≤ serial x l := by omega
  rw [List.getElem?_eq_none big] at k
  cases k

theorem serial_inj {x y : Nat × Nat} {l : List (Nat × Nat)} (hx : x ∈ l) (hy : y ∈ l)
    (e : serial x l = serial y l) : x = y := by
  have a := serial_get l hx
  have b := serial_get l hy
  rw [e] at a
  exact Option.some.inj (a.symm.trans b)

/-- The larger edge first. -/
def ordered (i j : Nat) : Nat × Nat := if j < i then (i,j) else (j,i)

theorem ordered_sym (i j : Nat) : ordered i j = ordered j i := by
  unfold ordered
  rcases Nat.lt_trichotomy i j with h | h | h
  · have n : ¬j < i := by omega
    rw [ite_eq_right n,ite_eq_left h]
  · rw [h]
  · have n : ¬i < j := by omega
    rw [ite_eq_left h,ite_eq_right n]

theorem ordered_inj {i j k l : Nat} (h : ordered i j = ordered k l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold ordered at h1 h2
  by_cases a : j < i
  · by_cases b : l < k
    · rw [ite_eq_left a,ite_eq_left b] at h1 h2
      exact Or.inl ⟨h1,h2⟩
    · rw [ite_eq_left a,ite_eq_right b] at h1 h2
      exact Or.inr ⟨h1,h2⟩
  · by_cases b : l < k
    · rw [ite_eq_right a,ite_eq_left b] at h1 h2
      exact Or.inr ⟨h2,h1⟩
    · rw [ite_eq_right a,ite_eq_right b] at h1 h2
      exact Or.inl ⟨h2,h1⟩

def falls (s : Nat × Nat) : Bool := decide (s.2 < s.1)

theorem falls_yes {s : Nat × Nat} : falls s = true ↔ s.2 < s.1 := by
  unfold falls
  exact decide_eq_true_iff

/-- A list closed under exchange, without (i,i), has two halves. -/
theorem two_halves {t : List (Nat × Nat)} (nd : t.Nodup)
    (turn : ∀ s, s ∈ t → (s.2,s.1) ∈ t) (off : ∀ s, s ∈ t → s.1 ≠ s.2) :
    t.length = 2*(t.filter falls).length := by
  let sw : Nat × Nat → Nat × Nat := fun s => (s.2,s.1)
  have swInj : ∀ a b : Nat × Nat, sw a = sw b → a = b := by
    intro a b e
    have e1 : a.2 = b.2 := congrArg Prod.fst e
    have e2 : a.1 = b.1 := congrArg Prod.snd e
    exact Prod.ext e2 e1
  have le1 : (t.filter falls).length ≤ (t.filter (fun x => !falls x)).length := by
    have k := fits (map_nodup (f := sw) (filter_nodup falls nd) (fun a _ b _ => swInj a b))
      (m := t.filter (fun x => !falls x)) (by
        intro x hx
        obtain ⟨s,hs,e⟩ := List.mem_map.mp hx
        obtain ⟨m,lt⟩ := List.mem_filter.mp hs
        have lt' := falls_yes.mp lt
        rw [← e]
        refine List.mem_filter.mpr ⟨turn s m,?_⟩
        have no : falls (sw s) = false := by
          cases c : falls (sw s) with
          | false => rfl
          | true =>
            exfalso
            have c' : s.1 < s.2 := falls_yes.mp c
            omega
        show (!falls (sw s)) = true
        rw [no] <;> rfl)
    rw [List.length_map] at k
    exact k
  have le2 : (t.filter (fun x => !falls x)).length ≤ (t.filter falls).length := by
    have k := fits (map_nodup (f := sw) (filter_nodup (fun x => !falls x) nd)
      (fun a _ b _ => swInj a b)) (m := t.filter falls) (by
        intro x hx
        obtain ⟨s,hs,e⟩ := List.mem_map.mp hx
        obtain ⟨m,b⟩ := List.mem_filter.mp hs
        have b' : (!falls s) = true := b
        have nl : ¬s.2 < s.1 := by
          intro c
          rw [falls_yes.mpr c] at b'
          cases b'
        have ne := off s m
        rw [← e]
        refine List.mem_filter.mpr ⟨turn s m,falls_yes.mpr ?_⟩
        show s.1 < s.2
        omega)
    rw [List.length_map] at k
    exact k
  have tot := halves falls t
  omega

/-! ## The reading -/

open Classical in
noncomputable def signOf (P : Knot) (s : Nat × Nat) : Int :=
  if Over P s.1 s.2 then (if Positive P s.1 s.2 then 1 else -1)
  else (if Positive P s.2 s.1 then 1 else -1)

open Classical in
noncomputable def markOf (P : Knot) (name : Nat → Nat → Nat) (s : Nat × Nat) : Int :=
  if Over P s.1 s.2 then Int.ofNat (name s.1 s.2) else -Int.ofNat (name s.1 s.2)

theorem reading_exists : ReadingExists := by
  classical
  intro P g
  -- all crossings, each seen from both of its edges
  let all := (List.range P.length).flatMap (fun i => (List.range P.length).map (fun j => (i,j)))
  have nall : all.Nodup := by
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro i _
      apply map_nodup List.nodup_range
      intro a _ b _ e
      exact congrArg Prod.snd e
    · refine List.Pairwise.imp ?_ (List.nodup_range : (List.range P.length).Nodup)
      intro a b ne x hx y hy e
      obtain ⟨_,_,ex⟩ := List.mem_map.mp hx
      obtain ⟨_,_,ey⟩ := List.mem_map.mp hy
      apply ne
      have e1 := congrArg Prod.fst ex
      have e2 := congrArg Prod.fst ey
      have e3 := congrArg Prod.fst e
      exact (e1.trans e3).trans e2.symm
  let some' := all.filter (fun s => decide (Crosses P s.1 s.2))
  have msome : ∀ s, s ∈ some' ↔ Crosses P s.1 s.2 := by
    intro s
    constructor
    · intro h
      exact of_decide_eq_true (List.mem_filter.mp h).2
    · intro h
      refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
      exact List.mem_flatMap.mpr ⟨s.1,List.mem_range.mpr h.1,
        List.mem_map.mpr ⟨s.2,List.mem_range.mpr h.2.1,rfl⟩⟩
  obtain ⟨t,nt,mt',pt⟩ := sort_of (r := Before P) some' (filter_nodup _ nall)
    (fun x hx y hy ne => before_total g ((msome x).mp hx) ((msome y).mp hy) ne)
    (fun x hx y hy z hz => before_trans ((msome x).mp hx) ((msome y).mp hy) ((msome z).mp hz))
  have mt : ∀ s, s ∈ t ↔ Crosses P s.1 s.2 := fun s => (mt' s).trans (msome s)
  have two := two_halves nt (fun s h => (mt _).mpr (crosses_symm ((mt s).mp h)))
    (fun s h e => by
      have c := (mt s).mp h
      rw [e] at c
      exact self_free c)
  obtain ⟨u,hu⟩ : ∃ u, t.filter falls = u := ⟨_,rfl⟩
  rw [hu] at two
  have keyIn : ∀ i j, Crosses P i j → ordered i j ∈ u := by
    intro i j c
    have ne : i ≠ j := by
      intro e
      rw [e] at c
      exact self_free c
    rw [← hu]
    unfold ordered
    by_cases h : j < i
    · rw [ite_eq_left h]
      exact List.mem_filter.mpr ⟨(mt _).mpr c,falls_yes.mpr h⟩
    · rw [ite_eq_right h]
      refine List.mem_filter.mpr ⟨(mt _).mpr (crosses_symm c),falls_yes.mpr ?_⟩
      show i < j
      omega
  let name : Nat → Nat → Nat := fun i j => serial (ordered i j) u+1
  let d : Diagram := ⟨t.map (markOf P name),u.map (signOf P)⟩
  have size : crossings d = u.length := by simp [d,crossings]
  refine ⟨d,t,name,nt,mt,pt,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    show serial (ordered i j) u+1 = serial (ordered j i) u+1
    rw [ordered_sym]
  · intro i j c
    have lt := serial_lt (keyIn i j c)
    have e : name i j = serial (ordered i j) u+1 := rfl
    omega
  · intro i j k l c c' e
    have e' : serial (ordered i j) u+1 = serial (ordered k l) u+1 := e
    exact ordered_inj (serial_inj (keyIn i j c) (keyIn k l c') (by omega))
  · omega
  · show (t.map (markOf P name)).length = t.length
    simp
  · intro m s hs
    have c := (mt s).mp (List.mem_of_getElem? hs)
    have at' : d.visits[m]? = some (markOf P name s) := by
      show (t.map (markOf P name))[m]? = _
      rw [List.getElem?_map,hs] <;> rfl
    rw [at']
    constructor
    · intro o
      unfold markOf
      rw [ite_eq_left o]
    · intro o
      unfold markOf
      rw [ite_eq_right ((over_flip g c).mp o)]
  · intro i j o
    have c : Crosses P i j := o.1
    have at' : d.hands[name i j - 1]? = some (signOf P (ordered i j)) := by
      show (u.map (signOf P))[serial (ordered i j) u+1-1]? = _
      rw [Nat.add_sub_cancel,List.getElem?_map,serial_get u (keyIn i j c)] <;> rfl
    have value : signOf P (ordered i j) = if Positive P i j then 1 else -1 := by
      unfold ordered
      by_cases h : j < i
      · rw [ite_eq_left h]
        show (if Over P i j then (if Positive P i j then (1 : Int) else -1)
          else (if Positive P j i then 1 else -1)) = _
        rw [ite_eq_left o]
      · rw [ite_eq_right h]
        show (if Over P j i then (if Positive P j i then (1 : Int) else -1)
          else (if Positive P i j then 1 else -1)) = _
        rw [ite_eq_right (fun k => (over_flip g c).mp k o)]
    rw [at',value]
    constructor
    · intro p
      rw [ite_eq_left p]
    · intro p
      rw [ite_eq_right ((positive_flip c).mp p)]

#print axioms sort_of
#print axioms reading_exists
end KT84.Actual
