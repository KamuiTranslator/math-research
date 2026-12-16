import FaceTableMap

/- Deleting a block of darts from a checked face table. The faces of the
   smaller map are the old ones with the block removed, and one face that
   consists of a single fixed dart disappears. Lists only; no diagram. -/
namespace KT84.Bypass
open KamuiKnot.Sphere (FaceTable checkWalk checkFaces)
open KT84.FaceTableMap (flat)
open KT84.LocalInventory (append_hits zero_hits)

def old (N x : Nat) : Bool := decide (x<N)

structure Skip (N m : Nat) (f F go : Nat → Option Nat) : Prop where
  low : ∀ x, x<N → go x=some x
  keep : ∀ x y, x<N → f x=some y → F x=go y
  pass : ∀ x y, ¬x<N → f x=some y → go x=go y
  fixed : f m=some m
  big : ¬m<N
  leave : ∀ x y, ¬x<N → x≠m → f x=some y → y<N ∨ ∃ z, f y=some z ∧ z<N

def next (N : Nat) (F go : Nat → Option Nat) (c : Nat) : Option Nat := if c<N then F c else go c

theorem next_old {N c : Nat} {F go : Nat → Option Nat} (h : c<N) : next N F go c=F c := if_pos h
theorem next_new {N c : Nat} {F go : Nat → Option Nat} (h : ¬c<N) : next N F go c=go c := if_neg h

theorem step {N m : Nat} {f F go : Nat → Option Nat} (k : Skip N m f F go) {c y : Nat} (e : f c=some y) :
    next N F go c=go y := by
  by_cases h : c<N
  · exact (next_old h).trans (k.keep c y h e)
  · exact (next_new h).trans (k.pass c y h e)

def Trace (F : Nat → Option Nat) (stop : Option Nat) : Option Nat → List Nat → Prop
  | v, [] => v=stop
  | v, t::r => v=some t ∧ Trace F stop (F t) r

theorem filter_yes {N x : Nat} {w : List Nat} (h : x<N) : (x::w).filter (old N)=x::w.filter (old N) :=
  List.filter_cons_of_pos (by simp [old,h])
theorem filter_no {N x : Nat} {w : List Nat} (h : ¬x<N) : (x::w).filter (old N)=w.filter (old N) :=
  List.filter_cons_of_neg (by simp [old,h])

theorem trace {N m : Nat} {f F go : Nat → Option Nat} (k : Skip N m f F go) (a : Nat) (w : List Nat) :
    ∀ c, checkWalk f a c w=true → Trace F (go a) (next N F go c) (w.filter (old N)) := by
  induction w with
  | nil =>
    intro c h
    have edge : f c=some a := by simpa [checkWalk] using h
    exact step k edge
  | cons t w ih =>
    intro c h
    by_cases edge : f c=some t
    · have tail : checkWalk f a t w=true := by simpa [checkWalk,edge] using h
      have prev := ih t tail
      have here := step k edge
      by_cases small : t<N
      · rw [filter_yes small]
        rw [next_old small] at prev
        exact ⟨here.trans (k.low t small),prev⟩
      · rw [filter_no small,here]
        rw [next_new small] at prev
        exact prev
    · simp [checkWalk,edge] at h

theorem walk {F : Nat → Option Nat} {a : Nat} (w : List Nat) :
    ∀ c, Trace F (some a) (F c) w → checkWalk F a c w=true := by
  induction w with
  | nil =>
    intro c h
    have edge : F c=some a := h
    simp [checkWalk,edge]
  | cons t w ih =>
    intro c h
    obtain ⟨edge,tail⟩ := h
    simp [checkWalk,edge,ih t tail]

theorem face {N m : Nat} {f F go : Nat → Option Nat} (k : Skip N m f F go) {a : Nat} {w : List Nat}
    (h : checkWalk f a a w=true) {c : Nat} {r : List Nat} (eq : (a::w).filter (old N)=c::r) :
    checkWalk F c c r=true := by
  have tr := trace k a w a h
  by_cases small : a<N
  · rw [filter_yes small] at eq
    obtain ⟨ec,er⟩ := List.cons.inj eq
    rw [next_old small,k.low a small,er] at tr
    rw [← ec]
    exact walk _ _ tr
  · rw [filter_no small] at eq
    rw [next_new small,eq] at tr
    obtain ⟨u,v⟩ := tr
    rw [u] at v
    exact walk _ _ v

theorem stay {f : Nat → Option Nat} {a m : Nat} (fixed : f m=some m) (w : List Nat)
    (h : checkWalk f a m w=true) : a=m ∧ ∀ x∈w, x=m := by
  induction w with
  | nil =>
    have edge : f m=some a := by simpa [checkWalk] using h
    exact ⟨Option.some.inj (edge.symm.trans fixed),fun x hx => by cases hx⟩
  | cons t w ih =>
    by_cases edge : f m=some t
    · have tail : checkWalk f a t w=true := by simpa [checkWalk,edge] using h
      have same : t=m := Option.some.inj (edge.symm.trans fixed)
      rw [same] at tail
      obtain ⟨first,rest⟩ := ih tail
      refine ⟨first,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with e|e
      · exact e.trans same
      · exact rest x e
    · simp [checkWalk,edge] at h

theorem enter {f : Nat → Option Nat} {a m : Nat} (fixed : f m=some m) (w : List Nat) :
    ∀ c, checkWalk f a c w=true → m∈w → a=m := by
  induction w with
  | nil => intro c _ hm; cases hm
  | cons t w ih =>
    intro c h hm
    by_cases edge : f c=some t
    · have tail : checkWalk f a t w=true := by simpa [checkWalk,edge] using h
      rcases List.mem_cons.mp hm with e|e
      · rw [← e] at tail
        exact (stay fixed w tail).1
      · exact ih t tail e
    · simp [checkWalk,edge] at h

theorem all_fixed {f : Nat → Option Nat} {a m : Nat} (fixed : f m=some m) {w : List Nat}
    (h : checkWalk f a a w=true) (mem : m∈a::w) : ∀ x∈a::w, x=m := by
  have first : a=m := by
    rcases List.mem_cons.mp mem with e|e
    · exact e.symm
    · exact enter fixed w a h e
  have h' : checkWalk f a m w=true := by
    have q := h
    rw [show checkWalk f a a w=checkWalk f a m w from congrArg (fun z => checkWalk f a z w) first] at q
    exact q
  intro x hx
  rcases List.mem_cons.mp hx with e|e
  · exact e.trans first
  · exact (stay fixed w h').2 x e

theorem follow {f : Nat → Option Nat} {a : Nat} (w : List Nat) :
    ∀ c, checkWalk f a c w=true → ∀ x∈c::w, ∃ y∈a::w, f x=some y := by
  induction w with
  | nil =>
    intro c h x hx
    have edge : f c=some a := by simpa [checkWalk] using h
    have e : x=c := by simpa using hx
    exact ⟨a,by simp,e.symm ▸ edge⟩
  | cons t w ih =>
    intro c h x hx
    by_cases edge : f c=some t
    · have tail : checkWalk f a t w=true := by simpa [checkWalk,edge] using h
      rcases List.mem_cons.mp hx with e|e
      · exact ⟨t,by simp,e.symm ▸ edge⟩
      · obtain ⟨y,hy,fy⟩ := ih t tail x e
        refine ⟨y,?_,fy⟩
        rcases List.mem_cons.mp hy with i|i
        · exact List.mem_cons.mpr (.inl i)
        · exact List.mem_cons.mpr (.inr (List.mem_cons_of_mem _ i))
    · simp [checkWalk,edge] at h

theorem lost {N m : Nat} {f F go : Nat → Option Nat} (k : Skip N m f F go) {a : Nat} {w : List Nat}
    (h : checkWalk f a a w=true) (none : (a::w).filter (old N)=[]) : a=m := by
  have high : ∀ x∈a::w, ¬x<N := by
    intro x hx small
    have mem : x∈(a::w).filter (old N) := List.mem_filter.mpr ⟨hx,decide_eq_true small⟩
    rw [none] at mem
    cases mem
  by_cases e : a=m
  · exact e
  have first : a∈a::w := by simp
  obtain ⟨y,hy,fy⟩ := follow w a h a first
  rcases k.leave a y (high a first) e fy with s|⟨z,fz,s⟩
  · exact (high y hy s).elim
  · have yy : y∈a::w := hy
    obtain ⟨t,ht,ft⟩ := follow w a h y yy
    have same : t=z := Option.some.inj (ft.symm.trans fz)
    exact (high t ht (by omega)).elim

def put : List Nat → FaceTable → FaceTable
  | [], t => t
  | c::r, t => (c::r)::t

def keep (N : Nat) (t : FaceTable) : FaceTable := t.foldr (fun w r => put (w.filter (old N)) r) []

theorem keep_cons (N : Nat) (w : List Nat) (t : FaceTable) :
    keep N (w::t)=put (w.filter (old N)) (keep N t) := rfl

theorem put_flat (w : List Nat) (t : FaceTable) : flat (put w t)=w++flat t := by
  cases w with
  | nil => rfl
  | cons a w => rfl

theorem keep_flat (N : Nat) (t : FaceTable) : flat (keep N t)=(flat t).filter (old N) := by
  induction t with
  | nil => rfl
  | cons w t ih =>
    have whole : flat (w::t)=w++flat t := rfl
    rw [keep_cons,put_flat,ih,whole,List.filter_append]

theorem faces {N m : Nat} {f F go : Nat → Option Nat} (k : Skip N m f F go) (t : FaceTable)
    (ok : checkFaces f t=true) : checkFaces F (keep N t)=true ∧
      ∃ e : Nat, t.length=(keep N t).length+e ∧ e≤segOccurrences (fun q => q==m) (flat t) ∧
        (0<segOccurrences (fun q => q==m) (flat t) → 0<e) := by
  induction t with
  | nil => exact ⟨rfl,0,rfl,Nat.zero_le _,fun h => h⟩
  | cons u t ih =>
    cases u with
    | nil => simp [checkFaces] at ok
    | cons a w =>
      by_cases valid : checkWalk f a a w=true
      · have tail : checkFaces f t=true := by simpa [checkFaces,valid] using ok
        obtain ⟨done',e,len,le,pos⟩ := ih tail
        have count : segOccurrences (fun q => q==m) (flat ((a::w)::t))=
            segOccurrences (fun q => q==m) (a::w)+segOccurrences (fun q => q==m) (flat t) :=
          append_hits _ _ _
        have total : ((a::w)::t).length=t.length+1 := rfl
        rw [keep_cons,count,total]
        cases shape : (a::w).filter (old N) with
        | nil =>
          have first := lost k valid shape
          have one : 1≤segOccurrences (fun q => q==m) (a::w) := by
            have yes : (a==m)=true := by simp [first]
            simp only [segOccurrences,yes,ite_true]
            omega
          have same : put [] (keep N t)=keep N t := rfl
          rw [same]
          exact ⟨done',e+1,by omega,by omega,fun _ => by omega⟩
        | cons c r =>
          have mem : c∈(a::w).filter (old N) := by rw [shape]; simp
          obtain ⟨inside,small⟩ := List.mem_filter.mp mem
          have small' : c<N := of_decide_eq_true small
          have none : segOccurrences (fun q => q==m) (a::w)=0 := by
            apply zero_hits
            intro x hx
            by_cases e : x=m
            · have all := all_fixed k.fixed valid (e ▸ hx) c inside
              exact (k.big (by omega)).elim
            · simp [e]
          have long : (put (c::r) (keep N t)).length=(keep N t).length+1 := rfl
          have good : checkFaces F ((c::r)::keep N t)=true := by
            simp [checkFaces,face k valid shape,done']
          rw [long,none]
          exact ⟨good,e,by omega,by omega,fun h => pos (by omega)⟩
      · simp [checkFaces,valid] at ok

theorem count_keep {N p : Nat} (small : p<N) (w : List Nat) :
    segOccurrences (fun q => q==p) (w.filter (old N))=segOccurrences (fun q => q==p) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x<N
    · rw [filter_yes h]
      simp only [segOccurrences,ih]
    · have ne : (x==p)=false := by
        have n : x≠p := by omega
        simp [n]
      rw [filter_no h,ih]
      simp [segOccurrences,ne]

theorem split_at (w : List Nat) (k : Nat) :
    segOccurrences (old (k+1)) w=segOccurrences (old k) w+segOccurrences (fun q => q==k) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have term : (if old (k+1) x then 1 else 0 : Nat)=(if old k x then 1 else 0)+(if (x==k) then 1 else 0) := by
      by_cases a : x<k
      · have b : x<k+1 := by omega
        have c : x≠k := by omega
        simp [old,a,b,c]
      · by_cases c : x=k
        · have b : x<k+1 := by omega
          simp [old,c]
        · have b : ¬x<k+1 := by omega
          simp [old,a,b,c]
    simp only [segOccurrences,ih]
    rw [term]
    omega

theorem below (w : List Nat) (k : Nat) (once : ∀ p, p<k → segOccurrences (fun q => q==p) w=1) :
    segOccurrences (old k) w=k := by
  induction k with
  | zero => exact zero_hits (fun a _ => by simp [old])
  | succ k ih =>
    rw [split_at,ih (fun p hp => once p (by omega)),once k (by omega)]

theorem width (N : Nat) (w : List Nat) : (w.filter (old N)).length=segOccurrences (old N) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x<N
    · have yes : old N x=true := decide_eq_true h
      rw [filter_yes h,List.length_cons,ih]
      simp only [segOccurrences,yes,ite_true]
      omega
    · have no : old N x=false := decide_eq_false h
      rw [filter_no h,ih]
      simp [segOccurrences,no]

#print axioms face
#print axioms faces
#print axioms keep_flat
#print axioms below
#print axioms width
end KT84.Bypass
