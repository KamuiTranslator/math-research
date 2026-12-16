import GapChart

namespace KT84.GapSites
open H7.Raw H7.Raw.Local KT84.StartDown KT84.GapChart
open KT84.RootShadow (endsKey)
open KT84.ShadowEdges (names arc)
open KT84.FaceLabels (pair)

theorem pair_sym {n : Nat × Nat} {a b : Nat} (h : pair n a b) : pair n b a :=
  h.elim Or.inr Or.inl

theorem key {e : Arc} {a b : Nat} (h : pair (names e) a b) : endsKey e=(min a b,max a b) := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · change e.1.name=a at l
    change e.2.name=b at r
    change (min e.1.name e.2.name,max e.1.name e.2.name)=(min a b,max a b)
    rw [l,r]
  · change e.1.name=b at l
    change e.2.name=a at r
    change (min e.1.name e.2.name,max e.1.name e.2.name)=(min a b,max a b)
    rw [l,r,Nat.min_comm b a,Nat.max_comm b a]

theorem key_unique {α β : Type} (f : α → β) {xs : List α} (h : (xs.map f).Nodup)
    {x y : α} (hx : x∈xs) (hy : y∈xs) (same : f x=f y) : x=y := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    have flat : (f a :: xs.map f).Nodup := h
    have hn := List.nodup_cons.mp flat
    rcases List.mem_cons.mp hx with rfl|inX <;> rcases List.mem_cons.mp hy with rfl|inY
    · rfl
    · exact (hn.1 (by rw [same]; exact List.mem_map_of_mem inY)).elim
    · exact (hn.1 (by rw [← same]; exact List.mem_map_of_mem inX)).elim
    · exact ih hn.2 inX inY

theorem old_pair {c : Chart} {e : Arc} {a b : Nat} (he : e∈ring c.word) (ha : a≤84) (hb : b≤84)
    (p : pair (names e) a b) : e∈ring (decode d84) ∧ c.fill e=[] := by
  rcases p with ⟨l,r⟩|⟨l,r⟩
  · exact old_edge he (by rw [show e.1.name=a from l]; exact ha) (by rw [show e.2.name=b from r]; exact hb)
  · exact old_edge he (by rw [show e.1.name=b from l]; exact hb) (by rw [show e.2.name=a from r]; exact ha)

theorem new_pair {c : Chart} {e : Arc} {a b : Nat} (he : e∈ring c.word) (ha : 84<a) (hb : 84<b)
    (p : pair (names e) a b) : c.owner a=c.owner b := by
  rcases p with ⟨l,r⟩|⟨l,r⟩
  · exact (congrArg c.owner l).symm.trans ((inner_edge he (by rw [show e.1.name=a from l]; exact ha) (by rw [show e.2.name=b from r]; exact hb)).trans (congrArg c.owner r))
  · exact (congrArg c.owner r).symm.trans ((inner_edge he (by rw [show e.1.name=b from l]; exact hb) (by rw [show e.2.name=a from r]; exact ha)).symm.trans (congrArg c.owner l))

theorem no_old_kink {c : Chart} {e : Arc} (he : e∈ring c.word) (h : kink e) :
    84<e.1.name ∧ 84<e.2.name := by
  change e.1.name=e.2.name at h
  by_cases bound : e.1.name≤84
  · exact ((old_names (old_edge he bound (by omega)).1).2.2 h).elim
  · exact ⟨by omega,by omega⟩

theorem no_old_lens {c : Chart} {e j : Arc} (he : e∈ring c.word) (hj : j∈ring c.word) (h : lens e j) :
    84<e.1.name ∧ 84<e.2.name := by
  let a := e.1.name
  let b := e.2.name
  have p : pair (names j) a b := by
    rcases h.2.2.2.2 with h'|h' <;> rcases h' with ⟨l,r⟩ <;>
      first | exact .inl ⟨l.symm,r.symm⟩ | exact .inr ⟨r.symm,l.symm⟩
  by_cases ha : a≤84
  · by_cases hb : b≤84
    · exact (KT84.RootSites.root_forbidden _ (old_edge he ha hb).1
        (.inr ⟨j,(old_pair hj ha hb p).1,h⟩)).elim
    · have e' := mixed he ha (by omega : 84<b) (.inl ⟨rfl,rfl⟩)
      have j' := mixed hj ha (by omega : 84<b) p
      have eq := e'.2.2.2.trans j'.2.2.2.symm
      subst j
      exact (h.2.2.1 rfl).elim
  · by_cases hb : b≤84
    · have e' := mixed he hb (by omega : 84<a) (.inr ⟨rfl,rfl⟩)
      have j' := mixed hj hb (by omega : 84<a) (pair_sym p)
      have eq := e'.2.2.2.trans j'.2.2.2.symm
      subst j
      exact (h.2.2.1 rfl).elim
    · exact ⟨by omega,by omega⟩

/-- An occupied old gap cannot also supply an empty edge with the same old labels. -/
theorem one_new {c : Chart} {e f g : Arc} {a b n : Nat}
    (eh : e∈ring c.word) (fh : f∈ring c.word) (gh : g∈ring c.word)
    (al : a≤84) (bl : b≤84) (nh : 84<n) (ab : a≠b)
    (en : pair (names e) a n) (fn : pair (names f) b n) (go : pair (names g) a b) : False := by
  have A := mixed eh al nh en
  have B := mixed fh bl nh fn
  have G := old_pair gh al bl go
  let old := c.owner n
  have matchKey : endsKey old=(min a b,max a b) := by
    apply key
    rcases A.2.2.1 with l|l <;> rcases B.2.2.1 with r|r
    · exact (ab (l.trans r.symm)).elim
    · exact .inl ⟨l.symm,r.symm⟩
    · exact .inr ⟨r.symm,l.symm⟩
    · exact (ab (l.trans r.symm)).elim
  have identical := key_unique endsKey KT84.RootShadow.root_simple A.1 G.1
    (matchKey.trans (key go).symm)
  exact A.2.1 (identical.symm ▸ G.2)

/-- An old label meets a given occupied gap through at most one directed edge. -/
theorem two_new {c : Chart} {e f g : Arc} {a n m : Nat}
    (eh : e∈ring c.word) (fh : f∈ring c.word) (gh : g∈ring c.word)
    (al : a≤84) (nh : 84<n) (mh : 84<m) (nm : n≠m)
    (en : pair (names e) a n) (fn : pair (names f) a m) (new : pair (names g) n m) : False := by
  have A := mixed eh al nh en
  have B := mixed fh al mh fn
  have own := new_pair gh nh mh new
  have eq : e=f := A.2.2.2.trans ((congrArg (fun o => boundary c o a) own).trans B.2.2.2.symm)
  subst f
  rcases en with h|h <;> rcases fn with j|j <;> grind [names]

theorem monochrome {c : Chart} {e f g : Arc} {a b n : Nat}
    (eh : e∈ring c.word) (fh : f∈ring c.word) (gh : g∈ring c.word)
    (distinct : [a,b,n].Nodup)
    (ef : pair (names e) a b) (fg : pair (names f) b n) (ge : pair (names g) n a) :
    (a≤84 ∧ b≤84 ∧ n≤84) ∨
    (84<a ∧ 84<b ∧ 84<n ∧ c.owner a=c.owner b ∧ c.owner b=c.owner n) := by
  have AB : a≠b := fun same => (List.nodup_cons.mp distinct).1 (by simp [same])
  have AN : a≠n := fun same => (List.nodup_cons.mp distinct).1 (by simp [same])
  have BN : b≠n := fun same => (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (by simp [same])
  by_cases A : a≤84 <;> by_cases B : b≤84 <;> by_cases N : n≤84
  · exact .inl ⟨A,B,N⟩
  · exact (one_new gh fh eh A B (by omega) AB (pair_sym ge) fg ef).elim
  · exact (one_new eh fh gh A N (by omega) AN ef (pair_sym fg) (pair_sym ge)).elim
  · exact (two_new eh gh fh A (by omega) (by omega) BN ef (pair_sym ge) fg).elim
  · exact (one_new eh gh fh B N (by omega) BN (pair_sym ef) ge fg).elim
  · exact (two_new eh fh gh B (by omega) (by omega) AN (pair_sym ef) fg (pair_sym ge)).elim
  · exact (two_new gh fh eh N (by omega) (by omega) AB ge (pair_sym fg) ef).elim
  · exact .inr ⟨by omega,by omega,by omega,new_pair eh (by omega) (by omega) ef,new_pair fh (by omega) (by omega) fg⟩

theorem triangle {c : Chart} {d : Diagram} (word : decode d=c.word)
    (data : KT84.LocalInventory.Occurs (KT84.Surface.diagram d)) {p q r : Nat}
    (ok : KT84.Kernel.triangle d p q r=true) :
    (∀ e∈[arc d p,arc d q,arc d r], e∈ring (decode d84) ∧ c.fill e=[]) ∨
    (∃ g, ∀ e∈[arc d p,arc d q,arc d r], 84<e.1.name ∧ 84<e.2.name ∧
      c.owner e.1.name=g ∧ c.owner e.2.name=g) := by
  obtain ⟨x,y,z,a,b,n,distinct,ef,fg,ge⟩ := KT84.NormalSide.actual_edges data ok
  rw [word] at x y z
  have fresh {e : Arc} {l r : Nat} {g : Arc} (ls : 84<l) (rs : 84<r)
      (lo : c.owner l=g) (ro : c.owner r=g) (p : pair (names e) l r) :
      84<e.1.name ∧ 84<e.2.name ∧ c.owner e.1.name=g ∧ c.owner e.2.name=g := by
    rcases p with ⟨a,b⟩|⟨a,b⟩ <;> change e.1.name=_ at a <;> change e.2.name=_ at b <;> simp_all
  rcases monochrome x y z distinct ef fg ge with ⟨sa,sb,sn⟩|⟨sa,sb,sn,ab,bn⟩
  · left
    intro e mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact old_pair x sa sb ef
    · exact old_pair y sb sn fg
    · exact old_pair z sn sa ge
  · refine .inr ⟨c.owner n,?_⟩
    intro e mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact fresh sa sb (ab.trans bn) bn ef
    · exact fresh sb sn bn rfl fg
    · exact fresh sn sa rfl (ab.trans bn) ge

#print axioms no_old_kink
#print axioms no_old_lens
#print axioms monochrome
#print axioms triangle
end KT84.GapSites
