import CutMark

namespace KT84.TwoBirth
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.CutMark
open KT84.Normal (single_cut)

theorem subparts {w : Word} (i : Nat) {x : Visit} :
    (x ∈ w.take i → x ∈ w) ∧ (x ∈ w.drop i → x ∈ w) := by
  constructor
  · intro h
    exact List.take_append_drop i w ▸ List.mem_append.mpr (.inl h)
  · intro h
    exact List.take_append_drop i w ▸ List.mem_append.mpr (.inr h)

theorem new_names {m : Nat} (p h r : Bool) {z : Visit} :
    z ∈ pair (m+1) (m+2) p h (!h) ∨ z ∈ mates (m+1) (m+2) p h (!h) r →
    z.name=m+1 ∨ z.name=m+2 := by
  cases r <;> simp [pair,mates] <;> grind

/-- Extend the support injection over both independently numbered new crossings. -/
theorem rename_new {t w : Word} {n g : Nat} {f back : Nat → Nat} (p h r : Bool)
    (eq : w=t.map (renamed f)) (inv : ∀ x ∈ t, back (f x.name)=x.name)
    (old : Bounded t n) (next : Bounded w n) :
    Orbit (addII t n 0 g p h r) (addII w n 0 g p h r) := by
  let F (x : Nat) := if x=n+1 ∨ x=n+2 then x else f x
  let G (x : Nat) := if x=n+1 ∨ x=n+2 then x else back x
  have left {x : Visit} (hx : x∈t) : ¬(x.name=n+1 ∨ x.name=n+2) := by have := old x hx; omega
  have right {x : Visit} (hx : x∈t) : ¬(f x.name=n+1 ∨ f x.name=n+2) := by
    have mem : renamed f x ∈ w := eq ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
    have cap : f x.name ≤ n := next _ mem
    omega
  have old_map : t.map (renamed F)=w := by
    rw [eq]
    apply List.map_congr_left
    intro v hv
    simp [F,renamed,left hv]
  have support {x} (hx : x∈addII t n 0 g p h r) : x.name=n+1 ∨ x.name=n+2 ∨ x∈t := by
    simp only [addII,List.take_zero,List.drop_zero,List.nil_append,List.mem_append] at hx
    rcases hx with ((l|l)|l)|l
    · grind [new_names p h r (Or.inl l)]
    · exact .inr (.inr ((subparts g).1 l))
    · grind [new_names p h r (Or.inr l)]
    · exact .inr (.inr ((subparts g).2 l))
  have recover {x} (hx : x∈addII t n 0 g p h r) : G (F x.name)=x.name := by
    rcases support hx with l|l|a
    · simp [G,F,l]
    · simp [G,F,l]
    · simp [G,F,left a,right a,inv x a]
  have map_words : (addII t n 0 g p h r).map (renamed F) = addII w n 0 g p h r := by
    cases r <;> simp [addII,pair,mates,List.map_take,List.map_drop,old_map,renamed,F]
  rw [← map_words]
  exact Orbit.relabel _ _ (fun x hx y hy he => (recover hx).symm.trans ((congrArg G he).trans (recover hy)))

theorem take_drop (a b : Word) {g : Nat} (cap : g≤a.length) :
    (a++b).take g=a.take g ∧ (a++b).drop g=a.drop g++b := by
  induction a generalizing g with
  | nil =>
    have z : g=0 := by simpa using cap
    subst g
    simp
  | cons x xs ih =>
    cases g with
    | zero => simp
    | succ g =>
      obtain ⟨l,r⟩ := ih (g:=g) (by simpa using cap)
      simp [l,r]

/-- The two added edges keep their relative forward distance after the
    first insertion point is cut to zero, including distance zero. -/
theorem front {w : Word} {i g n : Nat} (site : Gap (i+g) w) (p h r : Bool) :
    Orbit (addII w n i g p h r) (addII (w.drop i ++ w.take i) n 0 g p h r) := by
  have bounds : g ≤ (w.drop i).length := by
    simp only [List.length_drop]
    rcases site with z|z <;> omega
  let A := pair (n+1) (n+2) p h (!h)
  let B := mates (n+1) (n+2) p h (!h) r
  let rest := A ++ (w.drop i).take g ++ B ++ (w.drop i).drop g
  have turn := Orbit.cut (w.take i) rest
  obtain ⟨f,b⟩ := take_drop (w.drop i) (w.take i) bounds
  simpa only [addII,List.take_zero,List.drop_zero,List.nil_append,f,b,rest,A,B,List.append_assoc] using turn

theorem normalize {row parent high : Cell} {w : Word} {i g : Nat} (p h r : Bool)
    (idn : Same row.val parent.val) (base : Base parent.val w) (site : Gap (i+g) w)
    (birth : View high.val (addII w (crossings parent.val) i g p h r)) :
    ∃ k : Nat, k ≤ row.val.visits.length ∧ g ≤ row.val.visits.length ∧
      View high.val (addII (decode (cut row.val k)) (crossings row.val) 0 g p h r) := by
  let a := w.take i
  let b := w.drop i
  have splitW : a++b=w := List.take_append_drop _ _
  have q := (idn.1.chain base.1.1).chain (splitW ▸ Orbit.cut a b)
  obtain ⟨_,⟨l,s,src,rfl⟩,f,j,dst,back⟩ := single_cut q
  let k := l.length
  have count := congrArg List.length src
  simp only [decode,List.length_map,List.length_append] at count
  have view : decode (cut row.val k) = s++l := by simp [decoded,src,k]
  have vlen := orbit_length (idn.1.chain base.1.1)
  simp only [decode,List.length_map] at vlen
  have gb : g ≤ w.length := by rcases site with z|z <;> omega
  have low : Bounded (s++l) (crossings row.val) := by
    intro x hx
    have inOld := (KT84.Normal.cut_mem (show KT84.Normal.Cut (l++s) (s++l) from ⟨l,s,rfl,rfl⟩) _).mpr hx
    rw [← src] at inOld
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp inOld
    exact (KT84.Inventory.labels row.property z hz).2
  have hi : Bounded (b++a) (crossings row.val) := by
    intro x hx
    have inOld := (KT84.Normal.cut_mem (show KT84.Normal.Cut (a++b) (b++a) from ⟨a,b,rfl,rfl⟩) _).mpr hx
    exact idn.2.symm ▸ base.2 x (splitW ▸ inOld)
  have ren := rename_new (g:=g) p h r dst back low hi
  have first := front (n:=crossings row.val) site p h r
  rw [← idn.2] at birth
  have eq := (birth.1.chain first).chain ren.sym
  refine ⟨k,by change l.length ≤ _; omega,by omega,?_⟩
  rw [view]
  exact ⟨eq,(orbit_length (first.chain ren.sym)).symm.trans birth.2⟩

#print axioms rename_new
#print axioms front
#print axioms normalize
end KT84.TwoBirth
