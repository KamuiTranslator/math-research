import LocalInventory

namespace KT84.CutMark
open H7.Raw H7.Raw.Local KT84.Surface KT84.Guarded KT84.Equivalence
open KT84.Peel (mark labelsOK)
open KT84.LocalInventory (Occurs append_hits)

def cut (d : Diagram) (i : Nat) : Diagram := ⟨d.visits.drop i ++ d.visits.take i,d.hands⟩

theorem decoded (d : Diagram) (i : Nat) :
    decode (cut d i) = (decode d).drop i ++ (decode d).take i := by
  simp [cut,decode,List.map_drop,List.map_take]

theorem same (d : Diagram) (i : Nat) : Same d (cut d i) := by
  refine ⟨?_,rfl⟩
  rw [decoded]
  have e := Orbit.cut ((decode d).take i) ((decode d).drop i)
  rw [List.take_append_drop] at e
  exact e

theorem valid_labels {d : Diagram} (v : Valid d) (i : Nat) : labelsOK (cut d i) := by
  intro z hz
  have old : z ∈ d.visits := by
    rw [← List.take_append_drop i d.visits]
    rcases List.mem_append.mp hz with a|b
    · exact List.mem_append.mpr (.inr a)
    · exact List.mem_append.mpr (.inl b)
  exact KT84.Inventory.labels v z old

theorem incidence (d : Diagram) (i : Nat) (data : Occurs (diagram d)) : Occurs (diagram (cut d i)) := by
  let xs := (diagram d).visits.take i
  let ys := (diagram d).visits.drop i
  have original : xs++ys=(diagram d).visits := List.take_append_drop _ _
  have turned : (diagram (cut d i)).visits = ys++xs := by simp [diagram,cut,xs,ys,List.map_drop,List.map_take]
  have back {z} (h : z ∈ (diagram (cut d i)).visits) : z ∈ (diagram d).visits := by
    rw [turned] at h
    rw [← original]
    rcases List.mem_append.mp h with l|r
    · exact List.mem_append.mpr (.inr l)
    · exact List.mem_append.mpr (.inl r)
  constructor
  · exact fun z h => data.labels z (back h)
  · intro z h s
    have one := data.once z (back h) s
    rw [← original,append_hits] at one
    rw [turned,append_hits,Nat.add_comm]
    exact one

theorem signed {d : Diagram} (v : Valid d) (i : Nat) (s h : Bool) :
    validSigns (mark (cut d i) s h)=true := by
  have signs := v.1
  cases h <;> simpa [mark,cut,validSigns,KT84.Peel.sign] using signs

theorem add_mark {t w : Word} {f g : Nat → Nat} {n m : Nat} (p h : Bool)
    (bound : Bounded t n) (dst : w=t.map (renamed f)) (back : ∀ z ∈ t, g (f z.name)=z.name)
    (fresh : ∀ z ∈ w, z.name ≠ m) :
    Orbit (loopPair (n+1) p h ++ t) (loopPair m p h ++ w) := by
  let L := loopPair (n+1) p h
  let F (k : Nat) := if k=n+1 then m else f k
  have pre {v} (hv : v ∈ t) : v.name ≠ n+1 := by have := bound v hv; omega
  have post {v} (hv : v ∈ t) : f v.name ≠ m := by
    have target : renamed f v ∈ w := dst ▸ List.mem_map.mpr ⟨v,hv,rfl⟩
    exact fresh _ target
  have inv {v} (hv : v ∈ L) : v.name=n+1 := by
    simp [L,loopPair] at hv
    rcases hv with rfl|rfl <;> rfl
  have inject (x : Visit) (hx : x ∈ L++t) (y : Visit) (hy : y ∈ L++t)
      (eq : F x.name = F y.name) : x.name=y.name := by
    rcases List.mem_append.mp hx with lx|lx <;> rcases List.mem_append.mp hy with ly|ly
    · exact (inv lx).trans (inv ly).symm
    · simp [F,inv lx,pre ly] at eq
      exact (post ly eq.symm).elim
    · simp [F,pre lx,inv ly] at eq
      exact (post lx eq).elim
    · simp [F,pre lx,pre ly] at eq
      exact (back x lx).symm.trans ((congrArg g eq).trans (back y ly))
  have moved : t.map (renamed F) = t.map (renamed f) := by
    apply List.map_congr_left
    intro z hz
    simp [renamed,F,pre hz]
  have word : (L++t).map (renamed F) = loopPair m p h ++ w := by
    rw [List.map_append,moved,dst]
    simp [L,loopPair,F,renamed]
  have link : Orbit (L++t) (loopPair m p h ++ w) := word ▸ Orbit.relabel (L++t) F inject
  exact link

/-- Every actual RI birth over a guarded copy of a stored row admits a
    representative with the original row's own dense labels, cut once
    and followed by the new pair. No intermediate validity transport. -/
theorem normalize {row parent high : Cell} (sameRow : Same row.val parent.val)
    {w : Word} {i : Nat} (p h : Bool) (bs : Base parent.val w)
    (birth : View high.val (addI w (crossings parent.val) i p h)) :
    ∃ k : Nat, k ≤ row.val.visits.length ∧ Same high.val (mark (cut row.val k) p h) := by
  let a := w.take i
  let b := w.drop i
  have splitW : a++b=w := List.take_append_drop _ _
  have low := (sameRow.1.chain bs.1.1).chain (splitW ▸ Orbit.cut a b)
  obtain ⟨_,⟨l,r,src,rfl⟩,f,g,dst,back⟩ := KT84.Normal.single_cut low
  let k := l.length
  let d := cut row.val k
  have len : k ≤ row.val.visits.length := by
    have total := congrArg List.length src
    simp [decode] at total
    change l.length ≤ _
    omega
  refine ⟨k,len,?_,?_⟩
  · have data : decode d = r++l := by simp [d,decoded,src,k]
    have bounds : Bounded (r++l) (crossings row.val) := by
      intro z hz
      have v : z ∈ l++r := (KT84.Normal.cut_mem (show KT84.Normal.Cut (l++r) (r++l) from ⟨l,r,rfl,rfl⟩) _).mpr hz
      rw [← src] at v
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp v
      exact (KT84.Inventory.labels row.property q hq).2
    have fresh : ∀ z ∈ b++a, z.name ≠ crossings parent.val+1 := by
      intro z hz
      have v := (KT84.Normal.cut_mem (show KT84.Normal.Cut (a++b) (b++a) from ⟨a,b,rfl,rfl⟩) _).mpr hz
      have bound := bs.2 z (splitW ▸ v)
      omega
    have ren := add_mark p h bounds dst back fresh
    let X := loopPair (crossings parent.val+1) p h
    let Y := loopPair (crossings row.val+1) p h
    have highView : Orbit (decode high.val) (X ++ (b++a)) := by
      have orig : Orbit (decode high.val) (a++(X++b)) := by simpa [X,a,b,addI,List.append_assoc] using birth.1
      exact List.append_assoc _ _ _ ▸ orig.chain (Orbit.cut a (X++b))
    rw [KT84.Peel.decode_mark _ _ _ (valid_labels row.property k),data]
    exact (highView.chain ren.sym).chain (Orbit.cut Y (r++l))
  · have size := birth.2
    rw [addI_length] at size
    have lowSize := bs.1.2
    have idn := sameRow.2
    change crossings high.val = (mark (cut row.val k) p h).hands.length
    simp only [mark,cut,List.length_append,List.length_cons,List.length_nil]
    change crossings high.val = crossings row.val + 1
    omega

#print axioms same
#print axioms incidence
#print axioms signed
#print axioms normalize
end KT84.CutMark
