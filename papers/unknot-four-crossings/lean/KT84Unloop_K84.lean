import Representative
import Uncurl

/- KT03 R19 K84. Removing the crossing of a move I keeps the sphere check.
   Only words, labels and face tables. No polygon file is imported.
   The face table is the one of KT84.Uncurl.valid; here the kink is
   brought to the end of the record and the result is brought back. -/
namespace KT84.KinkValid
open H7.Raw H7.Raw.Local KT84.Surface
open KT84.Peel (mark labelsOK sign tag)
open KT84.CutMark (cut)
open KT84.Equivalence (same_sym)
set_option maxHeartbeats 4000000

theorem cut_labels {d : Diagram} (lab : labelsOK d) (k : Nat) : labelsOK (cut d k) := by
  intro z hz
  have old : z ∈ d.visits := by
    rw [← List.take_append_drop k d.visits]
    rcases List.mem_append.mp hz with a | b
    · exact List.mem_append.mpr (Or.inr a)
    · exact List.mem_append.mpr (Or.inl b)
  exact lab z old

theorem mark_labels {d : Diagram} (lab : labelsOK d) (p h : Bool) :
    labelsOK (mark d p h) := by
  have more : crossings (mark d p h) = crossings d+1 := by simp [mark,crossings]
  have t : ∀ q, (tag (crossings d) q).natAbs = crossings d+1 := by
    intro q
    cases q <;> rfl
  intro z hz
  rw [more]
  change z ∈ d.visits ++ [tag (crossings d) p,tag (crossings d) (!p)] at hz
  rcases List.mem_append.mp hz with k | k
  · obtain ⟨a,b⟩ := lab z k
    exact ⟨a,Nat.le_succ_of_le b⟩
  · rcases List.mem_cons.mp k with k | k
    · rw [k,t]
      exact ⟨Nat.succ_pos _,Nat.le_refl _⟩
    · rcases List.mem_cons.mp k with k | k
      · rw [k,t]
        exact ⟨Nat.succ_pos _,Nat.le_refl _⟩
      · cases k

theorem mark_signs {d : Diagram} (signs : validSigns d = true) (p h : Bool) :
    validSigns (mark d p h) = true := by
  cases h <;> simpa [mark,validSigns,KT84.Peel.sign] using signs

/-- A record without crossings is the circle. -/
theorem empty {d : Diagram} (lab : labelsOK d) (zero : crossings d = 0) : d = ⟨[],[]⟩ := by
  obtain ⟨vs,hs⟩ := d
  have h : hs = [] := List.eq_nil_of_length_eq_zero zero
  subst h
  cases vs with
  | nil => rfl
  | cons z t =>
    exfalso
    have k : 0 < z.natAbs ∧ z.natAbs ≤ 0 := lab z (List.mem_cons.mpr (Or.inl rfl))
    omega

/-- KT84.CutMark.normalize for records whose validity is not yet known. -/
theorem normalize {lo hi : Diagram} (lab : labelsOK lo) {w : Word} {i : Nat} (p h : Bool)
    (bs : Base lo w) (birth : View hi (addI w (crossings lo) i p h)) :
    ∃ k, Same hi (mark (cut lo k) p h) := by
  let a := w.take i
  let b := w.drop i
  have splitW : a++b = w := List.take_append_drop _ _
  have low := bs.1.1.chain (splitW ▸ Orbit.cut a b)
  obtain ⟨_,⟨l,r,src,rfl⟩,f,g,dst,back⟩ := KT84.Normal.single_cut low
  let k := l.length
  let d := cut lo k
  refine ⟨k,?_,?_⟩
  · have data : decode d = r++l := by simp [d,KT84.CutMark.decoded,src,k]
    have bounds : Bounded (r++l) (crossings lo) := by
      intro z hz
      have v : z ∈ l++r :=
        (KT84.Normal.cut_mem (show KT84.Normal.Cut (l++r) (r++l) from ⟨l,r,rfl,rfl⟩) _).mpr hz
      rw [← src] at v
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp v
      exact (lab q hq).2
    have fresh : ∀ z ∈ b++a, z.name ≠ crossings lo+1 := by
      intro z hz
      have v :=
        (KT84.Normal.cut_mem (show KT84.Normal.Cut (a++b) (b++a) from ⟨a,b,rfl,rfl⟩) _).mpr hz
      have bound := bs.2 z (splitW ▸ v)
      omega
    have ren := KT84.CutMark.add_mark p h bounds dst back fresh
    let X := loopPair (crossings lo+1) p h
    have highView : Orbit (decode hi) (X ++ (b++a)) := by
      have orig : Orbit (decode hi) (a++(X++b)) := by
        simpa [X,a,b,addI,List.append_assoc] using birth.1
      exact List.append_assoc _ _ _ ▸ orig.chain (Orbit.cut a (X++b))
    rw [KT84.Peel.decode_mark _ _ _ (cut_labels lab k),data]
    exact (highView.chain ren.sym).chain (Orbit.cut X (r++l))
  · have size := birth.2
    rw [addI_length] at size
    have lowSize := bs.1.2
    have card : crossings (mark (cut lo k) p h) = crossings lo+1 := by
      simp [mark,cut,crossings]
    omega

/-- The crossing of a move I sits at the end of a suitable cut. -/
theorem place {hi lo : Diagram} (s : Down hi lo) (size : crossings hi = crossings lo+1)
    (lab : labelsOK lo) : ∃ k p h, Same hi (mark (cut lo k) p h) := by
  have e : Up lo hi := H7.Raw.Local.undo s
  cases e with
  | one src _ dst =>
    obtain ⟨k,t⟩ := normalize lab _ _ src dst
    exact ⟨k,_,_,t⟩
  | two src _ dst =>
    exfalso
    have a := src.1.2
    have b := dst.2
    rw [addII_length] at b
    omega

/-- Move I downward. hi need not carry its kink at any special place. -/
theorem down_one {hi lo : Diagram} (s : Down hi lo) (size : crossings hi = crossings lo+1)
    (v : Valid hi) (signs : validSigns lo = true) (lab : labelsOK lo) : Valid lo := by
  by_cases zero : crossings lo = 0
  · rw [empty lab zero]
    exact ⟨rfl,[],rfl⟩
  · obtain ⟨k,p,h,t⟩ := place s size lab
    have cs : validSigns (cut lo k) = true := signs
    have cl := cut_labels lab k
    have vm : Valid (mark (cut lo k) p h) :=
      KT84.Representative.valid v t (mark_signs cs p h) (mark_labels cl p h)
    have pos : 0 < crossings (cut lo k) := by
      have e : crossings (cut lo k) = crossings lo := rfl
      omega
    have vc : Valid (cut lo k) := KT84.Uncurl.valid vm cl pos
    exact KT84.Representative.valid vc (same_sym (KT84.CutMark.same lo k)) signs lab

#print axioms normalize
#print axioms place
#print axioms down_one
end KT84.KinkValid
