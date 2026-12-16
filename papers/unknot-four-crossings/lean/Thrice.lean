import SeedSide

/- One more kind of landing for the split curls: three curls on the root.
   Two of them give a member of the gap family with 86 crossings, so the
   third is a birth out of the lower set. Reach is left as it is. -/
namespace KT84.Thrice
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface KT84.Height87
open KT84.Equivalence (same_sym same_trans)
open KT84.Peel (mark labelsOK)
open KT84.CutMark (cut)
open KT84.GapErase (Family)
open KT84.OneStep (Born Top)
open KT84.Tops (Peak Reach Site)
open KT84.SeedSide (curl Lands)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem valid_cut {d : Diagram} (v : Valid d) (k : Nat) : Valid (cut d k) :=
  KT84.Representative.valid v (KT84.CutMark.same d k) (show validSigns (cut d k)=true from v.1)
    (KT84.CutMark.valid_labels v k)

theorem cut_rank (d : Diagram) (k : Nat) : crossings (cut d k)=crossings d := rfl

theorem curl_valid (k : Nat) (s t : Bool) : Valid (curl k s t) := by
  have n : crossings (cut d84 k)=84 := rfl
  exact KT84.Recurl.valid (valid_cut valid_start k) (by omega) s t

theorem curl_rank (k : Nat) (s t : Bool) : crossings (curl k s t)=85 := by
  have n : crossings (cut d84 k)=84 := rfl
  have e : crossings (curl k s t)=crossings (cut d84 k)+1 := KT84.Tops.mark_rank (cut d84 k) s t
  omega

/-- Two curls, the second one at gap a of the first diagram. -/
def twice (k : Nat) (s t : Bool) (a : Nat) (p h : Bool) : Diagram := mark (cut (curl k s t) a) p h

theorem twice_rank (k : Nat) (s t : Bool) (a : Nat) (p h : Bool) : crossings (twice k s t a p h)=86 := by
  have e : crossings (twice k s t a p h)=crossings (cut (curl k s t) a)+1 :=
    KT84.Tops.mark_rank (cut (curl k s t) a) p h
  have f := cut_rank (curl k s t) a
  have g := curl_rank k s t
  omega

theorem twice_valid (k : Nat) (s t : Bool) (a : Nat) (p h : Bool) : Valid (twice k s t a p h) := by
  have f := cut_rank (curl k s t) a
  have g := curl_rank k s t
  exact KT84.Recurl.valid (valid_cut (curl_valid k s t) a) (by omega) p h

theorem twice_family (k : Nat) (s t : Bool) (a : Nat) (p h : Bool) : Family (twice k s t a p h) :=
  KT84.GapBirth.marked (curl_valid k s t)
    (KT84.GapBirth.of_curl ⟨k,s,t,KT84.Kernel.same_refl _⟩) a p h

theorem born_three {table : List Row} {k a b : Nat} {s t p h q g : Bool} {y : Diagram}
    (same : Same (mark (cut (twice k s t a p h) b) q g) y) (vy : Valid y) : Born table y := by
  have vc : Valid (cut (twice k s t a p h) b) := valid_cut (twice_valid k s t a p h) b
  have rank : crossings (cut (twice k s t a p h) b)=86 := by
    rw [cut_rank]
    exact twice_rank k s t a p h
  have fam : Family (cut (twice k s t a p h) b) :=
    KT84.GapDown.same (KT84.CutMark.same (twice k s t a p h) b) (twice_family k s t a p h)
  have size := KT84.StoredFold.span vc (by omega)
  exact KT84.SeedSide.born_mark (.inl ⟨vc,fam,by omega⟩) (KT84.Inventory.labels vc) size vc same vy

/-- Accepted reasons for a landing of a split curl. -/
inductive Far (table : List Row) (peaks : List Peak) (d : Diagram) : Prop where
  | old (reach : Reach table peaks d) : Far table peaks d
  | three {k a b : Nat} {s t p h q g : Bool} (eq : mark (cut (twice k s t a p h) b) q g=d) :
      Far table peaks d

theorem land {table : List Row} {peaks : List Peak} {d y : Diagram} (far : Far table peaks d)
    (same : Same d y) (vy : Valid y) : Born table y ∨ Top (peaks.map Peak.val) y := by
  cases far with
  | old reach => exact KT84.Tops.land reach same vy
  | three eq =>
    subst eq
    exact .inl (born_three same vy)

/-- SeedSide.lands with the wider list of reasons. The conclusion is the
    same, so the result goes into SeedSide.Curls unchanged. -/
theorem lands {table : List Row} {peaks : List Peak} {d : Diagram} {sites : List Site} (reg : domain d=true)
    (ok : KT84.Tops.sideCheck d sites=true) (known : ∀ s∈sites, Far table peaks s.dest) :
    Lands table peaks d := by
  intro x y eq move
  unfold KT84.Tops.sideCheck at ok
  rw [Bool.and_eq_true] at ok
  have parts := KT84.Tops.domain_parts reg
  have vd : Valid d := KT84.Representative.valid move.1 (same_sym eq) parts.1 parts.2
  obtain ⟨e,mem,hit⟩ := KT84.RowScan.third vd (same_sym eq) ok.1 move
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have one := List.all_eq_true.mp ok.2 s hs
  unfold KT84.Tops.Site.accepted at one
  rw [Bool.and_eq_true] at one
  exact land (known s hs) (same_trans (KT84.WordReceipt.same (of_decide_eq_true one.1) one.2) hit) move.2.1

#print axioms born_three
#print axioms land
#print axioms lands
end KT84.Thrice
