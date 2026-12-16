import Height87

namespace KT84.WordReceipt
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Surface
open KT84.Equivalence (rotate)
open KT84.CurlRows (rows)
open KT84.StartDown (ring kink lens)
open KT84.Down08 (renumber)
open KT84.Bottom09 (scanNames possible candidates)

/-- Build a proposed name table from positions. Collisions or out-of-range
    proposals must still pass the inverse and full decorated-word tests. -/
def table (n : Nat) (a b : Word) : Array Nat :=
  (a.zip b).foldl (fun acc v => acc.setIfInBounds (v.1.name-1) v.2.name) (Array.replicate n 0)

def image (a : Array Nat) (k : Nat) := a[k-1]?.getD 0

def check (d : Diagram) (w : Word) (cut : Nat) : Bool :=
  let a := rotate (decode d) cut
  let f := image (table (crossings d) a w)
  let g := image (table (crossings d) w a)
  decide (w.length=2*crossings d) &&
    decide (a.map (renamed f)=w) && a.all (fun t => decide (g (f t.name)=t.name))

theorem view {d : Diagram} {w : Word} {k : Nat} (ok : check d w k=true) : View d w := by
  let a := rotate (decode d) k
  let f := image (table (crossings d) a w)
  let g := image (table (crossings d) w a)
  change ((decide (w.length=2*crossings d) && decide (a.map (renamed f)=w)) &&
    a.all (fun t => decide (g (f t.name)=t.name)))=true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have turn := Orbit.cut ((decode d).take k) ((decode d).drop k)
  rw [List.take_append_drop] at turn
  refine ⟨turn.chain ?_,ok.1.1⟩
  change Orbit a w
  rw [←ok.1.2]
  exact Orbit.relabel a f (fun u hu v hv eq =>
    (ok.2 u hu).symm.trans ((congrArg g eq).trans (ok.2 v hv)))

theorem same {d e : Diagram} {k : Nat} (cost : crossings d=crossings e)
    (ok : check d (decode e) k=true) : Same d e := ⟨(view ok).1,cost⟩

theorem root {w : Word} {k : Nat} (ok : check d84 w k=true) : KT84.MarkedDown.Wanted rows w := by
  intro dst _ actual
  have v := view ok
  exact KT84.Guarded.carry (KT84.Guarded.start rows) dst.property
    ⟨v.1.chain actual.1.sym,by have h := v.2; have t := actual.2; omega⟩

theorem curl {d : Diagram} {w : Word} {k : Nat} (one : KT84.RootCurl.Curl85 d)
    (ok : check d w k=true) : KT84.MarkedDown.Wanted rows w := by
  intro dst _ actual
  have v := view ok
  have eq : Same dst.val d := ⟨actual.1.chain v.1.sym,by have h := v.2; have t := actual.2; omega⟩
  obtain ⟨j,p,h,atJ⟩ := one
  exact KT84.CurlRows.enter (x:=dst) ⟨j,p,h,KT84.Equivalence.same_trans eq atJ⟩

theorem adequate {w : Word} {pairs : List (Nat × Nat)} (ok : scanNames w pairs=true)
    (ends : ∀ p∈pairs, KT84.MarkedDown.Wanted rows (erase p.1 p.2 w)) :
    KT84.MarkedDown.Adequate rows w := by
  intro e he bad
  have yes : possible w e=true := by
    rcases bad with k|⟨j,hj,z⟩
    · simp [possible,k]
    · have j' : j∈candidates w := List.mem_filter.mpr ⟨hj,decide_eq_true z.2.1⟩
      have any : ((candidates w).any fun j => decide (lens e j))=true :=
        List.any_eq_true.mpr ⟨j,j',decide_eq_true z⟩
      simp [possible,z.1,any]
  have hit := List.all_eq_true.mp ok e he
  have mem : (e.1.name,e.2.name)∈pairs := by simpa [yes] using hit
  exact (KT84.MarkedDown.equiv rows (renumber w _ _)).mpr (ends _ mem)

#print axioms view
#print axioms same
#print axioms root
#print axioms curl
#print axioms adequate
end KT84.WordReceipt
