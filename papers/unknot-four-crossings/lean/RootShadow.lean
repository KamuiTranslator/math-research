import NormalSide

namespace KT84.RootShadow
open H7.Raw H7.Raw.Local KT84.Guarded KT84.Kernel KT84.Surface KT84.StartDown
open KT84.LensAtMark (old)
open KT84.ShadowBigon (Shadow sides)
open KT84.CutMark (cut)
open KT84.Peel (mark)

def endsKey (e : Arc) := (min e.1.name e.2.name,max e.1.name e.2.name)
def Simple (w : Word) := ((ring w).map endsKey).Nodup

theorem simple_cut (l r : Word) : Simple (l++r) ↔ Simple (r++l) := by
  cases l with
  | nil => simp
  | cons a l =>
    cases r with
    | nil => simp
    | cons b r =>
      unfold Simple
      rw [ring_split a b l r,ring_split b a r l,List.map_append,List.map_append]
      exact List.perm_append_comm.nodup_iff

theorem separated {a b : Visit} {w : Word} (ok : Simple (old a b w)) : ¬Shadow a b w := by
  intro sh
  obtain ⟨_,j,hj,ends⟩ := sh
  have ringed : ring (old a b w) = sides w a b ++ [(a,b)] := by
    change trail b ((w++[a])++[b]) = _
    rw [List.append_assoc]
    exact trail_split b a w [b]
  have eq : endsKey j=endsKey (a,b) := by
    rcases ends with ⟨le,ri⟩|⟨le,ri⟩ <;> change j.1.name=_ at le <;> change j.2.name=_ at ri <;>
      simp [endsKey,le,ri,Nat.min_comm,Nat.max_comm]
  unfold Simple at ok
  rw [ringed,List.map_append] at ok
  have rot := List.perm_append_comm.nodup_iff.mp ok
  change (endsKey (a,b)::(sides w a b).map endsKey).Nodup at rot
  exact (List.nodup_cons.mp rot).1 (eq ▸ List.mem_map_of_mem hj)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem root_simple : Simple (decode d84) := by
  unfold Simple
  decide +kernel

theorem gap {k : Nat} {a b : Visit} {w : Word} (data : decode (cut d84 k)=old a b w) : ¬Shadow a b w := by
  apply separated
  rw [← data,KT84.CutMark.decoded]
  apply (simple_cut _ _).mp
  simpa only [List.take_append_drop] using root_simple

#print axioms simple_cut
#print axioms separated
#print axioms root_simple
#print axioms gap
end KT84.RootShadow
