import TwoExamined

namespace KT84.RootSites
open H7.Raw H7.Raw.Local KT84.Guarded KT84.StartDown
open KT84.Kernel (same_refl)
open KT84.Down08 (Adequate)
open KT84.Side07 (scan)
open KT84.Surface (Valid)

def Forbidden (w : Word) := ∀ e ∈ ring w, ¬(kink e ∨ ∃ j ∈ ring w, lens e j)

theorem no_sites (w : Word) (empty : KT84.Bottom09.scanNames w []=true) : Forbidden w := by
  intro e he site
  have yes : KT84.Bottom09.possible w e = true := by
    rcases site with k|⟨j,hj,z⟩
    · simp [KT84.Bottom09.possible,k]
    · have good : j ∈ KT84.Bottom09.candidates w := List.mem_filter.mpr ⟨hj,decide_eq_true z.2.1⟩
      have any : ((KT84.Bottom09.candidates w).any fun j => decide (lens e j)) = true :=
        List.any_eq_true.mpr ⟨j,good,decide_eq_true z⟩
      simp [KT84.Bottom09.possible,z.1,any]
  have stop := List.all_eq_true.mp empty e he
  simp [yes] at stop

set_option maxHeartbeats 18000000 in
theorem root_forbidden : Forbidden (decode d84) := no_sites _ (by decide +kernel)

set_option maxHeartbeats 18000000 in
theorem root_scan : scan d84 []=true := by decide +kernel

theorem root_down {x y : Diagram} (base : Same d84 x) (move : relation.lower x y) : False := by
  have adequate : Adequate [] (decode d84) := fun e he site => (root_forbidden e he site).elim
  have keptY := KT84.Down08.down ((KT84.Down08.orbit base.1).mp adequate) move
  have rank : crossings x=84 := base.2.symm.trans rfl
  have rise := relation.rises _ _ (relation.undo _ _ move)
  have floor := KT84.Guarded.floor keptY
  omega

theorem root_third {x y : Diagram} (base : Same d84 x) (move : relation.third x y) : False := by
  obtain ⟨_,mem,_⟩ := KT84.TwoExamined.scan_all rootCell.property (KT84.Equivalence.same_sym base) root_scan move
  exact List.not_mem_nil mem

theorem first_rise {z : Diagram} {peak : Nat} (path : PeakPath relation.move crossings d84 z peak)
    (goal : crossings z≤83) : 85≤peak := by
  by_cases cap : peak≤84
  · have same := bounded_path_stays_inside (inside:=fun x => Same d84 x) (cap:=84) (fun {x y} hx edge byBound => by
      rcases relation.casesOf _ _ edge with up|down|side
      · have rise := relation.rises _ _ up
        have n : crossings x=84 := hx.2.symm.trans rfl
        omega
      · exact (root_down hx down).elim
      · exact (root_third hx side).elim) path cap (same_refl _)
    have n : crossings z=84 := same.2.symm.trans rfl
    omega
  · omega

#print axioms root_forbidden
#print axioms root_scan
#print axioms first_rise
end KT84.RootSites
