import Weighted94
import Examples94
open Matrix Finset
noncomputable section
namespace W93
variable {A I D : Type} {x : A → Word I D}

theorem separated_frame (h : separated x) : frame x := by
  refine ⟨h.1, ?_⟩
  intro i j k hij hik hjk
  obtain ⟨a,ha,hb,_⟩ := h.2 _ _ _ hij hik hjk
  exact ⟨a,ha,hb⟩

theorem unique_within (h : separated x) {i j k : A} {y : Word I D}
    (hj : within x i y j) (hk : within x i y k) : j = k := by
  by_contra ne
  obtain ⟨a,ha,hb,hc⟩ := h.2 i j k hj.1 hk.1 ne
  exact hc (((hj.2 a).resolve_left (Ne.symm ha)).trans
    ((hk.2 a).resolve_left (Ne.symm hb)).symm)

theorem separated_capacity [DecidableEq D] [Fintype I] [Fintype A] (h : separated x) :
    capacity x := by
  classical
  intro i y
  by_cases hw : ∃ j, within x i y j
  · obtain ⟨j,hj⟩ := hw
    rw [Finset.sum_eq_single j]
    · rw [share,ite_eq_left hj]
      have hd : 1 ≤ distW (x i) (x j) := by
        apply Finset.card_pos.mpr
        by_contra ht
        apply hj.1
        apply h.1
        funext a
        by_contra ha
        exact ht ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
      apply (div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^distW (x i) (x j))).mpr
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hd
    · intro k _ ne
      exact ite_eq_right (fun hk => ne (unique_within h hk hj))
    · simp
  · push Not at hw
    simp [share,hw]

theorem five_endpoint (C : Matrix (Fin 5) (Word (Fin 4) (Fin 3)) ℂ) (hc : C.rank ≤ 2) :
    0 ≤ form Examples.five C :=
  weightedEndpoint _ Examples.five_frame Examples.five_capacity C hc

theorem full_not_frame {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ¬ frame (fun x : Word (Fin n) (Fin d) => x) := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; exact Nat.zero_ne_one this
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; exact Nat.zero_ne_one this
  let x : Word (Fin n) (Fin d) := fun _ => a
  let y : Word (Fin n) (Fin d) := fun i => if i = u then b else a
  let z : Word (Fin n) (Fin d) := fun i => if i = v then b else a
  have hxy : x ≠ y := fun e => hab (by simpa [x,y] using congrFun e u)
  have hxz : x ≠ z := fun e => hab (by simpa [x,z] using congrFun e v)
  have hyz : y ≠ z := fun e => hab.symm (by simpa [y,z,huv] using congrFun e u)
  intro h
  obtain ⟨i,f,g⟩ := h.2 x y z hxy hxz hyz
  by_cases hi : i = u
  · exact g (by simp [x,z,hi,huv])
  · exact f (by simp [x,y,hi])

#print axioms separated_frame
#print axioms separated_capacity
#print axioms five_endpoint
#print axioms full_not_frame
end W93
end
