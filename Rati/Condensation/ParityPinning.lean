/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBalance
import Rati.Condensation.ParityImprovement
import Rati.Condensation.ParityTransport

/-!
# A scalar pinning equation without a search box

Start at bias zero and apply the same inverse twice at the AND budget.
The resulting three-label entropy plus half the flip entropy equals one
bit at exactly one noise level in the entire interval (0, 1/2).
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set TwoReader

variable (n : Noise)

/-- Compare the balanced message entropy plus the AND budget with one bit. -/
def pinning :=
  let t := binEntropy n.p / 2
  entropy n.p (firstMark n t) (secondMark n t) + t - log 2

theorem pinning_eq :
    pinning n = balancedInfo n (binEntropy n.p / 2) - (log 2 - binEntropy n.p) := by
  unfold pinning balancedInfo
  ring

theorem pinning_remaining :
    pinning n = binEntropy n.p / 2 - remaining n (binEntropy n.p / 2) := by
  rw [pinning_eq, remaining_eq n (end_mem n)]
  ring

/-- The balanced message entropy at the AND budget cannot fall as
noise rises. The residual increases by at least the budget increase. -/
theorem pinning_growth {m : Noise} (up : n.p ≤ m.p) :
    (binEntropy m.p - binEntropy n.p) / 2 ≤ pinning m - pinning n := by
  rw [pinning_remaining,pinning_remaining]
  linarith only [remaining_end_le n up]

theorem pinning_strict {m : Noise} (up : n.p < m.p) : pinning n < pinning m := by
  have h := binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨m.pos.le,by linarith [m.small]⟩ up
  exact sub_pos.mp ((half_pos (sub_pos.mpr h)).trans_le (pinning_growth n up.le))

/-- The critical flip probability as an admissible noise model. -/
def crossingNoise : Noise :=
  ⟨star.p,by linarith [star.hp.1],by linarith [star.hp.2]⟩

theorem marks_at_star (h : n.p = star.p) :
    firstMark n (binEntropy n.p / 2) = star.q ∧ secondMark n (binEntropy n.p / 2) = star.r := by
  have q : star.q ∈ Icc (0 : ℝ) 1 := ⟨by linarith [star.hq.1],by linarith [star.hq.2]⟩
  have r : star.r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [star.hr.1],by linarith [star.hr.2]⟩
  have b : side n.p star.q = binEntropy n.p / 2 := by rw [h, star.costs.2.1]
  have a : left n.p star.q star.r = binEntropy n.p / 2 := by rw [h, star.costs.1]
  obtain ⟨l,k⟩ := marks_le n (end_mem n) q r b.le a.le
  have x : firstMark n (binEntropy n.p / 2) = star.q :=
    le_antisymm ((fill_le_iff n (end_mem n) zero_lt_one q).mpr (by rw [left_zero,b])) l
  have y : secondMark n (binEntropy n.p / 2) = star.r :=
    le_antisymm ((fill_le_iff n (end_mem n) (first_spec n (end_mem n)).1.2 r).mpr
      (by rw [x,a])) k
  exact ⟨x,y⟩

private theorem at_star (h : n.p = star.p) : pinning n = 0 := by
  obtain ⟨x,y⟩ := marks_at_star n h
  rw [pinning_remaining,remaining,x,y,h,star.costs.2.2,sub_self]

/-- The threshold residual controls the error in flip entropy. -/
theorem pinning_error : |binEntropy n.p - binEntropy star.p| ≤ 2 * |pinning n| := by
  have eq := at_star crossingNoise rfl
  have h : crossingNoise.p = star.p := rfl
  rcases le_total n.p crossingNoise.p with low | high
  · have k := pinning_growth n low
    have l := binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le,by linarith [n.small]⟩
      ⟨crossingNoise.pos.le,by linarith [crossingNoise.small]⟩ low
    rw [h] at l k
    rw [abs_of_nonpos (sub_nonpos.mpr l)]
    linarith only [eq,k,neg_le_abs (pinning n)]
  · have k := pinning_growth crossingNoise high
    have l := binEntropy_strictMonoOn.monotoneOn
      ⟨crossingNoise.pos.le,by linarith [crossingNoise.small]⟩
      ⟨n.pos.le,by linarith [n.small]⟩ high
    rw [h] at l k
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    linarith only [eq,k,le_abs_self (pinning n)]

/-- No restriction on p other than the noise model itself. -/
theorem pinning_sign :
    (pinning n < 0 ↔ n.p < star.p) ∧ (pinning n = 0 ↔ n.p = star.p) ∧
    (0 < pinning n ↔ star.p < n.p) := by
  have eq := at_star crossingNoise rfl
  rcases lt_trichotomy n.p star.p with h | h | h
  · have lt := (pinning_strict n (m := crossingNoise) h).trans_eq eq
    simp [lt,lt.ne,lt.not_gt,h,h.ne,h.not_gt]
  · simp [at_star n h,h]
  · have lt := eq.symm.trans_lt (pinning_strict crossingNoise (m := n) h)
    simp [lt,lt.ne',lt.not_gt,h,h.ne',h.not_gt]

/-- The crossing is the unique noise where spending both AND budgets
gives a message whose entropy plus the budget is one bit. -/
theorem unique_crossing : ∃! m : Noise, pinning m = 0 := by
  refine ⟨crossingNoise,at_star crossingNoise rfl,?_⟩
  rintro ⟨p,h,k⟩ eq
  have same : p = star.p := (pinning_sign _).2.1.mp eq
  subst p
  rfl

/-- At and above the crossing the scalar equation pins a unique score. -/
theorem pin_iff : (∃! t, Pinned n t) ↔ star.p ≤ n.p := by
  rw [← not_lt, ← (pinning_sign n).1, not_lt, pinning_eq, sub_nonneg]
  refine ⟨?_,pin_exists n⟩
  rintro ⟨t,h,_⟩
  exact h.2.symm.trans_le ((info_strict n).monotoneOn h.1 (end_mem n) h.1.2)

theorem lower_before (low : n.p < star.p) {q r : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    binEntropy n.p / 2 < cost n.p q r := by
  by_contra! le
  have h := (budget_iff n (end_mem n)).mp ⟨q,hq,r,hr,le⟩
  exact ((pinning_sign n).1.mpr low).not_ge (by rw [pinning_eq]; exact sub_nonneg.mpr h)

namespace Pinned
variable {n} {t : ℝ} (root : Pinned n t)
include root

theorem improves (high : star.p < n.p) : t < n.target := by
  refine lt_min ?_ ?_
  · have h := (pinning_sign n).2.2.mpr high
    rw [pinning_eq,sub_pos] at h
    exact ((info_strict n).lt_iff_lt root.1 (end_mem n)).mp (root.2.trans_lt h)
  · have h := remaining_strict n (start_mem n) root.1 root.pos
    rwa [remaining_zero,(pinned_iff n root.1).mp root] at h

/-- With the priority order and positive bit fixed, equality of the
three pairwise informations is necessary and sufficient for optimality.
The mark events may be arbitrary, even empty or certain. -/
theorem optimal_iff_info {U V : Type} [Fintype U] [Fintype V]
    (μ : Law U) (ν : Law V) (u : U → Bool) (v : V → Bool) :
    let ρ := law n μ ν
    let s := priority u v
    worst ρ obs (raw obs s) = t ↔ ∀ i, ρ.H s - ρ.given s (obs i) = info ρ obs := by
  dsimp only
  rw [worst_eq]
  have hx := unit_mass μ u
  have hy := unit_mass ν v
  constructor
  · intro eq i
    obtain ⟨l,r⟩ := (root.optimal hx hy).mp eq.le
    rw [H_eq,info_eq]
    cases i
    · rw [given_left,l,r,root.costs.1]
      exact root.2
    · rw [given_right,l,r,root.costs.2.1]
      exact root.2
  · intro same
    have a := same false
    have b := same true
    rw [H_eq,given_left,info_eq] at a
    rw [H_eq,given_right,info_eq] at b
    let x := μ.mass u true
    let y := ν.mass v true
    have ha : left n.p x y = side n.p x := by unfold x y; linarith only [a,b]
    have hj : joint n.p x y = side n.p x := by unfold joint x y; linarith only [a]
    have bounds := root.sandwich hx hy
    unfold x y at ha hj
    simp only [cost,ha,hj,min_self,max_self] at bounds ⊢
    exact le_antisymm bounds.1 bounds.2

/-- Binary masks suffice at the optimum of the priority family. The
message shares exactly as much information with either report as the
reports share with one another. -/
theorem realize :
    ∃ μ ν : Law Bool, let ρ := law n μ ν
      let s := priority (id : Bool → Bool) (id : Bool → Bool)
      Decodes obs (raw obs s) ∧ worst ρ obs (raw obs s) = t ∧
        ∀ i, ρ.H s - ρ.given s (obs i) = info ρ obs := by
  obtain ⟨pos,lt,hi⟩ := root.biases
  let μ := coin (firstMark n t) pos (lt.trans hi)
  let ν := coin (secondMark n t) (pos.trans lt) hi
  have h : worst (law n μ ν) obs (raw obs (priority id id)) = t := by
    rw [worst_eq, μ.push_id, ν.push_id]
    exact root.value
  exact ⟨μ,ν,raw_decodes _ _,h,(root.optimal_iff_info μ ν id id).mp h⟩

end Pinned

/-- One formula for the better of the old solution and all priority rules,
including the region in which the balance equation has no affordable root. -/
def pinScore := sSup {t ∈ budgets n | balancedInfo n t ≤ log 2 - binEntropy n.p}

theorem Pinned.pinScore_eq {m : Noise} {t : ℝ} (root : Pinned m t) : pinScore m = t := by
  have best : IsGreatest {u ∈ budgets m | balancedInfo m u ≤ log 2 - binEntropy m.p} t :=
    ⟨⟨root.1,root.2.le⟩, fun _ hu =>
      ((info_strict m).le_iff_le hu.1 root.1).mp (hu.2.trans_eq root.2.symm)⟩
  exact best.csSup_eq

private theorem info_before (low : n.p ≤ star.p) :
    balancedInfo n (binEntropy n.p / 2) ≤ log 2 - binEntropy n.p := by
  rw [← sub_nonpos, ← pinning_eq, ← not_lt, (pinning_sign n).2.2]
  exact not_lt.mpr low

theorem pinScore_before (low : n.p ≤ star.p) : pinScore n = binEntropy n.p / 2 := by
  have best : IsGreatest {t ∈ budgets n | balancedInfo n t ≤ log 2 - binEntropy n.p}
      (binEntropy n.p / 2) := ⟨⟨end_mem n,info_before n low⟩,fun _ ht => ht.1.2⟩
  exact best.csSup_eq

theorem pinScore_pinned (high : star.p ≤ n.p) : Pinned n (pinScore n) := by
  obtain ⟨t,h,_⟩ := (pin_iff n).mpr high
  rwa [h.pinScore_eq]

/-- Bisection on the whole budget interval requires no case split in p. -/
theorem le_pinScore_iff {t : ℝ} (ht : t ∈ budgets n) :
    t ≤ pinScore n ↔ balancedInfo n t ≤ log 2 - binEntropy n.p := by
  rcases le_total n.p star.p with low | high
  · rw [pinScore_before n low]
    exact iff_of_true ht.2 (((info_strict n).monotoneOn ht (end_mem n) ht.2).trans
      (info_before n low))
  · have root := pinScore_pinned n high
    rw [← root.2, (info_strict n).le_iff_le ht root.1]

/-- The sharp score among parity-only messages and all priority rules. -/
theorem pinScore_minimum :
    IsLeast (insert n.target {t | ∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, cost n.p q r = t})
      (pinScore n) := by
  rcases le_or_gt n.p star.p with low | high
  · rw [pinScore_before n low, target_eq n (low.trans star.hp.2)]
    refine ⟨Or.inl rfl, ?_⟩
    rintro t (rfl | ⟨q,hq,r,hr,rfl⟩)
    · exact le_rfl
    rcases low.eq_or_lt with eq | lt
    · have root := pinScore_pinned n eq.ge
      exact (pinScore_before n low).ge.trans (root.lower hq hr)
    exact (lower_before n lt hq hr).le
  · have root := pinScore_pinned n high.le
    refine ⟨Or.inr ⟨_,Ico_subset_Icc_self (first_spec n root.1).1,
      _,Ico_subset_Icc_self (second_spec n root.1).1,root.value⟩,?_⟩
    rintro t (rfl | ⟨q,hq,r,hr,rfl⟩)
    · exact (root.improves high).le
    exact root.lower hq hr

end Rati.Condensation.NoisyParity.Masks.Priority
