/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AlmostEstimation

/-! # Decisions from estimated features

The loss of a correct decision is zero. Different optimal actions
may be tied. On a compact space, if each feature fiber has a common
correct action, finitely many features measured at finite precision
suffice to choose an action with uniformly small continuous loss.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B I : Type*} [Nonempty B]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}
    {f : I → Θ → ℝ} {L : Θ → B → ℝ}

/-- The quantifier order matters with ties. There must be one
action for the entire fiber, including all truths in s. -/
def CommonActionOn (f : I → Θ → ℝ) (L : Θ → B → ℝ) (s : Set Θ) :=
  ∀ x ∈ s, ∃ a, ∀ y ∈ s, (∀ j, f j x = f j y) → L y a = 0

def actionLoss (P : Sequence Θ A) (L : Θ → B → ℝ) (R : Rule A B) (n : ℕ) (x : Θ) :=
  (P n x).expect (fun w => L x (R n w))

def Acts (P : Sequence Θ A) (L : Θ → B → ℝ) (R : Rule A B) :=
  ∀ x, Tendsto (fun n => actionLoss P L R n x) atTop (𝓝 0)

def ActsUniformly (P : Sequence Θ A) (L : Θ → B → ℝ) (R : Rule A B) :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, actionLoss P L R n x ≤ ε

variable [TopologicalSpace Θ]

/-- A failed decision at a proposed measurement vector supplies
one counterexample per action. Compactness of the space of such
tuples forces a uniform positive separation by finitely many tests. -/
theorem action_decoder [CompactSpace Θ] (hf : ∀ j, Continuous (f j))
    (hl : ∀ a, Continuous (fun x => L x a)) (h : CommonActionOn f L univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset I, ∃ r > 0, ∃ d : (s → ℝ) → B, ∀ q x,
      dist q (fun j : s => f j.val x) < r → L x (d q) < ε := by
  classical
  let K := ⋂ a : B, {x : B → Θ | ε ≤ L (x a) a}
  have hk : IsCompact K := (isClosed_iInter fun a =>
    isClosed_le continuous_const ((hl a).comp (continuous_apply a))).isCompact
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let U (p : Finset I × ℕ) := {x : B → Θ | ∃ j ∈ p.1, ∃ a b,
    2 * r p.2 < dist (f j (x a)) (f j (x b))}
  have hu (p) : IsOpen (U p) := by
    simp only [U, ← exists_prop, ofPred_exists]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_iUnion fun a =>
      isOpen_iUnion fun b => isOpen_lt continuous_const
        (((hf j).comp (continuous_apply a)).dist ((hf j).comp (continuous_apply b)))
  have he : K ⊆ ⋃ p, U p := by
    intro x hx
    inhabit B
    obtain ⟨a, ha⟩ := h (x default) (mem_univ _)
    have hn : ∃ j, f j (x default) ≠ f j (x a) := by
      by_contra! hn
      have hl' : ε ≤ L (x a) a := mem_iInter.mp hx a
      exact hε.not_ge (hl'.trans_eq (ha _ (mem_univ _) hn))
    obtain ⟨j, hj⟩ := hn
    have ht : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (dist_pos.mpr hj))).exists
    exact mem_iUnion.mpr ⟨({j}, n), j, Finset.mem_singleton_self _, default, a, hn⟩
  have hm : Monotone U := by
    rintro p q hp x ⟨j, hj, a, b, hx⟩
    refine ⟨j, hp.1 hj, a, b, lt_of_le_of_lt ?_ hx⟩
    unfold r
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (by gcongr; exact hp.2)) zero_le_two
  obtain ⟨⟨s, n⟩, hn⟩ := hk.elim_directed_cover U hu he hm.directed_le
  have hh (q : s → ℝ) : ∃ a, ∀ x, dist q (fun j : s => f j.val x) < r n → L x a < ε := by
    by_contra! hd
    choose x hx hy using hd
    have hk' : x ∈ K := mem_iInter.mpr fun a => hy a
    obtain ⟨j, hj, a, b, hb⟩ := hn hk'
    have ht (a) := (dist_pi_lt_iff (hr n)).mp (hx a) ⟨j, hj⟩
    have h₁ : dist (q ⟨j,hj⟩) (f j (x a)) < r n := ht a
    have h₂ : dist (q ⟨j,hj⟩) (f j (x b)) < r n := ht b
    rw [dist_comm] at h₁
    change 2 * r n < dist (f j (x a)) (f j (x b)) at hb
    linarith only [h₁, h₂, hb, dist_triangle (f j (x a)) (q ⟨j,hj⟩) (f j (x b))]
  choose d hd using hh
  exact ⟨s, r n, hr n, d, hd⟩

/-- A pointwise regret below ε on the event of accurate measurement
turns into expected regret at most (1+M)ε for measurements failing
with probability at most ε. -/
theorem action_precision [CompactSpace Θ] (hf : ∀ j, Continuous (f j))
    (he : ∀ j, Estimable P (f j)) (hl : ∀ a, Continuous (fun x => L x a))
    (h : CommonActionOn f L univ) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x a, L x a ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Rule A B, ∀ᶠ n in atTop, ∀ x, actionLoss P L R n x ≤ (1 + M) * ε := by
  classical
  obtain ⟨s, r, hr, d, hd⟩ := action_decoder hf hl h hε
  obtain ⟨R, hR⟩ := Estimable.vector (I := s) fun j => he j.val
  refine ⟨fun n w => d (R n w), ?_⟩
  filter_upwards [hR r hr ε hε] with n hn x
  let bad := fun w => r ≤ dist (R n w) (fun j : s => f j.val x)
  have hh : (P n x).chance bad ≤ ε := hn x
  refine le_trans ?_ (show ε + M * (P n x).chance bad ≤ (1 + M) * ε by
    rw [add_mul, one_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hh hm) _)
  conv => rhs; lhs; rw [← (P n x).expect_const ε]
  rw [ProbDist.chance, ← ProbDist.expect_const_mul, ← ProbDist.expect_add]
  refine (P n x).expect_mono fun w => ?_
  dsimp only
  split
  · rw [mul_one]
    exact (hb x _).trans (le_add_of_nonneg_left hε.le)
  rename_i hw
  rw [mul_zero, add_zero]
  exact (hd (R n w) x (lt_of_not_ge hw)).le

theorem CommonActionOn.uniform [CompactSpace Θ] (h : CommonActionOn f L univ)
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable P (f j))
    (hl : ∀ a, Continuous (fun x => L x a)) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x a, L x a ≤ M) :
    ∃ R : Rule A B, ActsUniformly P L R := by
  let r (j : ℕ) := 1 / ((j : ℝ) + 1)
  choose R hR using fun j => action_precision hf he hl h hm hb (by unfold r; positivity : 0 < r j)
  obtain ⟨u, hu, ht⟩ := slow_selection hR
  have hh := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hu).const_mul (1 + M)
  rw [mul_zero] at hh
  refine ⟨fun n => R (u n) n, fun ε hε => ?_⟩
  filter_upwards [ht, hh.eventually (gt_mem_nhds hε)] with n hn hn' x
  exact (hn x).trans hn'.le

omit [TopologicalSpace Θ] [Nonempty B] in
theorem ActsUniformly.acts {R : Rule A B} (h : ActsUniformly P L R)
    (hn : ∀ x a, 0 ≤ L x a) : Acts P L R := by
  intro x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h _ (half_pos hε)] with i hi
  have hp : 0 ≤ actionLoss P L R i x :=
    Finset.sum_nonneg fun w _ => mul_nonneg ((P i x).nonneg w) (hn _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact (hi x).trans_lt (half_lt_self hε)

end Rati.Learning.Experiments
