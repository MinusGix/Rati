/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ForecastLimit

/-!
# Arbitrarily slow growth of the output alphabet suffices

For any sequence on a fixed finite state space, a large enough
alphabet works uniformly over all sensors. Conversely, if every
fixed forecast count gives positive limiting loss the number of
labels has to tend to infinity, even with randomization.
-/

noncomputable section
namespace Rati.Learning.Channel.Forecast
open Set Rati.Math DecisionTest Filter
open scoped Topology

variable {Θ M D Y : Type} [Fintype Θ] [Fintype M] [Fintype D] [Fintype Y]
  [Nonempty M] [Nonempty D] (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ)

/-- Reuse each of the old forecasts, ignoring surplus names. -/
theorem enlarge (a : Fintype.card M ≤ Fintype.card D) (C : M → ProbDist Θ ℝ) :
    budget π K D ≤ distortion π K C := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le a
  let U := C ∘ Function.invFun j
  refine (least π K U).trans (ProbDist.expect_mono _ fun y => ?_)
  obtain ⟨i, e⟩ := finMin_exists fun m => error (C m) (K.reversal π y).prob
  rw [nearest, nearest, e]
  refine (finMin_le _ (j i)).trans_eq ?_
  simp only [U, Function.comp_apply, Function.leftInverse_invFun j.injective i]

theorem antitone (a : Fintype.card M ≤ Fintype.card D) :
    budget π K D ≤ budget π K M := by
  obtain ⟨C, e⟩ := (minimum π K M).1
  exact (enlarge _ _ a C).trans_eq e

/-- One finite list covers the whole probability simplex. -/
theorem cover (Θ : Type) [Fintype Θ] [Nonempty Θ] {ε : ℝ} (a : 0 < ε) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (C : D → ProbDist Θ ℝ),
      ∀ p : ProbDist Θ ℝ, nearest C p.prob ≤ ε := by
  classical
  let U (q : ProbDist Θ ℝ) := {p : Simplex Θ | error q p.1 < ε}
  have o (q) : IsOpen (U q) := by
    apply isOpen_lt _ continuous_const
    exact (continuous_finsetSum _ fun i _ =>
      ((continuous_simplex_apply i).sub continuous_const).pow 2).div_const _
  have h : univ ⊆ ⋃ q, U q := by
    intro p _
    let q : ProbDist Θ ℝ := ⟨p.1, p.2.1, p.2.2⟩
    exact mem_iUnion.mpr ⟨q, ((error_zero q q).mpr rfl).trans_lt a⟩
  obtain ⟨T, e⟩ := isCompact_univ.elim_finite_subcover U o h
  have v (p : ProbDist Θ ℝ) : ∃ q ∈ T, error q p.prob < ε := by
    obtain ⟨r, h, u⟩ := mem_iUnion₂.mp (e (mem_univ (⟨p.prob, p.nonneg, p.sum_eq_one⟩ : Simplex Θ)))
    exact ⟨r, h, u⟩
  obtain ⟨q, u, _⟩ := v ProbDist.uniform
  have _ : Nonempty T := ⟨⟨q, u⟩⟩
  refine ⟨T, inferInstance, inferInstance, Subtype.val, fun p => ?_⟩
  obtain ⟨r, l, k⟩ := v p
  exact (finMin_le _ (⟨r, l⟩ : T)).trans k.le

variable {Z B : ℕ → Type} [∀ n, Fintype (Z n)] [∀ n, Fintype (B n)]
    [∀ n, Nonempty (B n)] (F : ∀ n, Channel Θ (Z n) ℝ)

theorem grows [Nonempty Θ] (h : Tendsto (fun n => Fintype.card (B n)) atTop atTop) :
    Tendsto (fun n => budget π (F n) (B n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ a => Eventually.of_forall fun n => a.trans_le (budget_nonneg _ _ _),
    fun ε e => ?_⟩
  obtain ⟨D, _, _, C, t⟩ := cover Θ (half_pos e)
  filter_upwards [h.eventually (eventually_ge_atTop (Fintype.card D))] with n k
  refine (enlarge π (F n) k C).trans_lt (lt_of_le_of_lt ?_ (half_lt_self e))
  exact (ProbDist.expect_mono _ (fun _ => t _)).trans_eq (ProbDist.expect_const _ _)

variable [Nonempty Θ] [∀ n, Nonempty (Z n)]

theorem enough [∀ n, DecidableEq (B n)]
    (h : Tendsto (fun n => Fintype.card (B n)) atTop atTop) :
    ∃ d : ∀ n, Z n → B n, RetainsValues F (fun n => ofDet (d n)) := by
  have p (i : Θ) : 0 < ProbDist.uniform (R := ℝ) i := by rw [ProbDist.uniform_apply]; positivity
  exact sufficient_limit p (grows _ _ h)

theorem necessary {G : ∀ n, Channel (Z n) (B n) ℝ} (a : RetainsValues F G)
    (h : ∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ budget π (F n) (Fin (m + 1))) :
    Tendsto (fun n => Fintype.card (B n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  obtain ⟨ε, e, l⟩ := h m
  filter_upwards [l, a.eventually (gt_mem_nhds e)] with n hn v
  by_contra! c
  have k : Fintype.card (B n) ≤ Fintype.card (Fin (m + 1)) := by rw [Fintype.card_fin]; omega
  exact v.not_ge (hn.trans ((antitone _ _ k).trans (obstruction π _ (G n))))

end Rati.Learning.Channel.Forecast
