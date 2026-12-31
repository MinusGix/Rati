/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Caution

/-!
# Geometric Averages Are Cautious

An agent has several hypotheses with weights that follow Bayes' rule. Each says what would be left
of what matters after an act: `1` if all of it, and nearly `0` after a disaster. How should the
agent combine what they say?

* **Arithmetic average.** A hypothesis with a small weight is outvoted, however bad things are if
  it is true (`average_accepts_ruin`).
* **Geometric average.** Every hypothesis has a veto that is as strong as its weight times the
  logarithm of what would be lost (`harm_le_of_weight`).

Then the following holds in every round, including the first.

* **`expected_harm_le`**: what the true hypothesis loses by the agent's act, on the logarithmic
  scale and on average, is at most the loss of a safe act divided by the starting weight of the
  truth.
* **`ruin_probability_le`**: so an act that leaves at most the part `x` is taken with a probability
  that goes to zero as `x` does.
* **`never_ruined`**: with probability at least `1 - δ` a bound of this kind holds in all rounds
  together.
* **`price_of_veto`**: a false hypothesis that warns of a disaster can stop the agent in only about
  `log M` rounds, if the disaster has the size `M` on the logarithmic scale and the outcomes tell
  the hypothesis from the truth. A warning that is twice as bad costs only a constant more.

`Caution` needs a level `δ` below which a hypothesis is no longer listened to. A geometric average
sets this level by itself, and the worse the disaster, the lower it is.

## What is not covered

One of the hypotheses has to be true. The outcomes do not depend on the act. What is left has to be
positive: a hypothesis for which an act leaves nothing at all would have a veto for ever.
`Irrationality/GeometricChoice` treats values that can fall below zero.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. One choice -/

section Choice

variable {Θ : Type*} [Fintype Θ]

/-- The logarithm of the weighted geometric average of `v`. -/
noncomputable def logAverage (w v : Θ → ℝ) : ℝ := ∑ θ, w θ * Real.log (v θ)

/-- **Every Weight Is a Veto**: let the weights add up to `1`, and let a safe act leave at least the
part `c` under every hypothesis. If the agent takes an act that is at least as good as the safe one
on geometric average, then under each hypothesis `θ` the logarithmic loss `log (1 / v θ)`, times the
weight of `θ`, is at most `log (1 / c)`. -/
theorem harm_le_of_weight {w : Θ → ℝ} (hw : ∀ θ, 0 ≤ w θ) (hw1 : ∑ θ, w θ = 1) {v safe : Θ → ℝ}
    (hv : ∀ θ, 0 < v θ ∧ v θ ≤ 1) {c : ℝ} (hc : 0 < c) (hsafe : ∀ θ, c ≤ safe θ)
    (hchoice : logAverage w safe ≤ logAverage w v) (θ : Θ) :
    w θ * Real.log (1 / v θ) ≤ Real.log (1 / c) := by
  have h1 : Real.log c ≤ logAverage w safe := by
    calc Real.log c = ∑ θ, w θ * Real.log c := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun θ _ =>
          mul_le_mul_of_nonneg_left (Real.log_le_log hc (hsafe θ)) (hw θ)
  have h2 : ∀ j, 0 ≤ w j * -Real.log (v j) := fun j =>
    mul_nonneg (hw j) (neg_nonneg.mpr (Real.log_nonpos (hv j).1.le (hv j).2))
  have h3 := Finset.single_le_sum (fun j _ => h2 j) (Finset.mem_univ θ)
  have h4 : ∑ j, w j * -Real.log (v j) = -logAverage w v := by
    simp [logAverage, Finset.sum_neg_distrib]
  rw [h4] at h3
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  linarith

/-- **An Arithmetic Average Accepts Ruin**: let the truth have a weight below `1 - c`, where `c` is
what a safe act leaves. If a risky act leaves everything under all other hypotheses, then it is
better on arithmetic average, even if it leaves nearly nothing under the truth. On geometric average
the safe act is better as soon as the risky one leaves less than `c ^ (1 / w truth)`. -/
theorem average_accepts_ruin [DecidableEq Θ] {w : Θ → ℝ} (hw1 : ∑ θ, w θ = 1)
    {truth : Θ} (ht : 0 < w truth) {c : ℝ} (hc : 0 < c) (hsmall : w truth < 1 - c) {x : ℝ}
    (hx : 0 < x) :
    let risky : Θ → ℝ := fun θ => if θ = truth then x else 1
    ∑ θ, w θ * c < ∑ θ, w θ * risky θ ∧
      (x < c ^ (1 / w truth) → logAverage w risky < logAverage w fun _ => c) := by
  intro risky
  have h1 : ∑ θ, w θ * risky θ = 1 - w truth + w truth * x := by
    have h2 : ∀ θ, w θ * risky θ = w θ - if θ = truth then w truth * (1 - x) else 0 := fun θ => by
      simp only [risky]
      split_ifs with h
      · rw [h]; ring
      · ring
    simp only [h2, Finset.sum_sub_distrib, hw1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨?_, fun hlt => ?_⟩
  · rw [h1, ← Finset.sum_mul, hw1]
    nlinarith [mul_pos ht hx]
  · have h2 : logAverage w risky = w truth * Real.log x := by
      rw [logAverage, Finset.sum_eq_single truth]
      · simp [risky]
      · intro θ _ h
        simp [risky, h]
      · exact fun h => absurd (Finset.mem_univ _) h
    have h3 : logAverage w (fun _ => c) = Real.log c := by
      rw [logAverage, ← Finset.sum_mul, hw1, one_mul]
    have h4 := Real.log_lt_log hx hlt
    rw [Real.log_rpow hc, one_div, ← div_eq_inv_mul, lt_div_iff₀ ht] at h4
    rw [h2, h3]
    linarith

end Choice

/-! ## §2. Weights that follow Bayes' rule -/

section Bayes

variable {O Θ : Type*} [Fintype O] [Fintype Θ]

/-- The weight of `θ` after the outcomes `h`, by Bayes' rule. It is the starting weight divided by
the evidence that all hypotheses together have against `θ`. -/
noncomputable def posterior (r : Θ → Chances O) (share : Θ → ℝ) (t : ℕ) (h : Fin t → O) (θ : Θ) :
    ℝ := share θ * probability (r θ) t h / ∑ j, share j * probability (r j) t h

variable {r : Θ → Chances O} {share : Θ → ℝ}

private theorem total_pos (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (θ : Θ) (t : ℕ)
    (h : Fin t → O) : 0 < ∑ j, share j * probability (r j) t h :=
  Finset.sum_pos (fun j _ => mul_pos (hs j) (probability_pos (hr j) t h)) ⟨θ, Finset.mem_univ θ⟩

theorem posterior_pos (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (t : ℕ) (h : Fin t → O)
    (θ : Θ) : 0 < posterior r share t h θ :=
  div_pos (mul_pos (hs θ) (probability_pos (hr θ) t h)) (total_pos hr hs θ t h)

theorem posterior_sum (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (θ : Θ) (t : ℕ)
    (h : Fin t → O) : ∑ j, posterior r share t h j = 1 := by
  simp only [posterior]
  rw [← Finset.sum_div, div_self (total_pos hr hs θ t h).ne']

theorem one_div_posterior (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (θ : Θ) (t : ℕ)
    (h : Fin t → O) :
    1 / posterior r share t h θ = jointEvidence r share θ t h / share θ := by
  have h1 := (hs θ).ne'
  have h2 := (probability_pos (hr θ) t h).ne'
  rw [posterior, one_div_div, jointEvidence, div_div, mul_comm (share θ)]

/-- Evidence against the truth does not grow on average. -/
theorem Evidence.mean_le_one {r : Chances O} (hr : Proper r) {K : (t : ℕ) → (Fin t → O) → ℝ}
    (hK : Evidence r K) (t : ℕ) : ∑ h, probability r t h * K t h ≤ 1 := by
  induction t with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [probability, one_mul]
    exact hK.start _
  | succ t ih =>
    rw [sum_probability_succ]
    exact (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hK.fair t h)
      (probability_pos hr t h).le).trans ih

/-- What is left after the act that the agent takes in the next round, under each hypothesis. The
agent sees all earlier outcomes. -/
abbrev Left (O Θ : Type*) := (t : ℕ) → (Fin t → O) → Θ → ℝ

/-- The agent never takes an act that is worse than the safe one on geometric average, with the
weights given by Bayes' rule. -/
def Geometric (r : Θ → Chances O) (share : Θ → ℝ) (safe v : Left O Θ) : Prop :=
  ∀ t h, logAverage (posterior r share t h) (safe t h) ≤ logAverage (posterior r share t h) (v t h)

variable {safe v : Left O Θ} {c : ℝ}

/-- The logarithmic loss under the truth is at most the loss of the safe act, times the evidence
against the truth, divided by its starting weight. -/
theorem harm_le_evidence (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hv : ∀ t h θ, 0 < v t h θ ∧ v t h θ ≤ 1) (hc : 0 < c) (hsafe : ∀ t h θ, c ≤ safe t h θ)
    (hgeo : Geometric r share safe v) (truth : Θ) (t : ℕ) (h : Fin t → O) :
    Real.log (1 / v t h truth) ≤
      Real.log (1 / c) * (jointEvidence r share truth t h / share truth) := by
  have h1 := harm_le_of_weight (fun θ => (posterior_pos hr hs t h θ).le)
    (posterior_sum hr hs truth t h) (hv t h) hc (hsafe t h) (hgeo t h) truth
  rw [← one_div_posterior hr hs, mul_one_div, le_div_iff₀ (posterior_pos hr hs t h truth)]
  linarith

/-- **Little Harm on Average in Every Round**: suppose one of the hypotheses is true, and a safe act
leaves at least the part `c` whichever it is. If the agent never does worse than the safe act on
geometric average, then in every single round the expected logarithmic loss under the truth is at
most `log (1 / c) / share truth`. -/
theorem expected_harm_le (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ ≤ 1)
    (hv : ∀ t h θ, 0 < v t h θ ∧ v t h θ ≤ 1) (hc : 0 < c ∧ c ≤ 1)
    (hsafe : ∀ t h θ, c ≤ safe t h θ) (hgeo : Geometric r share safe v) (truth : Θ) (t : ℕ) :
    ∑ h, probability (r truth) t h * Real.log (1 / v t h truth) ≤
      Real.log (1 / c) / share truth := by
  have hL : 0 ≤ Real.log (1 / c) / share truth :=
    div_nonneg (Real.log_nonneg ((one_le_div hc.1).mpr hc.2)) (hs truth).le
  calc _ ≤ ∑ h, probability (r truth) t h *
        (Real.log (1 / c) * (jointEvidence r share truth t h / share truth)) :=
        Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
          (harm_le_evidence hr hs hv hc.1 hsafe hgeo truth t h) (probability_pos (hr truth) t h).le
    _ = Real.log (1 / c) / share truth *
        ∑ h, probability (r truth) t h * jointEvidence r share truth t h := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by ring
    _ ≤ _ := mul_le_of_le_one_right hL
        ((jointEvidence_evidence hr hs hs1 truth).mean_le_one (hr truth) t)

/-- **Ruin Is Unlikely in Every Round**: the probability that the act taken in round `t` leaves at
most the part `x < 1` under the truth is at most `log (1 / c) / (share truth * log (1 / x))`. -/
theorem ruin_probability_le (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ ≤ 1) (hv : ∀ t h θ, 0 < v t h θ ∧ v t h θ ≤ 1) (hc : 0 < c ∧ c ≤ 1)
    (hsafe : ∀ t h θ, c ≤ safe t h θ) (hgeo : Geometric r share safe v) (truth : Θ) {x : ℝ}
    (hx : 0 < x ∧ x < 1) (t : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin t → O => v t h truth ≤ x), probability (r truth) t h ≤
      Real.log (1 / c) / (share truth * Real.log (1 / x)) := by
  have hL : 0 < Real.log (1 / x) := Real.log_pos ((one_lt_div hx.1).mpr hx.2)
  have hlog : ∀ h : Fin t → O, 0 ≤ Real.log (1 / v t h truth) := fun h =>
    Real.log_nonneg ((one_le_div (hv t h truth).1).mpr (hv t h truth).2)
  rw [← div_div, le_div_iff₀ hL, Finset.sum_mul]
  refine le_trans ?_ (expected_harm_le hr hs hs1 hv hc hsafe hgeo truth t)
  refine (Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left ?_
    (probability_pos (hr truth) t h).le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ =>
        mul_nonneg (probability_pos (hr truth) t h).le (hlog h))
  exact Real.log_le_log (one_div_pos.mpr hx.1)
    (one_div_le_one_div_of_le (hv t h truth).1 (Finset.mem_filter.mp hh).2)

/-- **Never Ruined**: with probability at least `1 - δ` the logarithmic loss under the truth is at
most `log (1 / c) / (δ * share truth)` in all of the first `T` rounds together, for every `T`. -/
theorem never_ruined (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ ≤ 1)
    (hv : ∀ t h θ, 0 < v t h θ ∧ v t h θ ≤ 1) (hc : 0 < c ∧ c ≤ 1)
    (hsafe : ∀ t h θ, c ≤ safe t h θ) (hgeo : Geometric r share safe v) (truth : Θ) {δ : ℝ}
    (hδ : 0 < δ) (T : ℕ) :
    open Classical in
    1 - δ ≤ ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∀ t, ∀ ht : t ≤ T,
      Real.log (1 / v t (upTo ht h) truth) ≤ Real.log (1 / c) / (δ * share truth)),
        probability (r truth) T h := by
  classical
  have h1 := truth_survives (hr truth) (jointEvidence_evidence hr hs hs1 truth) hδ T
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun h : Fin T → O => Refuted (jointEvidence r share truth) δ T h) (probability (r truth) T)
  rw [sum_probability (hr truth)] at h2
  refine le_trans (by linarith) (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos (hr truth) T h).le)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩
  have h3 : jointEvidence r share truth t (upTo ht h) ≤ 1 / δ := by
    by_contra hle
    exact (Finset.mem_filter.mp hh).2 ⟨t, ht, (not_le.mp hle).le⟩
  refine (harm_le_evidence hr hs hv hc.1 hsafe hgeo truth t _).trans ?_
  rw [div_eq_mul_one_div _ (δ * share truth), ← one_div_mul_one_div, mul_one_div (1 / δ)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (hs truth).le)
    (Real.log_nonneg ((one_le_div hc.1).mpr hc.2))

end Bayes

/-! ## §3. What a veto costs -/

section Price

variable {O Θ : Type*} [Fintype O] [Fintype Θ]

/-- **A Warning Costs the Logarithm of Its Size**: in every round the agent may take a risky act.
Compared with the safe act, it is better by at least `g` on the logarithmic scale under every
hypothesis but one. The hypothesis `θ` is false and says that it is worse by at most `M`. Suppose
that whenever the agent refuses, the outcome of the round tells `θ` from the truth at least a
little: their affinity is at most `ρ < 1`. Then the expected number of rounds in which the geometric
average refuses is at most `log (1 + √(share θ * (M + g) / (g * share truth))) / log (2 / (1 + ρ))`.
-/
theorem price_of_veto {r : Θ → Chances O} (hr : ∀ θ, Proper (r θ)) {share : Θ → ℝ}
    (hs : ∀ θ, 0 < share θ) {gain : Left O Θ} (truth θ : Θ) {g M : ℝ} (hg : 0 < g) (hM : 0 ≤ M)
    (hothers : ∀ t h, ∀ j ≠ θ, g ≤ gain t h j) (hθ : ∀ t h, -M ≤ gain t h θ) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ < 1)
    (hshow : ∀ t h, ∑ j, posterior r share t h j * gain t h j ≤ 0 →
      affinity (r truth) (r θ) t h ≤ ρ) (T : ℕ) :
    ∑ h, probability (r truth) T h *
        times (fun t h => ∑ j, posterior r share t h j * gain t h j ≤ 0) T h ≤
      Real.log (1 + √(share θ * (M + g) / (g * share truth))) / Real.log (2 / (1 + ρ)) := by
  classical
  have hMg : 0 < M + g := by linarith
  set δ := g / (share θ * (M + g)) with hδdef
  have hδ : 0 < δ := div_pos hg (mul_pos (hs θ) hMg)
  have h1 := times_plausible_le hr hs hδ
    (fun t h => ∑ j, posterior r share t h j * gain t h j ≤ 0) truth θ hρ (fun t h hB => by
      -- If the agent refuses, the warning still has some weight.
      have h2 : ∑ j, posterior r share t h j * gain t h j ≥
          g - (M + g) * posterior r share t h θ := by
        have h3 : ∀ j, posterior r share t h j * g -
            (if j = θ then (M + g) * posterior r share t h θ else 0) ≤
              posterior r share t h j * gain t h j := fun j => by
          have hp := (posterior_pos hr hs t h j).le
          split_ifs with hj
          · rw [hj] at hp ⊢
            nlinarith [mul_le_mul_of_nonneg_left (hθ t h) hp]
          · rw [sub_zero]
            exact mul_le_mul_of_nonneg_left (hothers t h j hj) hp
        have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
        rwa [Finset.sum_sub_distrib, ← Finset.sum_mul, posterior_sum hr hs θ, one_mul,
          Finset.sum_ite_eq' Finset.univ θ, ite_eq_left (Finset.mem_univ θ)] at h4
      have h5 : g / (M + g) ≤ posterior r share t h θ := by
        rw [div_le_iff₀ hMg]
        linarith
      have h6 := one_div_le_one_div_of_le (div_pos hg hMg) h5
      rw [one_div_posterior hr hs, div_le_iff₀ (hs θ)] at h6
      refine h6.trans (le_of_eq ?_)
      rw [hδdef, one_div_div, one_div_div]
      ring) hshow T
  refine h1.trans (le_of_eq ?_)
  congr 3
  rw [one_div, ← Real.sqrt_inv, hδdef, div_mul_eq_mul_div, inv_div]

end Price

end Rati.Market
