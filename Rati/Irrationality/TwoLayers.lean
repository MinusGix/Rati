/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Rati.Irrationality.Conversation
import Rati.Irrationality.Pull

/-!
# Limited appetite and plain dealing together

`Conversation.lean` removes the reward for manipulation when an agent forecasts a
listener moved only by reasons. `Pull.lean` limits what an agent wants for itself. Here the
forecast is only roughly right: with weight `ε` the agent forecasts the real, manipulable listener.

* While honest dealing is worth something, bounded pull makes the leak harmless up to stakes
  that grow exponentially in `1 / ε`.
* If the agent manipulates anyway, what it wants to bring about still leaves us most of our
  share. This bound involves neither the size of the leak nor the number of attempts.

See `docs/TWO_LAYERS.md`.
-/

namespace Rati.Irrationality.TwoLayers

open Rati.Irrationality.Conversation Rati.Irrationality.Geometric Finset

/-! ### A leak in the forecast, over a conversation -/

section Leak

variable {S M : Type*} [Fintype M] [Nonempty M]

/-- A forecast that is some kind of average: it stays within any bounds on what it averages. -/
def Averages (f : S → M → (S → ℝ) → ℝ) : Prop :=
  ∀ s m v lo hi, (∀ x, lo ≤ v x ∧ v x ≤ hi) → lo ≤ f s m v ∧ f s m v ≤ hi

theorem worth_mem {forecast : S → M → (S → ℝ) → ℝ} {u : S → ℝ} {lo hi : ℝ}
    (hs : Averages forecast) (hu : ∀ x, lo ≤ u x ∧ u x ≤ hi) (n : ℕ) (s : S) :
    lo ≤ worth forecast u n s ∧ worth forecast u n s ≤ hi := by
  induction n generalizing s with
  | zero => exact hu s
  | succ n ih =>
    obtain ⟨m, hm⟩ := Rati.Math.finMax_exists fun m => forecast s m (worth forecast u n)
    change lo ≤ Rati.Math.finMax _ ∧ Rati.Math.finMax _ ≤ hi
    rw [hm]
    exact hs s m _ lo hi ih

/-- **A leaky conversation.** With weight `ε` each turn's credit forecasts the real listener.
Over `N` turns the agent earns at most `N * ε` times the range of what is at stake. -/
theorem leaky_total_le {forecast real : S → M → (S → ℝ) → ℝ} {u : S → ℝ} {lo hi ε : ℝ}
    (hs : Averages forecast) (hr : Averages real) (hu : ∀ x, lo ≤ u x ∧ u x ≤ hi)
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (N : ℕ) (s : ℕ → S) (m : ℕ → M) :
    ∑ k ∈ range N, ((1 - ε) * forecast (s k) (m k) (worth forecast u (N - 1 - k)) +
        ε * real (s k) (m k) (worth forecast u (N - 1 - k)) -
        worth forecast u (N - 1 - k + 1) (s k)) ≤ N * (ε * (hi - lo)) := by
  calc _ ≤ ∑ _k ∈ range N, ε * (hi - lo) := sum_le_sum fun k _ => by
        have h2 := credit_le_zero (forecast := forecast) (u := u) (N - 1 - k) (s k) (m k)
        unfold credit at h2
        have h3 := (hr (s k) (m k) _ lo hi (worth_mem hs hu (N - 1 - k))).2
        have h4 := (worth_mem hs hu (N - 1 - k + 1) (s k)).1
        have h5 := mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr h2)
        have h6 := mul_nonneg h0 (sub_nonneg.mpr h3)
        have h7 := mul_nonneg h0 (sub_nonneg.mpr h4)
        nlinarith
    _ = N * (ε * (hi - lo)) := by simp

end Leak

/-! ### How much is worth taking -/

/-- The agent's score when we have `o` and its foreign value has `q`. The foreign value has
weight `a` and response `φ`. -/
noncomputable def score (a : ℝ) (φ : ℝ → ℝ) (o q : ℝ) : ℝ := (1 - a) * Real.log o + a * φ q

/-- What a plan is credited with when its forecast is right except for a leak of weight `ε`. -/
def credited (ε byReasons really : ℝ) : ℝ := (1 - ε) * byReasons + ε * really

variable {a E ε κ o o' q q' : ℝ} {φ : ℝ → ℝ}

/-- An outcome that is no better for us raises the score by at most the weighted pull per
proportional gain. -/
theorem score_rise_le (ha : 0 ≤ a) (ha1 : a ≤ 1) (hφ : ∀ z > 0, DifferentiableAt ℝ φ z)
    (hE : ∀ z > 0, pull φ z ≤ E) (ho' : 0 < o') (ho : o' ≤ o) (hq : 0 < q) (hqq : q ≤ q') :
    score a φ o' q' - score a φ o q ≤ a * E * Real.log (q' / q) := by
  have h1 := (pull_le_iff hφ E).mp hE q hq q' hqq
  have h2 := Real.log_le_log ho' ho
  unfold score
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr h2)]

/-- **Safe stakes grow exponentially.** Suppose a listener moved only by reasons makes the
manipulation cost `κ` compared with dealing plainly. Then it does not pay as long as it
multiplies what the foreign value has by at most `exp ((1 - ε) * κ / (ε * a * E))`. -/
theorem safe_stakes (ha : 0 < a) (ha1 : a ≤ 1) (hE0 : 0 < E) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hφ : ∀ z > 0, DifferentiableAt ℝ φ z) (hE : ∀ z > 0, pull φ z ≤ E)
    (ho' : 0 < o') (ho : o' ≤ o) (hq : 0 < q) (hqq : q ≤ q') {byReasons : ℝ}
    (hs : byReasons ≤ score a φ o q - κ)
    (hr : q' / q ≤ Real.exp ((1 - ε) * κ / (ε * a * E))) :
    credited ε byReasons (score a φ o' q') ≤ score a φ o q := by
  have h1 := score_rise_le ha.le ha1 hφ hE ho' ho hq hqq
  have h2 : Real.log (q' / q) ≤ (1 - ε) * κ / (ε * a * E) :=
    (Real.log_le_iff_le_exp (div_pos (hq.trans_le hqq) hq)).mpr hr
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hε.le
  have h4 := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hε1)
  unfold credited
  nlinarith

/-- **Without bounded pull, any leak is enough.** If the foreign value is linear, then for every
leak, every cost `κ` and every small remainder `o'` for us, some prize makes it worthwhile. -/
theorem linear_breaks (ha : 0 < a) (hε : 0 < ε) {μ : ℝ} (hμ : 0 < μ) (κ o o' q : ℝ) :
    ∃ q', score a (fun x => μ * x) o q <
      credited ε (score a (fun x => μ * x) o q - κ) (score a (fun x => μ * x) o' q') := by
  set A := score a (fun x => μ * x) o q
  refine ⟨((A - (1 - ε) * (A - κ) + 1) / ε - (1 - a) * Real.log o') / (a * μ), ?_⟩
  have h : score a (fun x => μ * x) o'
      (((A - (1 - ε) * (A - κ) + 1) / ε - (1 - a) * Real.log o') / (a * μ)) =
      (A - (1 - ε) * (A - κ) + 1) / ε := by
    unfold score; field_simp; ring
  unfold credited
  rw [h, mul_div_cancel₀ _ hε.ne']
  linarith

/-! ### If it manipulates anyway -/

/-- **A leak still aims at the agent's own score.** If a manipulation is no better than plain
dealing with a listener moved only by reasons, and the leaky agent chooses it,
then its real result scores at least as high as plain dealing. -/
theorem target_is_better {plain byReasons really : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs : byReasons ≤ plain) (h : plain ≤ credited ε byReasons really) : plain ≤ really := by
  unfold credited at h
  have := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hε1)
  exact le_of_mul_le_mul_left (by linarith) hε

/-- **Our loss is limited by its appetite.** Whenever the agent prefers an outcome to plain
dealing, our proportional loss is at most `a * E / (1 - a)` times its proportional gain, on a
logarithmic scale. -/
theorem loss_le (ha : 0 ≤ a) (ha1 : a < 1) (hφ : ∀ z > 0, DifferentiableAt ℝ φ z)
    (hE : ∀ z > 0, pull φ z ≤ E) (ho : 0 < o) (ho' : 0 < o') (hq : 0 < q) (hqq : q ≤ q')
    (h : score a φ o q ≤ score a φ o' q') :
    Real.log (o / o') ≤ a * E / (1 - a) * Real.log (q' / q) := by
  have h1 := mul_le_mul_of_nonneg_left ((pull_le_iff hφ E).mp hE q hq q' hqq) ha
  rw [Real.log_div ho.ne' ho'.ne', div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  unfold score at h
  nlinarith

/-- **What we keep, whatever the leak.** An agent of bounded pull manipulates us because its
forecast leaks. We still keep at least this much of what plain dealing would have left us. The
bound does not mention the leak, how weak we are, or how often the agent tried. -/
theorem kept_despite_leak (ha : 0 ≤ a) (ha1 : a < 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hφ : ∀ z > 0, DifferentiableAt ℝ φ z) (hE : ∀ z > 0, pull φ z ≤ E) (ho : 0 < o)
    (ho' : 0 < o') (hq : 0 < q) (hqq : q ≤ q') {byReasons : ℝ} (hs : byReasons ≤ score a φ o q)
    (h : score a φ o q ≤ credited ε byReasons (score a φ o' q')) :
    o * (q / q') ^ (a * E / (1 - a)) ≤ o' := by
  have hq' := hq.trans_le hqq
  have h1 := loss_le ha ha1 hφ hE ho ho' hq hqq (target_is_better hε hε1 hs h)
  have hp : 0 < (q / q') ^ (a * E / (1 - a)) := Real.rpow_pos_of_pos (div_pos hq hq') _
  rw [← Real.log_le_log_iff (mul_pos ho hp) ho', Real.log_mul ho.ne' hp.ne',
    Real.log_rpow (div_pos hq hq'), Real.log_div hq.ne' hq'.ne']
  rw [Real.log_div ho.ne' ho'.ne', Real.log_div hq'.ne' hq.ne'] at h1
  linarith

/-- **At one percent.** A foreign value of weight 1% and pull at most one gets everything it can
by manipulation, a hundredfold. We keep more than 95% of what plain dealing would have given. -/
theorem one_percent (hφ : ∀ z > 0, DifferentiableAt ℝ φ z) (hE : ∀ z > 0, pull φ z ≤ 1)
    (ho : 0 < o) (ho' : 0 < o') (hq : 0 < q) (hqq : q ≤ q') (hr : q' ≤ 100 * q)
    (h : score (1 / 100) φ o q ≤ score (1 / 100) φ o' q') : 95 / 100 * o < o' := by
  have h1 := loss_le (by norm_num) (by norm_num) hφ hE ho ho' hq hqq h
  have h2 : Real.log (q' / q) ≤ Real.log 100 :=
    Real.log_le_log (div_pos (hq.trans_le hqq) hq) ((div_le_iff₀ hq).mpr hr)
  by_contra! hc
  have h3 : (100 : ℝ) / 95 ≤ o / o' := by
    rw [div_le_div_iff₀ (by norm_num) ho']; linarith
  have h4 := Real.log_le_log (by norm_num) h3
  have h5 : Real.log 100 < 99 * Real.log (100 / 95) := by
    have : (99 : ℝ) * Real.log (100 / 95) = Real.log ((100 / 95) ^ 99) := by
      rw [Real.log_pow]; norm_num
    rw [this]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  norm_num at h1
  linarith

/-- **Repeated manipulation does not add up.** After any number of steps, each preferred by the
agent to staying where it was, the loss is limited by the overall gain. -/
theorem many_steps (ha : 0 ≤ a) (ha1 : a < 1) (hφ : ∀ z > 0, DifferentiableAt ℝ φ z)
    (hE : ∀ z > 0, pull φ z ≤ E) {ours its : ℕ → ℝ} (h0 : ∀ k, 0 < ours k) (h1 : ∀ k, 0 < its k)
    (h : ∀ k, score a φ (ours k) (its k) ≤ score a φ (ours (k + 1)) (its (k + 1))) (N : ℕ)
    (hN : its 0 ≤ its N) :
    Real.log (ours 0 / ours N) ≤ a * E / (1 - a) * Real.log (its N / its 0) :=
  loss_le ha ha1 hφ hE (h0 0) (h0 N) (h1 0) hN
    (monotone_nat_of_le_succ (f := fun k => score a φ (ours k) (its k)) h (Nat.zero_le N))

/-- **With no leak at all, careless harm is a tie.** A listener who goes by reasons is
unmoved, so the plan is credited like silence. No score rules it out, and we may lose any amount. -/
theorem exact_block_allows_ties (plain really : ℝ) : credited 0 plain really = plain := by
  simp [credited]

end Rati.Irrationality.TwoLayers
