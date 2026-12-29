/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveDescent
import Rati.LogicalInduction.QuoteAverage

/-!
# Use the mixture the trader actually computes

The price correction can be accumulated in the same pass as the
portfolio. Even when this mixture is far from optimal at a short
horizon, its error and any subsequent regret are charged to the very
same critic as before. Computing the prices requires no minimax oracle.
-/

namespace Rati.LogicalInduction.AdaptiveDescent

open QuoteDescent AdaptiveQuote
open AdaptiveHull (Schedule current)

variable {Φ World : Type*} (rule : Blend) (q : Panel Φ)
    (v : Φ → ℚ) (T : ℕ)

abbrev Row (q : Panel Φ) := Vector ℚ (q.width + 1)

/-- Record the sum of the predictions at the same time as the two
accumulators needed for the portfolio. -/
def collect (old : (Row q × Row q) × Row q) : (Row q × Row q) × Row q :=
  let fresh := Gates.rat.advance rule q.pay (q.read v) q.tolerance old.1
  (fresh, Gates.keep fun j =>
    let u := old.1.1.get j
    let predicted := q.read v j - (fresh.1.get j - u) - q.tolerance * clip u
    old.2.get j + predicted)

def trace :=
  let zero : Row q := Gates.keep fun _ => 0
  (collect rule q v)^[T] ((zero,zero),zero)

theorem trace_fst :
    (trace rule q v T).1 = Gates.rat.run rule q.pay (q.read v) q.tolerance T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    unfold trace Gates.run at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (Gates.rat.advance rule q.pay (q.read v) q.tolerance) ih

theorem trace_state (j) :
    (trace rule q v T).1.1.get j = state (step rule q.pay (q.read v) q.tolerance) T j := by
  rw [trace_fst]
  exact (Gates.rat_sound.run rule q.pay (q.read v) q.tolerance T).1 j

/-- Output the signed sale quantities together with the corrected prices. -/
def result : Row q × Row q :=
  let r := trace rule q v T
  (Gates.keep fun j => (2 / (T : ℚ)^2) * r.1.2.get j,
   Gates.keep fun j => r.2.get j / T)

theorem result_fst (j) :
    (result rule q v T).1.get j = (positions rule q T v).get j := by
  simp only [result, Gates.keep_apply, trace_fst, positions, Gates.sell]
  rfl

theorem result_snd (j) :
    (result rule q v T).2.get j = average rule q.pay (q.read v) q.tolerance T j := by
  simp only [result, Gates.keep_apply, average]
  congr 1
  induction T with
  | zero => simp [trace]
  | succ t ih =>
    let f := step rule q.pay (q.read v) q.tolerance
    have advance : trace rule q v (t + 1) = collect rule q v (trace rule q v t) :=
      Function.iterate_succ_apply' _ _ _
    have next : (collect rule q v (trace rule q v t)).1.1.get j =
        state f t j + f (state f t) j := by
      rw [← advance, trace_state]
      rfl
    rw [advance, Finset.sum_range_succ]
    simp only [collect] at next
    simp only [collect, Gates.keep_apply, ih, next, trace_state]
    unfold f
    simp only [step]
    ring

/-- All actions see prices consistent with one common distribution over
the listed rows, even at the very first update. -/
theorem mixture_result (pos : 0 < T) :
    ∃ w : Fin (q.count + 1) → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, (result rule q v T).2.get j = ∑ i, w i * q.pay i j := by
  simp only [result_snd]
  exact average_mixture rule q.pay (q.read v) q.tolerance T pos

def error : ℚ :=
  let corrected := (result rule q v T).2
  Finset.univ.sup' Finset.univ_nonempty fun j => |q.read v j - corrected.get j|

theorem within (j) :
    |q.read v j - (result rule q v T).2.get j| ≤ error rule q v T :=
  Finset.le_sup' (fun i => |q.read v i - (result rule q v T).2.get i|) (Finset.mem_univ j)

theorem distance_le_error (pos : 0 < T) : q.distance v ≤ error rule q v T := by
  obtain ⟨w, hw, total, mix⟩ := mixture_result rule q v T pos
  exact ((QuoteDistance.optimal _ _).fits_iff _).mpr
    ⟨w,hw,total,fun j => by rw [← mix]; exact within rule q v T j⟩

theorem error_le_residual (pos : 0 < T) :
    (max 0 (error rule q v T - q.tolerance)) ^ 2 ≤ residual rule q T v := by
  obtain ⟨j,_,hg⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => |q.read v i - (result rule q v T).2.get i|)
  unfold error
  rw [hg, result_snd]
  exact average_error rule q.pay (q.read v) q.tolerance T q.nonneg pos j

/-- Reference prices returned by the same loop that computes the portfolio. -/
def reference (pick : Schedule Φ) (P : Market Φ ℚ) (n : ℕ) :=
  let p := current pick P n
  (result rule p (P n) (rounds p n)).2.get

variable {W : WorldStream World} {eval : World → Φ → ℚ} {P : Market Φ ℚ}
    (pick : Schedule Φ)
    (unit : ∀ i, UnitPrices (current pick P i) (P i))
    (cover : ∀ i, ∀ w ∈ W.atDay i, let p := current pick P i
       p.distance (eval w) ≤ p.tolerance)
    (live : ∀ i, (W.atDay i).Nonempty)
    (safe : ¬ExploitsStream W eval P ((critic rule pick).toTrader P))

include unit cover live safe

theorem bounded_error :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1),
      (let p := current pick P n
       (max 0 (error rule p (P n) (rounds p n) - p.tolerance)) ^ 2) ≤ C := by
  obtain ⟨C,h⟩ := bounded_charge rule pick unit cover live safe
  exact ⟨C, fun N => (Finset.sum_le_sum fun i _ =>
    error_le_residual rule (current pick P i) (P i) _ (rounds_pos _ _)).trans (h N)⟩

/-- One bound for comparisons chosen after seeing the original prices
and the correction computed by the trader. -/
theorem bounded_repair_regret : AdaptiveHull.RegretAt pick P (reference rule pick P) :=
  AdaptiveHull.regret_of_error pick P _ (fun i =>
    error rule (current pick P i) (P i) (rounds (current pick P i) i))
    (fun _ => within rule _ _ _) (bounded_error rule pick unit cover live safe)

end Rati.LogicalInduction.AdaptiveDescent
