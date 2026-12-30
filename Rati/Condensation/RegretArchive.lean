/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.RegretEstimate
import Rati.Condensation.UniformArchive

/-!
# One deterministic file for every future weighting

The law and the weights may both be chosen after the table.
For exact simulation the excess above the minimax regret is
logarithmic at a fixed law and sub-square-root uniformly,
including when the target channel changes with length.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F X D : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {t : ℝ}
    {f : Sample E n → Sample E n} {R : Channel (Sample E n × Fin n) D ℝ}

open Fitting
variable [Nonempty D] {P : ProbDist E ℝ}
    {b : ProbDist E ℝ → Option Bool → ℝ} {ν : Law F} {p : F → E}

open Filter Topology

def regretOverhead (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ) (n : ℕ)
    [NeZero n] :=
  bias (regretPrice x K) P n + designFee (Fintype.card E) (Fintype.card D) n

omit [Nonempty D] in
theorem regret_uniform (x : Bool → E → X) (D : Type) [Fintype D] {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (K : Channel E D ℝ) (P : ProbDist E ℝ),
      regretOverhead x K P n ≤ ε * √(n:ℝ) := by
  let y := augmented x (Prod.fst : E × D → E) Prod.snd
  obtain ⟨C,h⟩ := uniform_joint (rate_envelope y)
    (fun Q => (support_tangent y Q).choose_spec.agrees) (half_pos e)
  let N := Fintype.card E
  let d := Fintype.card D
  have pos : 0 < N * (N*d + 3 : ℝ) + 1 := by positivity
  filter_upwards [log_affine_below_root pos (C + (1 + 2 * log (N*d+3:ℝ))) (half_pos e)]
    with n r
  intro _ K P
  have b := weightedFee_bound N d n
  unfold weightedFee at b
  have k : bias (regretPrice x K) P n ≤ ε/2 * √(n:ℝ) + C := h K P n
  change bias _ P n + designFee N d n ≤ _
  linarith only [k,b,r]

omit [Nonempty D] in
theorem regret_fixed (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ) :
    let N := Fintype.card E
    let d := Fintype.card D
    ∃ C : ℝ, ∀ (n : ℕ) [NeZero n], regretOverhead x K P n ≤
      (N * (N*d + 3 : ℝ) + 1) * log (n+1:ℝ) + C := by
  intro N d
  obtain ⟨C,h⟩ := fixed_joint (augmented x Prod.fst Prod.snd) K P
  refine ⟨C + (1 + 2 * log (N*d+3:ℝ)),fun n _ => ?_⟩
  exact (add_le_add (h n) (weightedFee_bound N d n)).trans_eq (by ac_rfl)

open Classical in
theorem regret_archive [Nonempty E] (x : Bool → E → X) (K : Channel E D ℝ)
    (n : ℕ) [NeZero n] :
    ∃ (f : Sample E n → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      (∀ w, f (f w) = f w ∧ counts n (f w) = counts n w) ∧
      ((Channel.ofDet f).comp (experiment E n)).BlackwellDominates (experiment E n) ∧
      ∀ {F : Type} [Fintype F] (ν : Law F) (p : F → E) {P : ProbDist E ℝ}, ν.mass p = P.prob →
        let y := words n (fun j => x j ∘ p)
        let z := f ∘ word n p
        let cost := n * regretPrice x K P
        Decodes y (raw y z) ∧
        R.comp ((ν.iid n).push_id.withIndex z) = onStates K p ∧
        Protects ((ν.iid n).push_id.withIndex z) (onStates K p) 0 ∧
        totalRegret x K 0 P n (account (excesses (ν.iid n) y (raw y z))) ∈
          Icc cost (cost + regretOverhead x K P n) := by
  obtain ⟨f,R,h⟩ := profile_table x K _ (regret_feasible x K) n
  refine ⟨f,R,fun w => ⟨h.fixed w,h.counts_eq w⟩,h.reuse,?_⟩
  intro F _ ν p P e y z cost
  refine ⟨raw_decodes _ _,h.exact_read ν p,h.protects le_rfl ν p,?_⟩
  rw [regretOverhead,← add_assoc]
  exact h.regret_bound e

end Rati.Condensation.TwoReader.Histogram
