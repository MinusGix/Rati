/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DesignEstimate
import Rati.Condensation.DeterministicSaddle

/-!
# A decision archive chosen before the source law

Fix any finite reports, target and tolerance. At every length
one table serves all source laws. One reader matches the target
on a uniformly selected actual state. A second reader can recover
the entire iid experiment about the unknown sampling law.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F X D : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {t : ℝ}
    {f : Sample E n → Sample E n} {R : Channel (Sample E n × Fin n) D ℝ}

open Filter Topology

theorem designOverhead_small (N d : ℕ) {ε : ℝ} (b : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, designOverhead N d n < n * ε := by
  have u : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let c := (N:ℝ) - 1 + announcementCost 2 N d
  have e := half_pos b
  filter_upwards [overhead_small (supportSize N d + 2*N) (Nat.succ_pos (N*d+1)) e,
    u.eventually (eventually_gt_atTop (16 * N / (ε/2)^2 : ℝ)),
    u.eventually (eventually_gt_atTop (c / (ε/4))),eventually_gt_atTop 0] with n l r k p
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr p
  have s : 2 * √(n * (N:ℝ)) ≤ ε/4*n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_pos e)).mp r) h]
  have g := (div_lt_iff₀ (by positivity : 0 < ε/4)).mp k
  unfold c at g
  simp only [designOverhead,fitting,designFee,publicationCost,Law.overhead,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] at l ⊢
  linarith only [l,s,g]

variable [Nonempty D]

theorem DesignTable.protects (h : DesignTable x K t f R) (a : 0 ≤ t) (ν : Law F) (p : F → E) :
    Protects ((ν.iid n).push_id.withIndex (f ∘ word n p)) (onStates K p) t :=
  protects_of_simulates (K := onStates K p)
    (L := (ν.iid n).push_id.withIndex (f ∘ word n p)) a ⟨R,fun i => h.read ν p i⟩

/-- The same decoder recovers the reference exactly at zero tolerance. -/
theorem DesignTable.exact_read (h : DesignTable x K 0 f R) (ν : Law F) (p : F → E) :
    R.comp ((ν.iid n).push_id.withIndex (f ∘ word n p)) = onStates K p := by
  ext a d
  have b := (tvDist_eq_zero_iff _ _).mp ((h.read ν p a).antisymm (tvDist_nonneg _ _))
  exact congrArg (fun Q : ProbDist D ℝ => Q d) b.symm

open Classical in
theorem universal_experiment [Nonempty E] [Finite X] (x : Bool → E → X)
    (K : Channel E D ℝ) (a : 0 ≤ t) (n : ℕ) [NeZero n] :
    ∃ (f : Sample E n → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      (∀ w, f (f w) = f w ∧ counts n (f w) = counts n w) ∧
      ((Channel.ofDet f).comp (experiment E n)).BlackwellDominates (experiment E n) ∧
      ∀ {F : Type} [Fintype F] (ν : Law F) (p : F → E),
        let y := fun i => x i ∘ p
        let z := f ∘ word n p
        let cost := n * minimumPrice ν y (onStates K p) t
        Decodes (words n y) (raw (words n y) z) ∧
        (∀ e, tvDist (K (p e)) (R.comp ((ν.iid n).push_id.withIndex z) e) ≤ t) ∧
        Protects ((ν.iid n).push_id.withIndex z) (onStates K p) t ∧
        worst (ν.iid n) (words n y) (raw (words n y) z) ∈
          Icc cost (cost + designOverhead (Fintype.card E) (Fintype.card D) n) := by
  obtain ⟨f,R,h⟩ := design_table x K a n
  refine ⟨f,R,fun w => ⟨h.fixed w,h.counts_eq w⟩,h.reuse,?_⟩
  intro F _ ν p y z cost
  refine ⟨raw_decodes _ _,h.read ν p,h.protects a ν p,?_⟩
  rw [raw_worst]
  exact ⟨h.lower a ν p,h.upper a ν p⟩

end Rati.Condensation.TwoReader.Histogram
