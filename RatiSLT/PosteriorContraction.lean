/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Dyadic
import RatiSLT.PosteriorCrossing

/-!
# A testing criterion for strong posterior contraction

For each block [n, 2n], find a finite collection of contrasts at n
that detects all the alternatives of interest. The required level
accounts for the negative log local prior mass at 2n and an arbitrarily
small positive multiple of log n. The alternatives may change with n.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression Contrast MeasureTheory Set Filter DiscountProbe
open scoped Topology

variable {Ω W J : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [Nonempty J]
  {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → Bool}
  {μ : Measure W} [IsFiniteMeasure μ] {u : ℕ → ℝ} {v : W → ℕ → ℝ}
  {c δ : ℝ} {n : ℕ} {S : Set W}

/-- A certificate needs only one local integral and moments of the
individual contrasts. The directions may depend on the true parameter. -/
def Tested (J : Type*) (μ : Measure W) (u : ℕ → ℝ) (v : W → ℕ → ℝ)
    (S : Set W) (δ : ℝ) (n : ℕ) : Prop :=
  0 < δ ∧
  ∃ (d : J → Fin n → ℝ) (t : ℝ) (h : ℝ), 0 < t ∧ (∀ j, strength (d j) ≤ t) ∧
    0 ≤ h ∧ (∀ᵐ w ∂μ, w ∈ S →
      Detects (fun i : Fin n => u i) (fun i => v w i) d t h) ∧
    Real.exp (-h / 2) ≤ δ ^ 2 * locality μ u v (2 * n)

variable (hX : ∀ m, MeasurePreserving (history X m) P (truth u m).toPMF.toMeasure)
  (hv : Measurable v)

include hX hv

omit [IsFiniteMeasure P] in
theorem Tested.bound [Fintype J] (ht : Tested J μ u v S δ n) (hs : MeasurableSet S) :
    P.real {ω | ∃ m ∈ Icc n (2 * n), δ ≤
      |probability μ v S m (history X m ω)|} ≤
        Real.sqrt (2 * Fintype.card J) * μ.real univ * δ := by
  obtain ⟨hr, d, t, h, hp, hd, hh, he, hl⟩ := ht
  have hm := pos_of_mul_pos_right ((Real.exp_pos _).trans_le hl) (sq_nonneg _)
  have hk : n ≤ 2*n := by omega
  have hu := event_crossing hv hp hd (hX (2 * n)) hk hm hr hh hs he
  apply (mul_le_mul_iff_left₀ (mul_pos hr hm)).mp
  refine hu.trans ?_
  refine (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ Real.sqrt (2 * Fintype.card J) * μ.real univ)).trans_eq ?_
  ring

/-- The exceptional probabilities need only be summable at powers of two. -/
theorem ae_blocks [Finite J] {A : ℕ → Set W} {r : ℕ → ℝ}
    (hs : Summable (fun j : ℕ => r (2 ^ j)))
    (ht : ∀ᶠ n in atTop, MeasurableSet (A n) ∧ Tested J μ u v (A n) (r n) n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ k : ℕ, n ∈ Icc k (2*k) ∧
      |probability μ v (A k) n (history X n ω)| < r k := by
  let := Fintype.ofFinite J
  let E k := {ω | ∃ n ∈ Icc k (2*k), r k ≤ |probability μ v (A k) n (history X n ω)|}
  have he : Summable fun j : ℕ => P.real (E (2 ^ j)) := by
    have h := hs.mul_left (Real.sqrt (2 * Fintype.card J) * μ.real univ)
    refine h.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Dyadic.pow_atTop.eventually ht] with j hj
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hj.2.bound hX hv hj.1
  filter_upwards [Dyadic.eventually_not he] with ω hw
  filter_upwards [Dyadic.log_atTop.eventually hw, eventually_ge_atTop 1] with n hn hn'
  have hk : n ∈ Icc (2 ^ Nat.log 2 n) (2 * 2 ^ Nat.log 2 n) := by
    refine ⟨Nat.pow_log_le_self _ (by omega), ?_⟩
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  exact ⟨_, hk, lt_of_not_ge fun h => hn ⟨n, hk, h⟩⟩

/-- The event at time m need only imply a crossing for the test covering
that block. This includes moving tolerances and posterior tail events. -/
theorem ae_report_rate [Finite J] {A : ℕ → Set W} {f : ℕ → Ω → ℝ} (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, MeasurableSet (A n) ∧ Tested J μ u v (A n) (Dyadic.decay c n) n ∧
      ∀ m ∈ Icc n (2 * n), ∀ ω, |f m ω| ≤ |probability μ v (A n) m (history X m ω)|) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |f n ω| ≤ Dyadic.decay (c/2) n := by
  let := Fintype.ofFinite J
  refine Dyadic.eventual_rate (C := Real.sqrt (2 * Fintype.card J) * μ.real univ) hc ?_
  filter_upwards [ht] with n hn
  refine le_trans (measureReal_mono ?_) (hn.2.1.bound hX hv hn.1)
  rintro ω ⟨m, hm, he⟩
  exact ⟨m, hm, he.trans (hn.2.2 m hm ω)⟩

theorem ae_reject [Finite J] (hc : 0 < c) (hs : MeasurableSet S)
    (ht : ∀ᶠ n in atTop, Tested J μ u v S (Dyadic.decay c n) n) :
    ∀ᵐ ω ∂P, Tendsto (fun n => probability μ v S n (history X n ω)) atTop (𝓝 0) := by
  have hh := ae_report_rate hX hv (J := J) (A := fun _ => S)
    (f := fun m ω => probability μ v S m (history X m ω)) hc
    (ht.mono fun _ hn => ⟨hs, hn, fun _ _ _ => le_rfl⟩)
  exact hh.mono fun _ hw => Dyadic.converges (by positivity : 0 < c/2) hw

end Rati.SLT.BinaryEvidence
