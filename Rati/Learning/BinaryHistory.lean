/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryHellinger
import Rati.Learning.BinarySignal
import Rati.Learning.AccumulatedExperiments

/-!
# Keeping a transcript of locally transmitted bits

One fresh population sample per panel. The choice of each new
question may depend on all earlier received outputs, even across
panels. A different policy is allowed at each final horizon.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Real Experiments Panel.RandomReport

variable {Θ : Type*} {U Y : ℕ → Type*} [∀ i, Fintype (U i)] [∀ i, Fintype (Y i)]
    {N : ℕ → ℕ} {p : Sequence Θ U} {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {x y : Θ} {n : ℕ}

abbrev Outputs (N : ℕ → ℕ) (Y : ℕ → Type*) (i : ℕ) := Fin (N i) → Y i

/-- The same question goes to everyone in the current panel.
All past outputs are kept. -/
def retained (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (b : ∀ i, Channel (U i) Bool ℝ) :
    Sequence Θ (History (Outputs N Y)) :=
  accumulated (fun i t => replies (K i) ((p i t).bind (b i).kernel))

/-- A survey specified through a horizon. Only the received outputs
of other people are available to the next person. -/
def Causal (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U) :
    ∀ n, (Θ → ProbDist (History (Outputs N Y) n) ℝ) → Prop
  | 0, _ => True
  | n+1, P => ∃ (A : Θ → ProbDist (History (Outputs N Y) n) ℝ)
      (H : History (Outputs N Y) n → (Fin (N n) → U n) → ProbDist (Outputs N Y n) ℝ),
      Causal K p n A ∧ (∀ z, Sequential (K n) (H z)) ∧
      ∀ t w, P t w = A t (Fin.init w) *
        ((p n t).iid (N n)).bind (H (Fin.init w)) (w (Fin.last n))

/-- Arbitrary horizon-dependent policies, pointwise consistency. -/
def WithHistory {D : Type*} [MetricSpace D] (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (F : Θ → D) :=
  ∃ (P : Sequence Θ (History (Outputs N Y))) (d : Rule (History (Outputs N Y)) D),
    (∀ n, Causal K p n (P n)) ∧ Consistent P F d

theorem causal_retained (b : ∀ i, Channel (U i) Bool ℝ) (n : ℕ) :
    Causal K p n (retained K p b n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨_, fun _ w => ProbDist.pi fun j => (K n j).comp (b n) (w j), ih,
      fun _ => predetermined _ (fun _ => b n), fun t w => ?_⟩
    rw [independent_bind _ (fun j => (K n j).comp (b n))]
    simp only [retained, accumulated, replies, independent, Channel.comp, ← ProbDist.bind_assoc,
      pi_apply]
    exact Fin.prod_univ_castSucc _

theorem withHistory_of_retained {D : Type*} [MetricSpace D] {F : Θ → D}
    {b : ∀ i, Channel (U i) Bool ℝ} (h : Estimable (retained K p b) F) :
    WithHistory K p F := by
  obtain ⟨d, hd⟩ := h
  exact ⟨_, d, causal_retained b, hd.consistent⟩

variable {P : Θ → ProbDist (History (Outputs N Y) n) ℝ}

theorem Causal.bound (h : Causal K p n P)
    (hp : ∀ i u, 0 < p i x u) (hr : ∀ i, 0 < bhattacharyya (p i x) (p i y)) :
    exp (-(∑ i ∈ Finset.range n, logBound (K i) (p i x) (p i y))) ≤
      bhattacharyya (P x) (P y) := by
  induction n with
  | zero =>
    have a := (P x).sum_eq_one
    have b := (P y).sum_eq_one
    rw [Fintype.sum_unique] at a b
    rw [bhattacharyya, Fintype.sum_unique, a, b]
    simp
  | succ n ih =>
    obtain ⟨A, H, ha, hh, e⟩ := h
    rw [Finset.sum_range_succ, neg_add, exp_add]
    apply le_trans (mul_le_mul_of_nonneg_right (ih ha) (exp_pos _).le)
    rw [bhattacharyya, bhattacharyya, Finset.sum_mul,
      ← (Fin.snocEquiv (fun i : Fin (n+1) => Outputs N Y i.val)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (mul_le_mul_of_nonneg_left ((hh z).hellinger (hp n) (hr n))
      (sqrt_nonneg _)).trans ?_
    rw [bhattacharyya, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [e, e, Fin.snocEquiv_apply, Fin.init_snoc, Fin.snoc_last,
      ← Real.sqrt_mul (mul_nonneg ((A x).nonneg z) ((A y).nonneg z))]
    exact le_of_eq (congrArg Real.sqrt (by ring))

theorem summable_logBound
    (hs : Summable (fun i => total (K i) * (1 - bhattacharyya (p i x) (p i y)))) :
    Summable (fun i => logBound (K i) (p i x) (p i y)) := by
  have hi : Summable (fun i => information (K i) (p i x) (p i y)) := by
    apply (hs.mul_left 4).congr
    intro i
    unfold information
    ring
  refine Summable.of_norm_bounded_eventually_nat (hi.mul_left 2) ?_
  filter_upwards [hi.tendsto_atTop_zero.eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)] with i he
  have he' : 1 / 2 ≤ max (1 - information (K i) (p i x) (p i y))
      (bhattacharyya (p i x) (p i y)) := le_max_of_le_left (by linarith)
  have hu := information_nonneg (K i) (p i x) (p i y)
  rw [logBound, Real.norm_of_nonneg (div_nonneg hu (by linarith)),
    div_le_iff₀ (by linarith)]
  nlinarith only [he', hu]

/-- One positive lower bound, simultaneous in horizon and policy. -/
theorem history_overlap (hp : ∀ i u, 0 < p i x u)
    (hr : ∀ i, 0 < bhattacharyya (p i x) (p i y))
    (hs : Summable (fun i => total (K i) * (1 - bhattacharyya (p i x) (p i y)))) :
    ∃ c > 0, ∀ (n : ℕ) (P : Θ → ProbDist (History (Outputs N Y) n) ℝ), Causal K p n P →
      c ≤ 1 - tvDist (P x) (P y) := by
  have hl := summable_logBound hs
  let C := ∑' i, logBound (K i) (p i x) (p i y)
  refine ⟨exp (-C) ^ 2 / 2, by positivity, fun n P h => ?_⟩
  have ha : exp (-C) ≤ bhattacharyya (P x) (P y) := by
    apply le_trans _ (h.bound hp hr)
    rw [exp_le_exp, neg_le_neg_iff]
    exact hl.sum_le_tsum _ fun i _ => div_nonneg (information_nonneg _ _ _)
      (le_max_of_le_right (hr i).le)
  have hu := pow_le_pow_left₀ (exp_pos _).le (ha.trans (ProbDist.affinity_overlap _ _)) 2
  rw [mul_pow, sq_sqrt (sub_nonneg.mpr (tvDist_le_one _ _)), sq_sqrt (by norm_num)] at hu
  exact (div_le_iff₀ two_pos).mpr hu

theorem Causal.requires {P : Sequence Θ (History (Outputs N Y))}
    (h : ∀ n, Causal K p n (P n))
    (hp : ∀ i u, 0 < p i x u) (hr : ∀ i, 0 < bhattacharyya (p i x) (p i y))
    (ht : Tendsto (fun n => 1 - tvDist (P n x) (P n y)) atTop (𝓝 0)) :
    ¬ Summable (fun i => total (K i) * (1 - bhattacharyya (p i x) (p i y))) := by
  intro hs
  obtain ⟨c, hc, he⟩ := history_overlap hp hr hs
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hc).exists
  exact hn.not_ge (he n _ (h n))

end Rati.Learning.BinaryLink
