/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ClosedDecision
import Rati.Learning.EmpiricalFrequency

/-!
# Topological restrictions on pointwise learning in finite experiments

The outcome alphabet can vary with n. If its probabilities are
continuous functions of the parameter, any pointwise limit in
probability has separable image and is of the first Lebesgue class.
The proof looks at the probabilities of reporting inside an open
decision region with a fixed buffer to its complement.
-/

noncomputable section
namespace Rati.Learning

open Filter Set TopologicalSpace
open scoped Topology

variable {A : ℕ → Type*} [∀ n, Fintype (A n)] {Y : Type*} [MetricSpace Y]

def ConcentratesAt (p : ∀ n, ProbDist (A n) ℝ) (E : ∀ n, A n → Y) (y : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (p n).chance (fun a => ε ≤ dist (E n a) y))
    atTop (𝓝 0)

namespace ConcentratesAt

variable {p : ∀ n, ProbDist (A n) ℝ} {E : ∀ n, A n → Y} {y z : Y}

private theorem cover {B : Type*} [Fintype B] (q : ProbDist B ℝ)
    {P Q : B → Prop} (h : ∀ b, P b ∨ Q b) : 1 ≤ q.chance P + q.chance Q := by
  refine le_trans ?_ (q.chance_or P Q)
  conv_lhs => rw [← q.expect_const 1]
  exact q.expect_mono fun b => by rw [ite_eq_left (h b)]

theorem unique (hy : ConcentratesAt p E y) (hz : ConcentratesAt p E z) : y = z := by
  by_contra h
  let r := dist y z / 2
  have hr : 0 < r := half_pos (dist_pos.mpr h)
  have ht := (hy r hr).add (hz r hr)
  rw [zero_add] at ht
  refine zero_lt_one.not_ge (ge_of_tendsto ht (Eventually.of_forall fun n => cover (p n) ?_))
  intro a
  unfold r
  by_contra! he
  linarith only [dist_triangle_left y z (E n a), he.1, he.2]

theorem mem_closure (hy : ConcentratesAt p E y) :
    y ∈ closure (⋃ n, range (E n)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := ((hy ε hε).eventually (gt_mem_nhds zero_lt_one)).exists
  have he : ∃ a, dist (E n a) y < ε := by
    by_contra! h
    refine hn.not_ge ?_
    conv_lhs => rw [← (p n).expect_const 1]
    exact (p n).expect_mono fun a => by rw [ite_eq_left (h a)]
  obtain ⟨a, ha⟩ := he
  exact ⟨E n a, mem_iUnion.mpr ⟨n, mem_range_self a⟩, by rwa [dist_comm]⟩

def margin (k : ℕ) := (1 : ℝ) / (k + 1)

theorem open_iff (hy : ConcentratesAt p E y) {U : Set Y} (ho : IsOpen U) :
    y ∈ U ↔ ∃ k : ℕ, ∀ᶠ n in atTop, 1 / 2 ≤
      (p n).chance (fun a => Metric.ball (E n a) (margin k) ⊆ U) := by
  constructor
  · intro hu
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp ho y hu
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, ?_⟩
    filter_upwards [(hy (ε / 2) (half_pos hε)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have ht := cover (p n) (P := fun a => ε / 2 ≤ dist (E n a) y)
      (Q := fun a => Metric.ball (E n a) (margin k) ⊆ U) (by
        intro a
        rcases le_total (ε / 2) (dist (E n a) y) with h | h
        · exact Or.inl h
        refine Or.inr fun u hu => he ?_
        have hh : dist u (E n a) < ε / 2 := lt_trans hu hk
        exact (dist_triangle u _ y).trans_lt (by linarith only [hh, h]))
    linarith only [ht, hn]
  rintro ⟨k, hk⟩
  by_contra h
  obtain ⟨n, hn, he⟩ := (hk.and ((hy (margin k) (by unfold margin; positivity)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  exact he.not_ge (hn.trans ((p n).chance_mono (fun a ha => le_of_not_gt fun ht =>
    h (ha (by rw [Metric.mem_ball, dist_comm]; exact ht)))))

variable {W : Type*} [MetricSpace W] {S : Set W} {g : W → Y}
  {K : ∀ n, W → ProbDist (A n) ℝ}
  (h : ∀ w ∈ S, ConcentratesAt (fun n => K n w) E (g w))
include h

omit [MetricSpace W] in
theorem separable : IsSeparable (g '' S) := by
  refine ⟨⋃ n, range (E n), countable_iUnion fun n => countable_range _, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (h w hw).mem_closure

theorem lebesgueOneOn (hk : ∀ n a, Continuous (fun w => K n w a)) :
    LebesgueOneOn g S := by
  intro U ho
  obtain ⟨p, hp⟩ := exists_surjective_nat (ℕ × ℕ)
  let H (k n : ℕ) (w : W) :=
    (K n w).chance (fun a => Metric.ball (E n a) (margin k) ⊆ U)
  have hh (k n : ℕ) : Continuous (H k n) := by
    unfold H ProbDist.chance ProbDist.expect
    exact continuous_finsetSum _ fun a _ => (hk n a).mul continuous_const
  refine ⟨fun i => ⋂ n ≥ (p i).2, {w | 1 / 2 ≤ H (p i).1 n w},
    fun i => isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hh _ _), fun w hw => ?_⟩
  rw [(h w hw).open_iff ho]
  simp only [mem_iInter, mem_ofPred_eq, eventually_atTop]
  constructor
  · rintro ⟨k, N, ht⟩
    obtain ⟨i, hi⟩ := hp (k, N)
    exact ⟨i, by rw [hi]; exact ht⟩
  · rintro ⟨i, ht⟩
    exact ⟨(p i).1, (p i).2, ht⟩

end ConcentratesAt

end Rati.Learning
