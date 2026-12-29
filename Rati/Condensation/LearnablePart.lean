/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CommonOverlap
import Rati.Learning.LabelLimit

/-!
# The most informative fact each reader can learn

A persistent link need not arise from identical laws. It suffices
that at least one reader fails to separate the two states in the limit.
A path may change readers at every step.
-/

noncomputable section
namespace Rati.Condensation.CommonRecovery
open Set Rati.Learning Filter
open scoped Topology

variable {I Θ A : Type} (S : Finset I)
  {Y : I → ℕ → Type} [∀ i n, Fintype (Y i n)]
  (F : ∀ i n, Channel Θ (Y i n) ℝ)

/-- Failure of pairwise separation, allowing changing observation alphabets. -/
def persistent (i : I) (x y : Θ) : Prop :=
  ¬ Tendsto (fun n => tvDist (F i n x) (F i n y)) atTop (𝓝 1)

def learnablePart : Θ → Set Θ := components S (persistent F)

section Labels
variable [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]

/-- Each reader can decode the label with vanishing worst-state error.
The decoders may differ between readers and between horizons. -/
def Learns (f : Θ → A) : Prop :=
  ∀ i ∈ S, Tendsto (fun n => (F i n).deficiency (Channel.ofDet f)) atTop (𝓝 0)

/-- A single universal property for all finite questions and readers. -/
theorem learns_iff (f : Θ → A) :
    Learns S F f ↔ Function.FactorsThrough f (learnablePart S F) := by
  rw [learnablePart, factors]
  constructor
  · intro h i k x y a
    by_contra e
    exact a (Channel.label_recovery_iff.mp (h i k) x y e)
  intro h i k
  exact Channel.label_recovery_iff.mpr fun x y e =>
    by_contra fun b => e (h i k x y b)

open scoped Classical in
theorem learns : Learns S F (learnablePart S F) :=
  (learns_iff S F _).mpr fun _ _ h => h

open scoped Classical in
/-- For accumulating observations, the maximal fact retains the entire
experiment precisely when all the remaining differences were invisible
at every finite horizon. -/
theorem limit_iff [∀ i n, Nonempty (Y i n)] {i : I} (k : i ∈ S)
    (h : Channel.Refining (F i)) :
    Channel.LimitExperiment (F i) (Channel.ofDet (learnablePart S F)) ↔
      ∀ x y, learnablePart S F x = learnablePart S F y →
        ∀ n, F i n x = F i n y := by
  rw [h.label_limit_iff]
  exact and_iff_left (Channel.label_recovery_iff.mp (learns S F i k))

/-- Any finite label which suffices in both directions for one reader
and which every reader learns has exactly these components as its fibers. -/
theorem unique [∀ i n, Nonempty (Y i n)] {i : I} (k : i ∈ S)
    (h : Channel.Refining (F i)) {f : Θ → A}
    (a : Learns S F f) (b : Channel.LimitExperiment (F i) (Channel.ofDet f)) (x y : Θ) :
    f x = f y ↔ learnablePart S F x = learnablePart S F y := by
  refine ⟨fun e => linked S (R := persistent F) k ?_, fun e => (learns_iff S F f).mp a e⟩
  intro c
  have d := (h.label_limit_iff.mp b).1 x y e
  simp only [d, tvDist_self] at c
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds c)

/-- When each experiment has a deterministic limit, taking the
common part commutes with passage to these limits. -/
theorem of_limits [∀ i n, Nonempty (Y i n)]
    {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] [∀ i, DecidableEq (Z i)]
    (o : (i : I) → Θ → Z i) (h : ∀ i ∈ S, Channel.Refining (F i))
    (l : ∀ i ∈ S, Channel.LimitExperiment (F i) (Channel.ofDet (o i))) :
    learnablePart S F = part o S := by
  apply of_views
  intro i k x y
  obtain ⟨a, b⟩ := (h i k).label_limit_iff.mp (l i k)
  refine ⟨fun c => by_contra fun e => c (b x y e), fun e c => ?_⟩
  simp only [a x y e, tvDist_self] at c
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds c)

end Labels

theorem persistent_iff {i : I} (h : Channel.Refining (F i)) (x y : Θ) :
    persistent F i x y ↔ ∃ t > 0, ∀ n, overlap (fun j => F j n) t i x y := by
  constructor
  · intro a
    by_contra e
    apply a
    refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb =>
      Eventually.of_forall fun n => (tvDist_le_one _ _).trans_lt hb⟩
    have u : ∃ n, ¬ overlap (fun j => F j n) ((1-b)/2) i x y :=
      not_forall.mp fun l => e ⟨_, by linarith, l⟩
    obtain ⟨m, hm⟩ := u
    unfold overlap at hm
    filter_upwards [eventually_ge_atTop m] with n hn
    have d := (Channel.simulates_zero.mpr (h hn)).row_separation x y
    linarith only [hm, hb, d]
  rintro ⟨t, ht, l⟩ a
  obtain ⟨n, hn⟩ := (a.eventually (lt_mem_nhds (show 1 - t < 1 by linarith))).exists
  exact not_lt_of_ge (le_sub_comm.mp (l n).le) hn

/-- For a refining reader, every sufficiently small positive cutoff
eventually gets a given link exactly right. The horizon may depend
on the cutoff. -/
theorem eventual_link {i : I} (h : Channel.Refining (F i)) (x y : Θ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      overlap (fun j => F j n) t i x y ↔ persistent F i x y := by
  by_cases a : persistent F i x y
  · obtain ⟨u, hu, l⟩ := (persistent_iff F h x y).mp a
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with t ht
    exact Eventually.of_forall fun n => iff_of_true (lt_trans ht (l n)) a
  filter_upwards [self_mem_nhdsWithin] with t ht
  have b := not_not.mp a
  filter_upwards [b.eventually (lt_mem_nhds (show 1 - t < 1 by
    exact sub_lt_self _ ht))] with n hn
  exact iff_of_false (fun hp => (not_lt_of_ge (le_sub_comm.mp hp.le)) hn) a

/-- On finitely many states and readers the entire finite graph
stabilizes at the learnable common part. The statement deliberately
takes a positive cutoff before letting the horizon grow. -/
theorem stabilizes [Finite Θ] (h : ∀ i ∈ S, Channel.Refining (F i)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      partAt S (fun i => F i n) t = learnablePart S F := by
  have a : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ (i : ↥S) x y,
      overlap (fun j => F j n) t i x y ↔ persistent F i x y := by
    simp_rw [eventually_all]
    exact fun i x y => eventual_link F (h i i.property) x y
  exact a.mono fun _ b => b.mono fun _ c =>
    congr S fun i k => c ⟨i, k⟩

end Rati.Condensation.CommonRecovery
