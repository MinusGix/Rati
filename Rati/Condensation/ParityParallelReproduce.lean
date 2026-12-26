/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelGrid
import Rati.Condensation.ParityParallelLaws
import Rati.Condensation.ParityGridEntropy
import Rati.Condensation.ParityTrialCosts

/-!
# Reading the private event spectrum from one budget region
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  {μ : Law U} {ν : Law V} {σ : Law W} {τ : Law Z} {n : Noise} {d e : ℕ}

/-- Every separate budget feasible with μ and ν remains feasible
with σ and τ. Different codes may meet the different budgets. -/
def Reproduces (n : Noise) (μ : Law U) (ν : Law V) (σ : Law W) (τ : Law Z) : Prop :=
  ∀ z ∈ available n μ ν, ∃ w ∈ available n σ τ, w ≤ z

/-- The second law supplies every event size of the first. -/
def Supplies (μ : Law U) (σ : Law W) :=
  ∀ q, Weak.HasEvent μ q → Weak.HasEvent σ q

private theorem small_events
    (test : ∀ q, q ∈ Icc (0 : ℝ) (1 / 2) → Weak.HasEvent μ q → Weak.HasEvent σ q) :
    Supplies μ σ := by
  intro q h
  have b := event_bounds h
  rcases le_total q (1 / 2) with a|a
  · exact test q ⟨b.1,a⟩ h
  simpa using (test (1-q) ⟨sub_nonneg.mpr b.2,by linarith only [a]⟩ h.compl).compl

/-- When every mark up to one half costs less than a whole bit, the
boundary of just this region determines both event spectra. -/
theorem Reproduces.supplies (h : Reproduces n μ ν σ τ)
    (high : side n.p (1 / 2) < binEntropy n.p) : Supplies μ σ ∧ Supplies ν τ := by
  have use {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (1 / 2)) :
      q ∈ Ico (0 : ℝ) 1 ∧ side n.p q < binEntropy n.p :=
    ⟨⟨hq.1,hq.2.trans_lt (by norm_num)⟩,
      ((side_rises n).monotoneOn hq ⟨by norm_num,le_rfl⟩ hq.2).trans_lt high⟩
  have a := use (q := 0) ⟨le_rfl,by norm_num⟩
  constructor
  · apply small_events
    intro q hq hit
    exact ((fixed_region (use hq).1 a.1 (use hq).2 a.2).mp
      (h _ (marks n hit (Weak.HasEvent.empty ν)))).1
  apply small_events
  intro q hq hit
  exact ((fixed_region a.1 (use hq).1 a.2 (use hq).2).mp
    (h _ (marks n (Weak.HasEvent.empty μ) hit))).2

/-- One fixed noise that exposes every event probability. -/
def quarter : Noise := ⟨1/4,by norm_num,by norm_num⟩

theorem quarter_test : side quarter.p (1 / 2) < binEntropy quarter.p := by
  have t : (1/2 : ℚ) ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have s : quarter.p = ((1/4 : ℚ) : ℝ) := by norm_num [quarter]
  have a := (Trial.cost_estimates s t t).2.1
  have b := Bracket.binary_spec (Trial.noise_mem s)
  rw [s]
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using a.lt b (by decide +kernel)

theorem grid_reproduces (g : EventGrid μ d) (h : EventGrid ν e) :
    EventGrid.Covers σ d ∧ EventGrid.Covers τ e → Reproduces n μ ν σ τ := by
  rintro ⟨a,b⟩ z ok
  obtain ⟨i,j,hi,hj,le⟩ := (grid_iff g h).mp ⟨z,ok,le_rfl⟩
  exact ⟨_,marks n (a i hi) (b j hj),le⟩

theorem grid_test (g : EventGrid μ d) (h : EventGrid ν e) :
    Reproduces quarter μ ν σ τ ↔ EventGrid.Covers σ d ∧ EventGrid.Covers τ e := by
  refine ⟨fun k => ?_,grid_reproduces g h⟩
  obtain ⟨a,b⟩ := k.supplies quarter_test
  exact ⟨fun i hi => a _ (g.covers i hi),fun j hj => b _ (h.covers j hj)⟩

/-- Exact replacement at all noises with minimum support and minimum
entropy. For the lower bounds it suffices to match the old budgets at
a single noise. -/
theorem replace_grid (g : EventGrid μ d) :
    ∃ (W : Type) (_ : Fintype W) (σ : Law W), EventGrid σ d ∧
      (∀ n, Reproduces n μ μ σ σ ∧ Reproduces n σ σ μ μ) ∧
      σ.H id < 2 * log 2 ∧
      ∀ (V Z : Type) [Fintype V] [Fintype Z] (ν : Law V) (τ : Law Z),
        Reproduces quarter μ μ ν τ →
          (Fintype.card W ≤ Fintype.card V ∧ Fintype.card W ≤ Fintype.card Z) ∧
          (σ.H id ≤ ν.H id ∧ σ.H id ≤ τ.H id) := by
  obtain ⟨W,i,σ,h,c,a⟩ := EventGrid.optimal g.1
  refine ⟨W,i,σ,h,fun _ => ⟨grid_reproduces g g ⟨h.covers,h.covers⟩,
    grid_reproduces h h ⟨g.covers,g.covers⟩⟩,a.trans_lt (EventGrid.entropy_lt_two d),?_⟩
  intro V Z _ _ ν τ r
  obtain ⟨u,v⟩ := (grid_test g g).mp r
  exact ⟨⟨(c _).mpr (u.card g.1),(c _).mpr (v.card g.1)⟩,
    a.trans_le (u.entropy g.1),a.trans_le (v.entropy g.1)⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
