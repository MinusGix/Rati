/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramReports
import Rati.Condensation.HistogramSize

/-!
# An archive for two readers and every future statistical decision

One deterministic table on the visible pairs serves every source
on that alphabet. The statistical experiment for the unknown pair law
can be restored exactly at every length.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist
open Filter Topology

variable {E X Y : Type} [Fintype E] [Fintype X] [Fintype Y] {n : ℕ}

/-- Observe a word drawn independently from an unknown categorical law. -/
def experiment (E : Type) [Fintype E] (n : ℕ) : Channel (ProbDist E ℝ) (Sample E n) ℝ :=
  ⟨fun P => P.iid n⟩

/-- The complete word and its archive have the same decision value
for every task concerning the underlying probabilities. -/
theorem reuse_iff [Nonempty E] (K : Channel (Sample E n) Y ℝ) :
    (K.comp (experiment E n)).BlackwellDominates (experiment E n) ↔ Retains K := by
  rw [← iff_retains]
  constructor
  · rintro ⟨D,g⟩
    exact ⟨D,fun P => congrArg
      (fun T : Channel (ProbDist E ℝ) (Sample E n) ℝ => T P) g⟩
  rintro ⟨D,g⟩
  exact ⟨D,by ext P w; exact congrArg (fun p => p.prob w) (g P)⟩

open Classical in
def Reusable (s : Sample E n → Label E n) : Prop :=
  ((Channel.ofDet s).comp (experiment E n)).BlackwellDominates (experiment E n)

open Classical in
theorem reusable_iff [Nonempty E] (s : Sample E n → Label E n) :
    Reusable s ↔ Function.FactorsThrough (counts n) s :=
  (reuse_iff (Channel.ofDet s)).trans (retains_det s)

omit [Fintype Y] in
theorem Keeps.reusable [Nonempty E] {a : ℝ} {x : Bool → E → Y} {s : Sample E n → Label E n}
    (h : Keeps x s a) : Reusable s := by
  apply (reusable_iff s).mpr
  intro v w e
  rw [← h.1 v,← h.1 w,e]

/-- The excess bound is uniform in the alphabet of hidden states and
the observation maps. The stochastic decoder that re-creates the law
of the visible words uses neither of these nor the source probabilities. -/
def Archive (s : Sample (X × X) n → Label (X × X) n) (a : ℝ) : Prop :=
  Reusable s ∧ ∀ {F : Type} [Fintype F] (μ : Law F) (x : Bool → F → X),
    let y := words n x
    let z := s ∘ word n (reports x)
    Decodes y (raw y z) ∧ worst (μ.iid n) y (raw y z) ∈
      Icc (n * singleRate μ x) (n * singleRate μ x + a)

theorem archive (X : Type) [Fintype X] [Nonempty X] (n : ℕ) :
    ∃ s : Sample (X × X) n → Label (X × X) n,
      Archive s (allowance (Fintype.card (X × X)) n) := by
  obtain ⟨s,h,b⟩ := reports_only X n
  refine ⟨s,(reusable_iff s).mpr ?_,b⟩
  intro v w e
  rw [← h v,← h w,e]

theorem archive_limit (X : Type) [Fintype X] [Nonempty X] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Sample (X × X) n → Label (X × X) n, Archive s (n * ε) := by
  filter_upwards [allowance_small (Fintype.card (X × X)) he] with n b
  obtain ⟨s,r,c⟩ := archive X n
  refine ⟨s,r,fun μ x => ?_⟩
  obtain ⟨d,l,u⟩ := c μ x
  exact ⟨d,l,u.trans (by gcongr)⟩

end Rati.Condensation.TwoReader.Histogram
