/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TailRange
import Rati.Learning.FractionPath

/-! # Intervals of endpoint mixtures

An interval describes the full posterior limit set. Every point
has a single realizing subsequence for all continuous payoffs.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b c x y u l r t ε : ℝ}
  {L : ℕ → ℝ → ℝ} {n : ℕ}
open SignRule
variable {φ : ℕ → ℕ} {p : ℝ}
open Tail Rati.Learning.Occupation

structure EndpointRange (μ : Measure ℝ) (L : ℕ → ℝ → ℝ) (a b : ℝ) : Prop
    extends AtRadius μ L where
  ordered : a ≤ b
  signs : ∀ p, MapClusterPt p atTop (fun n => probability μ (L n)) ↔ p ∈ Icc a b

variable [IsFiniteMeasure μ]

theorem AtRadius.interval (h : AtRadius μ L)
    (hs : Tendsto (fun n => probability μ (L (n + 1)) - probability μ (L n)) atTop (𝓝 0)) :
    ∃ a b, EndpointRange μ L a b := by
  let q := fun n => probability μ (L n)
  have hb (n : ℕ) : q n ∈ Icc (0 : ℝ) 1 := probability_mem h.nonzero (h.cont n) (h.pos n)
  have hh : IsBoundedUnder (· ≤ ·) atTop q :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hb n).2)
  have hl : IsBoundedUnder (· ≥ ·) atTop q :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (hb n).1)
  exact ⟨_, _, h, liminf_le_limsup hh hl, fun _ =>
    ⟨fun hc => ⟨hc.liminf_le hl, hc.le_limsup hh⟩,
      cluster_of_steps (MapClusterPt.liminf hh.isCoboundedUnder_ge hl)
        (MapClusterPt.limsup hl.isCoboundedUnder_le hh) hs⟩⟩

theorem AtRadius.full_range (h : AtRadius μ L)
    (hs : Tendsto (fun n => probability μ (L (n + 1)) - probability μ (L n)) atTop (𝓝 0))
    (hl : MapClusterPt (lower μ) atTop (fun n => probability μ (L n)))
    (hh : MapClusterPt (upper μ) atTop (fun n => probability μ (L n))) :
    EndpointRange μ L (lower μ) (upper μ) :=
  ⟨h, (Tail.range h.radius).2.1, fun _ => ⟨h.sign_range, cluster_of_steps hl hh hs⟩⟩

namespace EndpointRange
variable (h : EndpointRange μ L a b)
include h

theorem bounds : lower μ ≤ a ∧ b ≤ upper μ :=
  ⟨(h.sign_range ((h.signs a).mpr ⟨le_rfl, h.ordered⟩)).1,
    (h.sign_range ((h.signs b).mpr ⟨h.ordered, le_rfl⟩)).2⟩

theorem realize (hp : p ∈ Icc a b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun n => posteriorMean μ unitInterval g (slice (L (φ n)))) atTop
        (𝓝 (mix p (g (priorRadius μ)) (g (-priorRadius μ)))) := by
  obtain ⟨φ, hφ, ht⟩ := ((h.signs p).mpr hp).tendsto_subseq
  exact ⟨φ, hφ, fun _ hg => h.along hφ.tendsto_atTop ht hg⟩

theorem payoffs (hg : Continuous g) (c : ℝ) :
    MapClusterPt c atTop (fun n => posteriorMean μ unitInterval g (slice (L n))) ↔
      ∃ p ∈ Icc a b, mix p (g (priorRadius μ)) (g (-priorRadius μ)) = c := by
  rw [h.clusters hg c]
  constructor
  · rintro ⟨p, _, ht, he⟩
    exact ⟨p, (h.signs p).mp ht, he⟩
  rintro ⟨p, hp, he⟩
  have ht := (h.signs p).mpr hp
  exact ⟨p, h.sign_range ht, ht, he⟩


theorem sign_limit (he : a = b) :
    Tendsto (fun n => probability μ (L n)) atTop (𝓝 a) := by
  let q := fun n => probability μ (L n)
  have hb (n : ℕ) : q n ∈ Icc (0 : ℝ) 1 := probability_mem h.nonzero (h.cont n) (h.pos n)
  have hh : IsBoundedUnder (· ≤ ·) atTop q :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hb n).2)
  have hl : IsBoundedUnder (· ≥ ·) atTop q :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (hb n).1)
  have hi (p : ℝ) (hc : MapClusterPt p atTop q) : p = a := by
    simpa only [← he, Icc_self, mem_singleton_iff] using (h.signs p).mp hc
  exact tendsto_of_liminf_eq_limsup (hi _ (MapClusterPt.liminf hh.isCoboundedUnder_ge hl))
    (hi _ (MapClusterPt.limsup hl.isCoboundedUnder_le hh)) hh hl

/-- Exactly which continuous reports settle on this history. -/
theorem settles_iff (hg : Continuous g) :
    (∃ c, Tendsto (fun n => posteriorMean μ unitInterval g (slice (L n))) atTop (𝓝 c)) ↔
      a = b ∨ g (priorRadius μ) = g (-priorRadius μ) := by
  constructor
  · rintro ⟨c, hc⟩
    have hh (p : ℝ) (hp : p ∈ Icc a b) :
        mix p (g (priorRadius μ)) (g (-priorRadius μ)) = c := by
      obtain ⟨φ, hφ, ht⟩ := h.realize hp
      exact tendsto_nhds_unique (ht _ hg) (hc.comp hφ.tendsto_atTop)
    have he : (a - b) * (g (priorRadius μ) - g (-priorRadius μ)) = 0 := by
      unfold mix at hh
      linarith only [hh a ⟨le_rfl, h.ordered⟩, hh b ⟨h.ordered, le_rfl⟩]
    simpa only [mul_eq_zero, sub_eq_zero] using he
  rintro (he | he)
  · exact ⟨_, h.along (φ := id) tendsto_id (h.sign_limit he) hg⟩
  refine ⟨_, h.at_maximum hg (c := g (priorRadius μ)) fun x _ hx => ?_⟩
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    rw [hx]
  rw [abs_of_nonpos h] at hx
  exact (congrArg g (neg_eq_iff_eq_neg.mp hx)).trans he.symm


theorem laws (A : (ℝ → ℝ) → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun n => posteriorMean μ unitInterval g (slice (L (φ n)))) atTop (𝓝 (A g))) ↔
      ∃ p ∈ Icc a b, ∀ g : ℝ → ℝ, Continuous g →
        mix p (g (priorRadius μ)) (g (-priorRadius μ)) = A g := by
  constructor
  · rintro ⟨φ, hφ, ha⟩
    obtain ⟨p, _, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq
      (x := fun n => probability μ (L (φ n))) fun n =>
        probability_mem h.nonzero (h.cont _) (h.pos _)
    have hu := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    exact ⟨p, (h.signs p).mp (MapClusterPt.of_comp hu ht.mapClusterPt),
      fun g hg => tendsto_nhds_unique (h.along hu ht hg) ((ha _ hg).comp hψ.tendsto_atTop)⟩
  rintro ⟨p, hp, he⟩
  obtain ⟨φ, hφ, ha⟩ := h.realize hp
  exact ⟨φ, hφ, fun g hg => by rw [← he _ hg]; exact ha _ hg⟩

end EndpointRange
end Rati.SLT.ProductModel
