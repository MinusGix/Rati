/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenSimulation

/-!
# Passing from fixed labels to experiments about the noise

Two labelings with the same partition are interchangeable for
every noise level by one fixed pair of deterministic maps.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

variable {Y Z U V E F : Type} [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
  [Fintype E] [Fintype F] {ρ : Noise → Law E} {σ : Noise → Law F}

/-- The observations simulate each other by maps independent of the noise. -/
def Same (K : Channel Noise Y ℝ) (L : Channel Noise Z ℝ) :=
  K.BlackwellDominates L ∧ L.BlackwellDominates K

open Classical in
def record (ρ : Noise → Law E) (s : E → Y) : Channel Noise Y ℝ := ⟨fun n => (ρ n).p.map s⟩

theorem record_apply (ρ : Noise → Law E) (s : E → Y) (n : Noise) (y : Y) :
    record ρ s n y = (ρ n).mass s y := rfl

theorem push_record {f : E → F} (h : ∀ n, (ρ n).Push (σ n) f) (s : F → Y) :
    record ρ (s ∘ f) = record σ s := by
  ext n y
  exact (h n).mass s y

theorem coarser (ρ : Noise → Law E) {u : E → Y} {v : E → Z} (h : Function.FactorsThrough v u) :
    (record ρ u).BlackwellDominates (record ρ v) := by
  classical
  obtain ⟨w⟩ : Nonempty E := by
    by_contra! he
    have heq := (ρ crossingNoise).p.sum_eq_one
    simp at heq
  let g := Function.extend u v (fun _ => v w)
  have he : g ∘ u = v := h.extend_comp _
  refine ⟨Channel.ofDet g, ?_⟩
  ext n z
  rw [Channel.comp_apply, record_apply, ← he]
  refine ((ρ n).group_on u Finset.univ (fun _ => Finset.mem_univ _)
    (fun y => Channel.ofDet g y z)).trans ?_
  simp [Law.mass, mul_ite, eq_comm]

theorem same_partition (ρ : Noise → Law E) {u : E → Y} {v : E → Z}
    (h : ∀ w x, u w = u x ↔ v w = v x) :
    Same (record ρ u) (record ρ v) :=
  ⟨coarser ρ (fun w x => (h w x).mp), coarser ρ (fun w x => (h w x).mpr)⟩

theorem Same.tv {K : Channel Noise Y ℝ} {L : Channel Noise Z ℝ} (h : Same K L)
    (x y : Noise) : tvDist (K x) (K y) = tvDist (L x) (L y) :=
  le_antisymm (tvDist_le_of_blackwellDominates h.2 _ _) (tvDist_le_of_blackwellDominates h.1 _ _)

theorem Same.exchange {Y' Z' : Type} [Fintype Y'] [Fintype Z']
    {K : Channel Noise Y ℝ} {L : Channel Noise Z ℝ} {A : Channel Noise Y' ℝ}
    {B : Channel Noise Z' ℝ} (h : Same K A) (g : Same L B) (m n : ℕ) :
    (K.iid m).BlackwellDominates (L.iid n) ↔ (A.iid m).BlackwellDominates (B.iid n) :=
  ⟨fun e => (h.2.iid m).trans (e.trans (g.1.iid n)),
    fun e => (h.1.iid m).trans (e.trans (g.2.iid n))⟩

namespace Device

variable (D : Device) {μ : Law U} {ν : Law V} {proj : E → World U V}

def ordered (a : Design) := a.post.comp D.gates

theorem gate_record (b : Bool) : record square (gate b) = D.gates := by
  ext n j
  change (square n).mass (gate b) j = D.gateLaw n j
  cases j <;> cases b <;>
    simp [D.gate_yes, D.gate_no, Law.mass, Fintype.sum_prod_type, gate, square, cell] <;> ring

theorem flags_record (a : Design) {b : Bool} {u : Bool × U → Bool} {v : Bool × V → Bool}
    (hu : Risk.Marks μ u b a.q) (hv : Risk.Marks ν v b a.r) :
    record (fun n => law n μ ν) (Local.flags u v) = D.ordered a := by
  ext n z
  let f (i j : Bool) : ℝ := if (i, !i && j) = z then 1 else 0
  have hh : record (fun n => law n μ ν) (Local.flags u v) n z =
      (law n μ ν).p.expect (fun w => f (u w.1) (v w.2)) := by
    rw [record_apply, Law.mass, ProbDist.expect]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : (u w.1, !u w.1 && v w.2) = z <;> simp [f, Local.flags, Local.reply, h]
  rw [hh, Risk.paired n μ ν u v (fun _ _ i j => f i j)]
  simp only [hu _, hv _]
  rcases z with ⟨i, j⟩
  cases i <;> cases j <;> cases b <;>
    simp [f, cell, Risk.mix, ordered, gates, D.gate_yes, D.gate_no,
      Design.post, Design.draw, Design.sensitivity] <;> ring

/-- Exactly which representative is permitted at a given design noise. -/
def Fitted (t : Noise) (K : Channel Noise Y ℝ) : Prop :=
  (t.p ≤ star.p ∧ Same K D.gates) ∨
    (∃ h : star.p ≤ t.p, Same K (D.ordered ⟨t, h⟩))

theorem classify_ordered {s : World U V → Y} (a : Design)
    (h : Weak.InOrder a.noise (Axis.ofMask μ) (Axis.ofMask ν) s) :
    Same (record (fun n => law n μ ν) s) (D.ordered a) := by
  obtain ⟨u, v, rates, same⟩ := h
  obtain ⟨b, hu, hv⟩ := Risk.aligned_marks rates
  rw [← D.flags_record a hu hv]
  exact same_partition _ same

/-- The same encoder and projection work on every later noise
level. The design equation is imposed at one noise level only.
The extension law can vary with the later noise. -/
theorem classify {t : Noise} {A : Finset Bool → Type}
    [Fintype (A Finset.univ)] {a : (B : Finset Bool) → E → A B}
    (push : ∀ w, (ρ w).Push (law w μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (opt : worst (ρ t) (fun i => obs i ∘ proj) a = optimum t) :
    D.Fitted t (record ρ (a Finset.univ)) := by
  rcases (((fullSolution t).2 (push t) dec).mp opt).1 with ⟨lo, b, eq⟩|⟨hi, h⟩
  · refine Or.inl ⟨lo, ?_⟩
    have hs (n) : (ρ n).Push (square n) (bits ∘ proj) := fun v => bits_mass (push n) v.1 v.2
    rw [← D.gate_record b, ← push_record hs]
    exact same_partition _ eq
  right
  refine ⟨hi, ?_⟩
  obtain ⟨f, ord|ord, hf⟩ := h
  · rw [hf, push_record push]
    exact D.classify_ordered _ ord
  have ps := fun n => (push n).comp (swap_push n μ ν)
  have he : a Finset.univ = (f ∘ Prod.swap) ∘ (Prod.swap ∘ proj) := by
    rw [hf]
    rfl
  rw [he, push_record ps]
  exact D.classify_ordered _ ord

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
