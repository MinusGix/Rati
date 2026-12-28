/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BiasPowers
import Rati.Condensation.RepeatableParts
import Rati.Condensation.BiasCutoff

/-!
# Countable sets of attainable tag biases

For each length there are only finitely many deterministic
functions into a bit. The same observation applies at every
order, at a specified cutoff, and under repeatability.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {r k : ℕ} {x : ℝ}

/-- Meets each open set that contains an interior bias. -/
def DenseBiases (S : Set ℝ) : Prop :=
  ∀ V : Set ℝ, IsOpen V → (V ∩ Ioo (0 : ℝ) 1).Nonempty → (V ∩ S).Nonempty

theorem finiteBits_countable (σ : Law E) (r : ℕ) : (finiteBits σ r).Countable := by
  classical
  let mass (n : ℕ) (f : (Fin n → E) → Bool) := (σ.iid n).mass f true
  apply (countable_iUnion fun n => countable_range (mass n)).mono
  rintro y ⟨hy,n,he⟩
  obtain ⟨f,hf⟩ := (event_toss hy).mp he
  exact mem_iUnion.mpr ⟨n,f,hf.push true⟩

theorem finiteBits_mono (h : k ≤ r) : finiteBits σ r ⊆ finiteBits σ k := by
  rintro y ⟨hy,n,he⟩
  obtain ⟨f,hf⟩ := (event_toss hy).mp he
  exact ⟨hy,n,(event_toss hy).mpr ⟨f,hf.mono h⟩⟩

theorem cutoffBits_countable (σ : Law E) (r : ℕ) : (cutoffBits σ (r+1)).Countable :=
  (finiteBits_countable σ r).mono fun _ hx => (cutoffBits_iff.mp hx).1

theorem splitValues_iff_finite :
    x ∈ splitValues σ ↔ ∀ j, x ∈ finiteBits σ j :=
  ⟨fun h j => ⟨h.1,h.2 j⟩,fun h => ⟨(h 0).1,fun j => (h j).2⟩⟩

theorem splitValues_countable (σ : Law E) : (splitValues σ).Countable :=
  (finiteBits_countable σ 0).mono fun _ hx => splitValues_iff_finite.mp hx 0

theorem splitValues_dense (h : (splitValues σ).Nonempty) : DenseBiases (splitValues σ) := by
  obtain ⟨q,hq⟩ := h
  intro V
  apply dense_of_powers hq hq.1
  · exact fun _ hx => splitValues_iff_finite.mpr fun i =>
      finiteBits_compl (splitValues_iff_finite.mp hx i)
  exact fun _ hx _ l => splitValues_iff_finite.mpr fun i =>
    finiteBits_pow (splitValues_iff_finite.mp hx i) l

end Rati.Condensation.TwoReader.Experiment
