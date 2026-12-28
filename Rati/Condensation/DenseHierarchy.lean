/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CopyCutoffs
import Rati.Condensation.BiasCutoff
import Rati.Condensation.RadicalCutoff
import Rati.Condensation.RadicalFair

/-!
# Cutoff one, and all cutoffs near every bias

Failure of the copy test gives cutoff one. For a noncopyable
root of one half, every positive cutoff occurs densely.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ}

theorem cutoff_of_tag {D : Type} [Fintype D] {κ : Law D}
    (m : Mixed σ) (v : ExactCutoff (ExactCode σ (fun _ => id) (withTag σ id κ)) (r + 1)) :
    (cutoffBits σ (r+1)).Nonempty := by
  obtain ⟨_,_,_,t⟩ := (finite_cutoff_entry_iff σ.push_id
    (fun _ _ _ h => h) (both_info σ) m).mp v
  exact ⟨_,t⟩

theorem first_cutoff_iff (m : Mixed σ) :
    (cutoffBits σ 1).Nonempty ↔ ¬ ∃ n, 0 < n ∧ Supplies σ σ n 2 := by
  constructor
  · rintro ⟨x,p,v⟩ h
    obtain ⟨⟨_|k,l,t⟩,b⟩ := (exact_cutoff_iff (by decide : 1 ≤ 1)).mp v
    · omega
    have f := (finite_fraction_iff_one σ.push_id (fun _ _ _ a => a)
      (both_info σ) h).mpr ⟨k,t⟩
    obtain ⟨n,_,u,w,c⟩ := f.orders 1
    exact b ⟨n,u,c.mono le_rfl w⟩
  intro h
  apply cutoff_of_tag (κ := σ) (r := 0) m
  rw [exact_cutoff_iff le_rfl]
  simp only [tag_iff]
  exact ⟨supply_order_iff.mpr ⟨1,_,IsolatedDraw.one σ⟩,h⟩

theorem radical_dense {τ : Law Bool} {d : ℕ} (l : 0 < d)
    (u : ¬∃ k, d = 2 ^ k) (v : τ.p true ^ d = 1 / 2) (r : ℕ)
    {V : Set ℝ} (o : IsOpen V) (n : (V ∩ Ioo (0 : ℝ) 1).Nonempty) :
    (V ∩ cutoffBits τ (r+1)).Nonempty := by
  have m := ((uniform_iff τ (by decide : 1 < 2)).mp (half_draw l v)).1
  obtain ⟨_,_,t⟩ := radical_cutoff l u v r
  exact cutoff_dense m (cutoff_of_tag m t) o n

theorem cube_dense :
    ∃ τ : Law Bool, τ.p true ^ 3 = 1 / 2 ∧ ∀ (r : ℕ) (V : Set ℝ),
      IsOpen V → (V ∩ Ioo (0 : ℝ) 1).Nonempty → (V ∩ cutoffBits τ (r+1)).Nonempty := by
  obtain ⟨τ,h⟩ := half_exists (d := 3) (by decide)
  refine ⟨τ,h,fun r _ => radical_dense (by decide) ?_ h r⟩
  rintro ⟨k,e⟩
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow
    (show 3 ∣ 2 ^ k by rw [← e]))

end Rati.Condensation.TwoReader.Experiment
