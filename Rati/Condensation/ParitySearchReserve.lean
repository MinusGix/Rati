/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearch
import Rati.Condensation.ParitySearchRise
import Rati.Condensation.ParityReserve

/-!
# One reusable mask with less than one bit of entropy

The two searches never need a mark larger than the second mark at
the peak. An idle atom and a rescaled event grid can therefore realize
every computed plan at a given resolution. The law can be chosen
before learning the noise.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

open EventGrid

variable {U : Type} [Fintype U] {μ : Law U} {N : ℕ} {t : ℝ}
  {o : Plan N} {n : Noise}

/-- The mask supplies both computed rates, for every noise. -/
def Serves (μ : Law U) (N : ℕ) : Prop :=
  ∀ {n : Noise} {o : Plan N}, Certified n o → Weak.HasEvent μ o.x ∧ Weak.HasEvent μ o.y

theorem reaches (h : 0 < N) (ht : star.r ≤ t)
    (g : Initial μ N ⌊t * N⌋₊) : Serves μ N := by
  have pay {i : ℕ} (le : (rate N i : ℝ) ≤ star.r) : Weak.HasEvent μ (rate N i : ℝ) := by
    rw [rate] at le ⊢
    push_cast at le ⊢
    exact g i (Nat.le_floor ((div_le_iff₀ (by positivity)).mp (le.trans ht)))
  intro n o c
  have k : star.q ≤ star.r := by linarith only [star.hq.2,star.hr.1]
  exact ⟨pay (c.below.fst.2.trans ((maxima n).1.trans k)),
    pay (c.below.snd.2.trans (maxima n).2)⟩

theorem Serves.bound (g : Serves μ N) (c : Certified n o) :
    (o.lo : ℝ) ≤ optimum n ∧ optimum n ≤ fixedValue n μ μ ∧
      fixedValue n μ μ ≤ o.price n ∧ o.price n ≤ (o.hi : ℝ) := by
  obtain ⟨x,y⟩ := g c
  exact ⟨c.lo,(fixed_bounds n μ μ).1,o.fixed_le_price n x y,c.hi⟩

theorem reusable (h : 0 < N) (l : star.r ≤ t) (u : t ≤ 1 / 2) :
    ∃ (A : Type) (_ : Fintype A) (α : Law A), Serves α N ∧
      (∀ k : ℕ, ⌊t * N⌋₊ < 2^k → Fintype.card A ≤ k+1) ∧ α.H id < reserveCost t := by
  obtain ⟨A,_,α,g,a,b⟩ := Initial.build h (show t ∈ Ioc (0:ℝ) (1/2) from
    ⟨by linarith only [l,star.hr.1],u⟩)
  exact ⟨A,inferInstance,α,reaches h l g,a,b⟩

theorem entropy_cap : reserveCost 0.147186 < 0.897126 * log 2 := by
  have a := (binary_spec (show (0.147186 : ℚ) ∈ Ioo 0 1 by decide +kernel)).2.trans_lt
    ((Rat.cast_lt (K := ℝ)).mpr (show (Bracket.binary 0.147186).hi < 0.417797 by decide +kernel))
  have b := ((Rat.cast_lt (K := ℝ)).mpr (show 0.693147 < (ln 2).lo by decide +kernel)).trans_le
    (ln_spec (by norm_num : (0:ℚ) < 2)).1
  norm_num at a b
  rw [reserveCost]
  linarith only [a,b]

/-- This version needs only a rational upper estimate of the peak mark. -/
theorem under_one_bit (h : 0 < N) :
    ∃ (A : Type) (_ : Fintype A) (α : Law A), Serves α N ∧
      (∀ k : ℕ, ⌊0.147186 * (N:ℝ)⌋₊ < 2^k → Fintype.card A ≤ k+1) ∧
      α.H id < 0.897126 * log 2 := by
  have l : star.r ≤ 0.147186 := by linarith only [Trial.peak_marks_precise.2.2]
  obtain ⟨A,_,α,g,a,b⟩ := reusable h l (by norm_num)
  exact ⟨A,inferInstance,α,g,a,b.trans entropy_cap⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Search
