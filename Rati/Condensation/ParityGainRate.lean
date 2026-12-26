/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityConcentration

/-!
# The sharp gain per unit mass away from a label

Fixing both masks leaves a square. If less than half its mass is
exceptional, a positive gain can come only from isolating one agreement.
Otherwise use the full report information. Both slopes are attained.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set

variable {n : Noise} {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]

private theorem small_square (f : Bool × Bool → S) (z : S)
    (small : 1 - (square n).mass f z < 1 / 2)
    (change : f (false, false) ≠ z ∨ f (true, true) ≠ z) :
    1 - (square n).mass f z = (1 - n.p) / 2 ∧
    (square n).H f = binEntropy ((1 - n.p) / 2) := by
  classical
  have cases : (f (false, false) = z ↔ f (true, true) ≠ z) ∧
      f (false, true) = z ∧ f (true, false) = z := by
    norm_num [Law.mass,square,Fintype.sum_prod_type,Fintype.sum_bool,cell] at small
    split_ifs at small <;> grind [n.small,n.pos]
  let b := fun w => decide (f w = z)
  have prob : (square n).mass b true = (square n).mass f z := by simp [Law.mass,b]
  have mass : 1 - (square n).mass f z = (1 - n.p) / 2 := by
    norm_num [Law.mass,square,Fintype.sum_prod_type,Fintype.sum_bool,cell,cases.2.1,cases.2.2]
    split_ifs <;> grind
  have eq : (square n).H f = (square n).H b := by
    apply Law.H_congr
    rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> simp [b,cases.2.1,cases.2.2] <;> grind
  exact ⟨mass,by rw [eq,Law.H_binary,prob,← mass,binEntropy_one_sub]⟩

theorem square_rate (n : Noise) (f : Bool × Bool → S) (z : S) {k : ℝ}
    (report : 2 * (log 2 - binEntropy n.p) ≤ k)
    (gate : binEntropy ((1 - n.p) / 2) - binEntropy n.p ≤ k * ((1 - n.p) / 2)) :
    gain (square n) f Prod.fst Prod.snd ≤ k * (1 - (square n).mass f z) := by
  have pos : 0 ≤ k := (mul_nonneg (by norm_num) (sub_nonneg.mpr binEntropy_le_log_two)).trans report
  rcases le_or_gt (1 / 2 : ℝ) (1 - (square n).mass f z) with big | small
  · apply le_trans _ (mul_le_mul_of_nonneg_left big pos)
    unfold gain
    linarith only [square_joint n f,report]
  by_cases equal : f (false, false) = z ∧ f (true, true) = z
  · apply le_trans (sub_nonpos.mpr (square_merged n f z equal.1 equal.2))
    apply mul_nonneg pos
    apply sub_nonneg.mpr
    rw [← (square n).p.sum_eq_one]
    exact Finset.sum_le_sum fun w _ => by split <;> simp [(square n).p.nonneg]
  obtain ⟨mass,eq⟩ := small_square f z small (by tauto)
  have ne := binEntropy_pos (by linarith [n.small] : 0 < (1 - n.p) / 2)
    (by linarith [n.pos])
  have edge := square_boundary n f (ne.trans_eq eq.symm).ne'
  rw [gain,eq,mass]
  exact (sub_le_sub_left edge _).trans gate

/-- The best universal linear rate is the larger of the two prices,
even over all finite extensions and independent finite masks. -/
theorem gain_rate {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V}
    (push : ρ.Push (law n μ ν) proj) (s : E → S) (z : S) {k : ℝ}
    (report : 2 * (log 2 - binEntropy n.p) ≤ k)
    (gate : binEntropy ((1 - n.p) / 2) - binEntropy n.p ≤ k * ((1 - n.p) / 2)) :
    gain ρ s (obs false ∘ proj) (obs true ∘ proj) ≤ k * (1 - ρ.mass s z) := by
  classical
  rw [← price_away]
  apply gain_le push
  intro f _
  rw [price_away]
  exact square_rate n f z report gate

/-- Even Boolean tests on the original two bits force both prices. -/
theorem square_rate_iff (n : Noise) (k : ℝ) :
    (∀ f : Bool × Bool → Bool, gain (square n) f Prod.fst Prod.snd ≤
      k * (1 - (square n).mass f false)) ↔
    2 * (log 2 - binEntropy n.p) ≤ k ∧
      binEntropy ((1 - n.p) / 2) - binEntropy n.p ≤ k * ((1 - n.p) / 2) := by
  refine ⟨fun all => ⟨?_,?_⟩,fun h f => square_rate n f false h.1 h.2⟩
  · have a := all Prod.fst
    have half (b) : (square n).mass Prod.fst b = 1 / 2 := by
      cases b <;> norm_num [Law.mass,square,Fintype.sum_prod_type,Fintype.sum_bool,cell] <;> ring
    rw [gain,Law.H_binary,half,half,one_div,binEntropy_two_inv,edge_sum,column_sum] at a
    norm_num at a
    linarith only [a]
  let f := fun w : Bool × Bool => w.1 && w.2
  have a := all f
  have prob : 1 - (square n).mass f false = (1 - n.p) / 2 := by
    norm_num [Law.mass,square,Fintype.sum_prod_type,Fintype.sum_bool,cell,f]
    ring
  have eq := (small_square f false (by rw [prob]; linarith [n.pos]) (by simp [f])).2
  rw [gain,eq,prob,edge_sum,column_sum] at a
  norm_num [f] at a
  linarith only [a]

end Rati.Condensation.NoisyParity.Masks
