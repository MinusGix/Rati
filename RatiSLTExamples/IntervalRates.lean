/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FasterRates
import RatiSLTExamples.CornerPrices

/-!
# Complete nonzero rates for a uniform interval of speeds

The lower endpoint changes the statistical widths exactly when
the true signal also has maximal magnitude. The upper endpoint
requires no correction, even at the critical speed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter Set MeasureTheory BinaryEvidence UnknownSpeed
open scoped Topology

variable {a b c x : ℝ}

def signalResolution (a x b : ℝ) :=
  if a = b ∧ |x| = 1 then noise b else rewardWidth b

def decayResolution (a x b : ℝ) :=
  if a = b ∧ |x| = 1 then cornerWidth b else speedWidth b

def intervalScale (a x b : ℝ) (k : ℕ) :=
  if a = b ∧ |x| = 1 then cornerScale b k id else stripScale b k id

theorem interval_rates (hac : a < c) (ha : 0 ≤ a) (ht : b ∈ Icc a c)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ≤ 1 / 2) :
    let ν := uniformSpeed hac
    SharpRates flat id ν x b (intervalScale a x b 0) (signalResolution a x b)
        (decayResolution a x b) ∧
      SharpRates cube productSignal ν x b (intervalScale a x b (productOrder x))
        (signalResolution a x b) (decayResolution a x b) := by
  have hv : b ∈ Icc 0 (1 / 2) := ⟨ha.trans ht.1,hb⟩
  rcases ht.1.eq_or_lt with he|he
  · subst a
    rcases hx.eq_or_lt with hz|hz
    · simpa [intervalScale,signalResolution,decayResolution,productOrder,hz] using
        uniform_corner hac hz hv
    simpa [intervalScale,signalResolution,decayResolution,productOrder,hz.ne,SharpAt] using
      faster_both (faster_mass_uniform hac ha le_rfl hac) hx' hv hz
  have hn : ¬ (a = b ∧ |x| = 1) := fun h => he.ne h.1
  simp only [intervalScale,signalResolution,decayResolution,ite_eq_right hn]
  exact uniform_sharp hac ha he ht.2 hx hx' hb

theorem intervalScale_eq (a x b : ℝ) (k n : ℕ) :
    intervalScale a x b k n =
      noise b n * signalResolution a x b n ^ k * decayResolution a x b n := by
  unfold intervalScale signalResolution decayResolution
  split <;> rfl

theorem interval_factor (hac : a < c) (ha : 0 ≤ a) (ht : b ∈ Icc a c)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ≤ 1 / 2) :
    HasLogRate (truth (path x b)) (fullFactor (uniformSpeed hac))
      (fun n => signalResolution a x b n ^ productOrder x) := by
  obtain ⟨hd,hl⟩ := interval_rates hac ha ht hx hx' hb
  refine ((hl.evidence.div hd.evidence).const_mul (by norm_num : (0 : ℝ) < 1/2)).congr
    (Eventually.of_forall fun _ a => (pairFactor_eq _ a).symm) ?_
  obtain ⟨_,_,he⟩ := hd.evidence
  filter_upwards [he] with n hn
  rw [div_eq_iff hn.1.ne',intervalScale_eq,intervalScale_eq]
  ring

theorem interval_decisions (hac : a < c) (ha : 0 ≤ a) (ht : b ∈ Icc a c)
    (hx : |x| = 1) (hb : b ≤ 1 / 2) :
    let ν := uniformSpeed hac
    ResidualRate x b (signalResolution a x b) (fullDirect ν) ∧
      ResidualRate x b (signalResolution a x b) (fullLatent ν) := by
  have hv : b ∈ Icc 0 (1 / 2) := ⟨ha.trans ht.1,hb⟩
  rcases ht.1.eq_or_lt with he|he
  · subst a
    have hs := faster_mass_uniform hac ha le_rfl hac
    have hc := corner_models hs hx hv ((speed_mem hac).mono fun _ h => h.1)
    rw [signalResolution,ite_eq_left (show b = b ∧ |x| = 1 from ⟨rfl,hx⟩)]
    exact hc.decisions hx
  have hn : ¬ (a = b ∧ |x| = 1) := fun h => he.ne h.1
  rw [signalResolution,ite_eq_right hn]
  exact boundary_decisions (speed_mass_uniform hac ha he ht.2) hx hv

end Rati.SLT.DiscountProbe.Ages.SpeedBand
