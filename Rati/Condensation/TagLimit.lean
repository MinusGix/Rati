/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TagEntropy

/-!
# Asymptotic restrictions for any sequence of successful lengths
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter Topology TagRate
variable {J D : Type} [Fintype J] [Fintype D] {σ : Law J} {κ : Law D}
    {n r : ℕ → ℕ} {b x C : ℝ}

namespace TagRate

theorem half_limit (g : Tendsto n atTop atTop)
    (h : Tendsto (fun i => r i / (n i : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun i => ((r i / 2 : ℕ) : ℝ) / n i) atTop (𝓝 (x/2)) := by
  have a : Tendsto (fun i => 1 / (n i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp g)
  have v := (h.sub a).div_const 2
  rw [sub_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le v (h.div_const 2) ?_ ?_
  · intro i
    have e : (r i:ℝ) ≤ 2 * ↑(r i / 2 : ℕ) + 1 := by exact_mod_cast (show
      r i ≤ 2 * (r i / 2) + 1 by omega)
    change ((r i:ℝ) / n i - 1 / (n i : ℝ)) / 2 ≤ _
    rw [← sub_div,div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith only [e]) (Nat.cast_nonneg _)
  intro i
  have e : 2 * (↑(r i / 2 : ℕ) : ℝ) ≤ r i := by exact_mod_cast (show
    2 * (r i / 2) ≤ r i by omega)
  change _ ≤ (r i:ℝ) / n i / 2
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (by linarith only [e]) (Nat.cast_nonneg _)

theorem upper (g : Tendsto n atTop atTop)
    (h : Tendsto (fun i => r i / (n i : ℝ)) atTop (𝓝 x))
    (v : ∀ᶠ i in atTop, (n i : ℝ) * profile b (↑(r i / 2 : ℕ) / (n i : ℝ)) ≤
      log (n i + 1 : ℝ) + n i * C) : profile b (x/2) ≤ C := by
  have p : Continuous (profile b) := binEntropy_continuous.add
    (continuous_id'.mul continuous_const)
  have a : Tendsto (fun i => log (n i : ℝ) / n i) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp g)
  have c : Tendsto (fun i => log 2 / (n i : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp g)
  have y := (c.add a).add_const C
  rw [zero_add,zero_add] at y
  refine le_of_tendsto_of_tendsto ((p.tendsto _).comp (half_limit g h)) y ?_
  filter_upwards [g.eventually (eventually_ge_atTop 1),v] with i l w
  have d : 1 ≤ (n i : ℝ) := by exact_mod_cast l
  have u := zero_lt_one.trans_le d
  have z := log_le_log (by positivity) (show (n i : ℝ) + 1 ≤ 2 * (n i : ℝ) by linarith only [d])
  rw [log_mul two_ne_zero u.ne'] at z
  change profile b _ ≤ log 2 / (n i : ℝ) + log (n i : ℝ) / (n i : ℝ) + C
  rw [← add_div,add_comm,← sub_le_iff_le_add',le_div_iff₀' u]
  linarith only [w,z]

end TagRate

theorem Supplies.limit (g : Tendsto n atTop atTop)
    (h : Tendsto (fun i => r i / (n i : ℝ)) atTop (𝓝 x))
    (v : ∀ᶠ i in atTop, r i ≤ n i ∧ Supplies σ κ (n i) (r i))
    (a : J) (p : 0 < b) (q : ∀ d, (1 + b) * (σ.p a * κ.p d) ≤ 1) :
    profile b (x/2) ≤ -log (σ.p a) := by
  apply upper g h
  filter_upwards [g.eventually (eventually_gt_atTop 0),v] with i l m
  exact m.2.entropy (by omega) (by omega) a p q

theorem Supplies.support_limit (g : Tendsto n atTop atTop)
    (h : Tendsto (fun i => r i / (n i : ℝ)) atTop (𝓝 x))
    (v : ∀ᶠ i in atTop, r i ≤ n i ∧ Supplies σ κ (n i) (r i))
    (p : 1 < Fintype.card J * Fintype.card D) :
    profile (↑(Fintype.card J * Fintype.card D - 1 : ℕ)) (x/2) ≤ log (Fintype.card J) := by
  apply upper g h
  filter_upwards [g.eventually (eventually_gt_atTop 0),v] with i l m
  exact m.2.support_entropy (by omega) (by omega) p

end Rati.Condensation.TwoReader.Experiment
