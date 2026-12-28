/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # A derivative ratio when the denominator grows without bound

Compare the numerator with a multiple of the denominator on a
sufficiently late interval. The integration constant disappears
after division. The numerator need not diverge.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {f f' g g' : ℝ → ℝ} {b c : ℝ}

private theorem lower_ratio (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in atTop, HasDerivAt g (g' x) x) (hp : ∀ᶠ x in atTop, 0 < g' x)
    (ht : Tendsto g atTop atTop) (hd : Tendsto (fun x => f' x / g' x) atTop (𝓝 c))
    (hb : b < c) : ∀ᶠ x in atTop, b < f x / g x := by
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hb
  obtain ⟨a, ha⟩ := eventually_atTop.1
    (hf.and (hg.and (hp.and (hd.eventually (lt_mem_nhds hd₂)))))
  have he (x : ℝ) (hx : a ≤ x) :
      HasDerivAt (fun y => f y - d * g y) (f' x - d * g' x) x :=
    (ha x hx).1.fun_sub ((ha x hx).2.1.const_mul d)
  have hm : MonotoneOn (fun y => f y - d * g y) (Ici a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (continuousOn_of_forall_continuousAt fun x hx => (he x hx).continuousAt)
      (f' := fun y => f' y - d * g' y)
      (fun x hx => (he x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    obtain ⟨h₁, h₂⟩ := (ha x (interior_subset hx)).2.2
    exact sub_nonneg.mpr ((lt_div_iff₀ h₁).mp h₂).le
  have hh := (ht.const_mul_atTop (sub_pos.mpr hd₁)).eventually
    (eventually_gt_atTop (d * g a - f a))
  filter_upwards [eventually_ge_atTop a, ht.eventually (eventually_gt_atTop 0), hh] with x hx hg' hu
  rw [lt_div_iff₀ hg']
  linarith only [hm self_mem_Ici hx hx, hu]

theorem tendsto_ratio_of_deriv (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in atTop, HasDerivAt g (g' x) x) (hp : ∀ᶠ x in atTop, 0 < g' x)
    (ht : Tendsto g atTop atTop) (hd : Tendsto (fun x => f' x / g' x) atTop (𝓝 c)) :
    Tendsto (fun x => f x / g x) atTop (𝓝 c) := by
  refine tendsto_order.mpr ⟨fun _ => lower_ratio hf hg hp ht hd, fun b hb => ?_⟩
  have hn : Tendsto (fun x => -f' x / g' x) atTop (𝓝 (-c)) := by
    simpa only [neg_div] using hd.neg
  have hf' : ∀ᶠ x in atTop, HasDerivAt (fun y => -f y) (-f' x) x :=
    hf.mono fun _ h => h.neg
  simpa only [neg_div, neg_lt_neg_iff] using lower_ratio hf' hg hp ht hn (neg_lt_neg hb)

end Rati.Learning
