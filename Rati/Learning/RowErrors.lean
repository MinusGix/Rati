/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.WeightedSimulation
import Rati.Learning.Randomization

/-!
# One simulator with a different error budget at each state

Use a convex set of unnormalized weights to include zero tolerances
in the same argument as positive tolerances.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
    (K : Channel X Y ℝ) (L : Channel X Z ℝ)

/-- One randomized rule obeys all the row budgets simultaneously. -/
def SimulatesRows (e : X → ℝ) :=
  ∃ G : Channel Y Z ℝ, ∀ x, tvDist (L x) (G.comp K x) ≤ e x

def affordable (e : X → ℝ) : Set (X → ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧ ∑ x, w x * e x ≤ 1}

theorem convex_affordable (e : X → ℝ) : Convex ℝ (affordable e) := by
  rintro w ⟨p,g⟩ v ⟨q,l⟩ a b ha hb s
  refine ⟨fun x => add_nonneg (mul_nonneg ha (p x)) (mul_nonneg hb (q x)),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [s,mul_le_mul_of_nonneg_left g ha,mul_le_mul_of_nonneg_left l hb]

private theorem scalar_bound {d e : ℝ} (h : 0 ≤ e)
    (b : ∀ t : ℝ, 0 ≤ t → t * e ≤ 1 → t * d ≤ 1) : d ≤ e := by
  rcases h.eq_or_lt with rfl|p
  · by_contra! u
    have v := b (2 / d) (by positivity) (by simp)
    rw [div_mul_cancel₀ _ u.ne'] at v
    norm_num at v
  have v := b (1 / e) (by positivity) (by rw [div_mul_cancel₀ _ p.ne'])
  rwa [one_div,inv_mul_le_iff₀ p,mul_one] at v

variable {K L} {e : X → ℝ}

theorem rows_iff_weights (p : ∀ x, 0 ≤ e x) :
    K.SimulatesRows L e ↔ K.SimulatesOn L (affordable e) 1 := by
  classical
  constructor
  · rintro ⟨G,g⟩
    exact ⟨G,fun w h => (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (g x) (h.1 x)).trans h.2⟩
  rintro ⟨G,g⟩
  refine ⟨G,fun x => scalar_bound (p x) fun t q u => ?_⟩
  let w := fun i => if i = x then t else 0
  have h : w ∈ affordable e := by
    refine ⟨by intro i; unfold w; split <;> simp [q],?_⟩
    simpa [w,ite_mul] using u
  simpa [meanError,w,ite_mul] using g w h

theorem SimulatesRows.optimum_le [Nonempty A] (h : K.SimulatesRows L e)
    {u : X → A → ℝ} {w : X → ℝ} (b : ∀ x a, u x a ∈ Icc 0 (w x)) :
    L.optimum u ≤ K.optimum u + ∑ x, w x * e x := by
  classical
  obtain ⟨G,g⟩ := h
  refine finMax_le_iff.mpr fun d => ?_
  let v x z := u x (d z)
  obtain ⟨a,t⟩ := deterministic G K v
  exact (score_le_mean K L G (u := v) (w := w) (fun x z => b x (d z))).trans
    (add_le_add (t.trans (le_finMax (K.payoff u) (d ∘ a)))
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (g x)
        ((b x (Classical.arbitrary A)).1.trans (b x (Classical.arbitrary A)).2)))

/-- Different bounded decision problems may use different rules.
Their comparison yields one rule that meets every row constraint. -/
theorem rows_iff [Nonempty Z] (p : ∀ x, 0 ≤ e x) :
    K.SimulatesRows L e ↔ ∀ (w : X → ℝ) (u : X → Z → ℝ),
      (∀ x z, u x z ∈ Icc 0 (w x)) → L.optimum u ≤ K.optimum u + ∑ x, w x * e x := by
  classical
  refine ⟨fun h _ _ b => h.optimum_le b,fun h => ?_⟩
  rw [rows_iff_weights p,simulatesOn_iff (convex_affordable e) (fun _ a => a.1)]
  rintro u ⟨w,l,g⟩
  obtain ⟨d,m⟩ := finMax_exists (K.payoff u)
  exact ⟨d,(le_finMax (L.payoff u) _root_.id).trans ((h w u g).trans
    (add_le_add m.le l.2))⟩

end Rati.Learning.Channel
