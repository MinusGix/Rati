/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueEarly

/-!
# Information on the continuous branch of equal singleton prices
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority

variable (n : Noise) {t u : ℝ}

/-- On the interval ending at the shortest full-budget reply, the
price equation singles out the first root, even at the endpoint. -/
theorem early_spec (h : t ∈ allowances n) (a : u ∈ Icc (0 : ℝ) (short n)) :
    early n t = u ↔ Priority.left n.p (firstMark n t) u = t := by
  constructor
  · rintro rfl
    exact (early_least n h).1.2
  intro e
  rcases (a.2.trans (short_mem n).2).eq_or_lt with k|lt
  · subst u
    have eq := h.2.antisymm ((first_price_cap n h).trans_eq e)
    rw [eq,early_full]
    exact (short_mem n).2.antisymm a.2
  exact early_unique n h ⟨a.1,lt⟩ e

private theorem inverse_continuous {m : ℝ} (g a : ℝ → ℝ)
    (b : ∀ t ∈ allowances n, g t ∈ Icc 0 m)
    (c : ContinuousOn a (allowances n))
    (e : ∀ t ∈ allowances n, ∀ y ∈ Icc (0 : ℝ) m, g t = y ↔ Priority.left n.p (a t) y = t) :
    ContinuousOn g (allowances n) := by
  let f : allowances n → Icc (0 : ℝ) m := fun t => ⟨_,b _ t.2⟩
  have graph : Function.graph f =
      {z : allowances n × Icc (0 : ℝ) m | Priority.left n.p (a z.1) z.2 = z.1} := by
    ext ⟨x,y⟩
    rw [Function.mem_graph,mem_ofPred_eq,Subtype.ext_iff]
    exact e _ x.2 _ y.2
  have cf : Continuous f := by
    rw [continuous_iff_isClosed_graph,graph]
    have h : Continuous fun z : allowances n × Icc (0 : ℝ) m => a z.1 :=
      (continuousOn_iff_continuous_domRestrict.mp c).comp continuous_fst
    have aux (u : allowances n × Icc (0 : ℝ) m → ℝ) (hu : Continuous u) :
        Continuous fun z => Priority.left n.p (u z) z.2 := by
      unfold Priority.left
      fun_prop
    exact isClosed_eq (aux _ h) (by fun_prop)
  exact continuousOn_iff_continuous_domRestrict.mpr cf.subtype_val

theorem first_cont : ContinuousOn (firstMark n) (allowances n) := by
  apply inverse_continuous n _ (fun _ => 0) (fun _ h => Ico_subset_Icc_self (first_price n h).1)
    continuousOn_const
  intro t h y a
  rw [left_zero]
  constructor
  · rintro rfl
    exact (first_price n h).2
  intro e
  exact fill_unique n zero_le_one (by rw [left_zero,side_one]; exact h.2.trans_lt (full_below n))
    a ((left_zero _ _).trans e)

theorem early_cont : ContinuousOn (early n) (allowances n) :=
  inverse_continuous n _ _ (fun _ h => ⟨(early_least n h).1.1.1,early_cap n h⟩)
    (first_cont n) (fun _ h _ a => early_spec n h a)

/-- Information about either report on the equal-allowance curve. -/
def disclosure (t : ℝ) := entropy n.p (firstMark n t) (early n t) - t

theorem disclosure_cont : ContinuousOn (disclosure n) (allowances n) := by
  have l := first_cont n
  have r := early_cont n
  unfold disclosure entropy second
  fun_prop

theorem disclosure_eq (h : t ∈ allowances n) :
    disclosure n t - (log 2 - binEntropy n.p) = t - joint n.p (firstMark n t) (early n t) := by
  rw [disclosure,joint,(first_price n h).2,(early_least n h).1.2]
  ring

/-- The information rises at least as fast as the expenditure. -/
theorem disclosure_growth (a : t ∈ allowances n) (b : u ∈ allowances n) (l : t ≤ u) :
    u - t ≤ disclosure n u - disclosure n t := by
  have j := joint_anti n ((first_rises n).monotoneOn a b l) (first_price n b).1.2.le
    ((early_rises n).monotoneOn a b l) (early_least n b).1.1.2
  linarith only [j,disclosure_eq n a,disclosure_eq n b]

theorem disclosure_strict : StrictMonoOn (disclosure n) (allowances n) :=
  fun _ a _ b l => sub_pos.mp ((sub_pos.mpr l).trans_le (disclosure_growth n a b l.le))

theorem gate_lt : binEntropy n.p / 2 < fullPrice n := by
  rw [full_eq,bit_reply]
  linarith only [mul_pos (sub_pos.mpr (full_unit n).2) (Diagonal.entropy_pos n)]

/-- The two rules for extending the mark agree everywhere on the
original interval, including the AND budget. -/
theorem disclosure_old (h : t ∈ budgets n) : disclosure n t = balancedInfo n t := by
  rw [disclosure,early_below n h.1 (h.2.trans_lt (gate_lt n)),balancedInfo]

end Rati.Condensation.NoisyParity.Masks.Dialogue
