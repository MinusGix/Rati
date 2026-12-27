/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeReserve

/-!
# Publishing the main list and its reserve

A plan supplies a sparse collection of private forecasts at every
retained public word. The sampling and correction steps use only
conditional moments, a bound on state probabilities and the amount
of probability left unused on each random tape.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {s : Finset (Fin n)} {f : (Fin n → E) → ℝ} {j : Fin n → J}
    {d : J → F → U → E → ℝ}
    {v e : Draw (LabelRow F U n)} {η m R : ℝ} {b : (Fin n → F) → ℝ}
    {good : LabelRow F U n → Prop} {q : (Fin n → F) → Lot U n}

structure Plan (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E)
    (j : Fin n → J) (r : ℕ) (m η R : ℝ) (good : LabelRow F U n → Prop)
    (b : (Fin n → F) → ℝ) (q : (Fin n → F) → Lot U n) : Prop where
  share : Share w r m b
  spare : ∀ y, b y < 1
  rows : ∀ y, 0 < b y → ∀ i, Same r ((q y).get i) (Draw.ofLaw (κ.iid n)) ∧
    good (y,(q y).get i) ∧ ∀ x, atom z j (y,(q y).get i) x ≤ R * (μ.iid n).p x
  floor : ∀ y u, b y * lotMass (q y) u ≤ (1 - η / 2) * (κ.iid n).p u

theorem Plan.start (a : Plan w κ μ z j r m η R good b q) (o : 0 < m) :
    ∃ v : Draw (LabelRow F U n), Matched w (fun _ => κ) r v ∧
      (∀ i, good (v.get i) ∧ ∀ x, atom z j (v.get i) x ≤ R * (μ.iid n).p x) ∧
      ∀ x, m * total z j v x = mix w z j (fun y u => b y * lotMass (q y) u) x := by
  obtain ⟨v,h,u,k⟩ := a.share.main_by (P := fun _ => κ) o q (good := fun t =>
    good t ∧ ∀ x, atom z j t x ≤ R * (μ.iid n).p x) a.rows
  refine ⟨v,h,u,fun x => ?_⟩
  have l := k (observes z j x)
  simp only [eval_observes] at l
  refine l.trans (ProbDist.expect_congr _ fun y => ?_)
  rw [lot_eval (q y) (observes z j x y),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem Plan.ceiling (a : Plan w κ μ z j r m η R good b q)
    (h : Source w κ μ z) (o : 0 ≤ η) (x : Fin n → E) :
    mix w z j (fun y u => b y * lotMass (q y) u) x ≤ (μ.iid n).p x := by
  refine le_trans ?_ (base h j x).le
  refine ProbDist.expect_mono _ fun y => Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_right ((a.floor y u).trans (mul_le_of_le_one_left
      ((κ.iid n).p.nonneg u) (sub_le_self _ (div_nonneg o zero_le_two)))) ?_
  · unfold observes
    split <;> norm_num

def Exact (μ : Law E) (z : J → F → U → E) (j : Fin n → J) (v : Draw (LabelRow F U n)) :=
  ∀ x, total z j v x = (μ.iid n).p x

theorem Plan.build (a : Plan w κ μ z j r m η R good b q) (h : Source w κ μ z)
    (p : Probes w κ μ z d C) (c : 1 ≤ C) (k : 0 ≤ R) (t : η ∈ Ioc (0 : ℝ) (1 / 2))
    (o : m ∈ Ioo (0 : ℝ) 1) (l : 1 - m ≤ 2 * η) :
    ∃ v e : Draw (LabelRow F U n), Matched w (fun _ => κ) r v ∧
      (∀ i, good (v.get i)) ∧ Matched w (fun _ => κ) r (v.mix e o) ∧
      Exact μ z j (v.mix e o) ∧
      (v.mix e o).cost ≤ tableCost (Fintype.card F) (Fintype.card E) r n C η R +
        listCost (Fintype.card F) n r + η * log ((Fintype.card F : ℝ) ^ n + 1) := by
  obtain ⟨v,l',b',g⟩ := a.start o.1
  obtain ⟨e,u,w',e',y⟩ := sample (j := j) (z := z) l' k (Ioo_subset_Icc_self o) c t
    (good := good) (fun i => (b' i).1) (fun i => (b' i).2)
    (fun x => (g x).trans_le (a.ceiling h t.1.le x))
  obtain ⟨D,D',s,i⟩ := split a.share o.2 a.spare h p c t.1 l' u
    (fun y l => lot_moments (P := fun _ => κ) (y := y) fun i => (a.rows y l i).1)
    a.floor g y
  refine ⟨e,D,u,w',u.mix D' o,fun x => ?_,(mix_label_cost o l s).trans ?_⟩
  · rw [total,combine,Draw.mix_eval]
    exact i x
  unfold tableCost
  linarith only [e']

end Rati.Condensation.Law.Marginal.Tape
