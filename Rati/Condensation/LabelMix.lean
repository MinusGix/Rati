/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelReserve

/-!
# Price of the two components

The reserve can reveal the entire label word and ask both readers
to describe their entire binary words. Only its mass matters.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E}
    {d e : Draw (LabelRow F E n)} {η R C m : ℝ}

theorem Matched.mix (h : Matched w P r d) (j : Matched w P r e)
    (u : m ∈ Ioo (0 : ℝ) 1) : Matched w P r (d.mix e u) := by
  refine ⟨Draw.mix_all d e u (p := fun v => Same r v.2 (Draw.ofLaw (tensor (P ∘ v.1))))
    h.row j.row,fun s k f a => ?_⟩
  rw [Draw.map_eval,Draw.mix_eval,← Draw.map_eval,← Draw.map_eval,h.labels k f a,j.labels k f a]
  ring

omit [Fintype F] in
theorem mix_source (u : m ∈ Ioo (0 : ℝ) 1)
    (g : ∀ x, m * stateMass d x + (1 - m) * stateMass e x = (μ.iid n).p x)
    (f : (Fin n → E) → ℝ) :
    (d.mix e u).eval (fun v => v.2.eval f) = (μ.iid n).p.expect f := by
  rw [Draw.mix_eval,← stateMass_test,← stateMass_test,ProbDist.expect]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← mul_assoc,← add_mul,g]

omit [Fintype E] in
theorem mix_label_cost (u : m ∈ Ioo (0 : ℝ) 1) (l : 1 - m ≤ 2 * η)
    (b : e.cost ≤ log ((Fintype.card F : ℝ) ^ n + 1)) :
    (d.mix e u).cost ≤ log 2 + 2 * η * log ((Fintype.card F : ℝ) ^ n + 1) + d.cost := by
  have c := mul_le_mul l b e.cost_nonneg ((sub_pos.mpr u.2).le.trans l)
  linarith only [d.mix_cost_le e u,mul_le_of_le_one_left d.cost_nonneg u.2.le,c]

omit [Fintype E] [Fintype F] in
theorem mix_reader_cost (u : m ∈ Ioo (0 : ℝ) 1) (l : 1 - m ≤ 2 * η)
    {x : E → Bool} {H : ℝ} (b : ∀ i, rowEntropy x (d.get i) ≤ H) :
    (d.mix e u).eval (rowEntropy x) ≤ H + 2 * η * (n * log 2) := by
  have o : 0 ≤ d.eval (rowEntropy x) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (d.law.p.nonneg _) ((d.get i).2.law.H_nonneg _)
  have t := (d.law.p.expect_mono (f := rowEntropy x ∘ d.get) (g := fun _ => H) b).trans_eq
    (d.law.p.expect_const _)
  have j : e.eval (rowEntropy x) ≤ n * log 2 := by
    refine (e.law.p.expect_mono (g := fun _ => n * log 2) (fun i => ?_)).trans_eq
      (e.law.p.expect_const _)
    refine ((e.get i).2.law.H_card _).trans ?_
    simp [log_pow]
  rw [Draw.mix_eval]
  exact add_le_add ((mul_le_of_le_one_left o u.2.le).trans t)
    ((mul_le_mul_of_nonneg_left j (sub_pos.mpr u.2).le).trans
      (mul_le_mul_of_nonneg_right l (by positivity)))

variable {a : (Fin n → F) → ℝ}

theorem Share.shrink (h : Share w r (1 - η) a) (u : η ∈ Ioc (0 : ℝ) (1 / 2)) :
    Share w r ((1 - η)^2) (fun i => (1 - η) * a i) := by
  have s : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [u.2],sub_lt_self _ u.1⟩
  refine ⟨fun i => ⟨mul_nonneg s.1.le (h.mem i).1,
    (mul_le_of_le_one_left (h.mem i).1 s.2.le).trans (h.mem i).2⟩,fun z l f p => ?_⟩
  have b := congrArg ((1 - η) * ·) (h.local_mean l f p)
  simp only [Finset.mul_sum] at b
  convert b using 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end Rati.Condensation.Law.Marginal
