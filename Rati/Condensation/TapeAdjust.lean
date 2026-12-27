/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeApprox

/-!
# Exact restoration after averaging all the score layers

Set aside a fraction of the original product before using an
approximate design. The same reserve pays for the uniform error
of the average, regardless of the number of layers.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {j : Fin n → J} {d : J → F → U → E → ℝ}
    {v e : Draw (LabelRow F U n)} {η m R : ℝ} {b : (Fin n → F) → ℝ}
    {Q X : Type} {q : J → F → U → Q} {D : ℝ}
    {a : (Fin n → F) → (Fin n → U) → ℝ} {good : LabelRow F U n → Prop}
    {L V W B B' C' C₀ : ℝ}

theorem prior_rows (s : Source w κ μ z) (j : Fin n → J) (r : ℕ) :
    ∃ v : Draw (LabelRow F U n), Matched w (fun _ => κ) r v ∧ Exact μ z j v := by
  let v := (Draw.ofLaw (w.iid n)).map (fun y => (y,Draw.ofLaw (κ.iid n)))
  refine ⟨v,⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,fun x => ?_⟩
  have t : total z j v x = mix w z j (fun _ => (κ.iid n).p.prob) x := by
    apply ProbDist.expect_congr
    intro y
    exact (eval_observes z j x (v.get y)).symm
  exact t.trans (base s j x)

theorem Near.restore (l : Near w κ μ z j r (precision r n C η) good (μ.iid n).p.prob L)
    (s : Scale n r η) (a : Source w κ μ z) (p : Probes w κ μ z d C) (c : 1 ≤ C) :
    ∃ (v e : Draw (LabelRow F U n)) (o : 1 - η ∈ Ioo (0 : ℝ) 1),
      Matched w (fun _ => κ) r v ∧ (∀ i, good (v.get i)) ∧
      Matched w (fun _ => κ) r (v.mix e o) ∧ Exact μ z j (v.mix e o) ∧
      (v.mix e o).cost ≤ log 2 + 2 * η * log ((Fintype.card F : ℝ) ^ n + 1) + L := by
  obtain ⟨v,h,g,k,u⟩ := l
  obtain ⟨v',h',e⟩ := prior_rows a j r
  let m := 1 - η
  have o : m ∈ Ioo (0 : ℝ) 1 :=
    ⟨by unfold m; linarith only [s.mem.2],sub_lt_self _ s.mem.1⟩
  have share : Share w (n := n) r m (fun _ => m) := by
    refine ⟨fun _ => ⟨o.1.le,o.2.le⟩,fun _ _ _ _ => ?_⟩
    simp only [mul_comm _ m]
  have w' (x) : m * total z j v' x =
      mix w z j (fun _ y => m * (κ.iid n).p y) x := by
    rw [e x,← base a j x]
    simp only [mix,ProbDist.expect,Finset.mul_sum,mul_assoc,mul_left_comm m]
  have b (x) : |(m * total z j v' x - m * total z j v x) / (μ.iid n).p x| ≤
      precision r n C η := by
    rw [e x,← mul_sub,mul_div_assoc,abs_mul,abs_of_pos o.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) o.2.le).trans (u x)
  obtain ⟨r',t,b',f⟩ := split (Q := fun _ => (κ.iid n).p.prob) share o.2
    (fun _ => o.2) a p c s.mem.1 h' h (fun _ _ _ _ _ _ => rfl)
    (fun _ x => mul_le_mul_of_nonneg_right
      (show m ≤ 1 - η/2 by unfold m; linarith only [s.mem.1]) ((κ.iid n).p.nonneg x)) w' b
  have u' : 1 - m ≤ 2 * η := by unfold m; linarith only [s.mem.1]
  refine ⟨v,r',o,h,g,h.mix t o,fun x => ?_,(mix_label_cost o u' b').trans (add_le_add le_rfl k)⟩
  rw [total,combine,Draw.mix_eval]
  exact f x

end Rati.Condensation.Law.Marginal.Tape
