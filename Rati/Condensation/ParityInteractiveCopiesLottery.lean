/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesLossPair
import Rati.Condensation.ParityInteractiveCopiesTie

/-!
# A public choice of reply before seeing the task
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning Disclosure
namespace Uncertain

/-- Expected loss when a publicly observable lottery selects the
protocol before a task is chosen independently of the realized draw.
The draw itself is external to each retained conversation. -/
def LotteryGuarantee (n : Noise) (μ : Law Bool) (i : Binary.Report) (W : Priors)
    (P : ProbDist Mode ℝ) (ε : ℝ) := Choice.Guarantees (menu n) (tasks μ i W) P ε

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {W : Priors} {t d : ℝ}
  (h : Range n i W t d) (e : μ.p i.2 = rate n)

include h e

/-- With a perfect hit reply available, precisely the lotteries
concentrated on available perfect hit replies have zero regret. -/
theorem early_lottery (x : switchNoise.p ≤ n.p) (r : n.p ≤ Disclosure.bit.limit.p)
    (P : ProbDist Mode ℝ) :
    LotteryGuarantee n μ i W P 0 ↔ ∀ m, P m ≠ 0 → Repeats n m ∧ (m = .bit ∨ m = .split) := by
  have a : Repeats n .bit := ⟨by decide,allowed_iff.mpr ⟨x,r⟩⟩
  have top (u) (b : u ∈ tasks μ i W) (m) (k : m ∈ menu n) : u m ≤ u .bit := by
    have t := task_loss h e a.1 k.1
    rw [(cost_zero (n := n) h.pos h.positive a.1 k.1).mpr (by simp [Mode.covers])] at t
    exact sub_nonpos.mp (t.2 ⟨u,b,rfl⟩)
  rw [LotteryGuarantee,Choice.zero_iff (show Mode.bit ∈ menu n from a) top]
  refine forall_congr' fun m => forall_congr' fun _ => and_congr_right fun g => ?_
  have v := task_loss h e g.1 a.1
  have k := cost_zero (n := n) h.pos h.positive g.1 a.1
  constructor
  · intro b
    obtain ⟨u,p,f⟩ := v.1
    have q := k.mp (f.symm.trans (sub_eq_zero.mpr (b u p).symm))
    simpa [Mode.covers] using q
  intro j u b
  rw [k.mpr (by rcases j with rfl|rfl <;> decide)] at v
  exact le_antisymm (top u b m g) (sub_nonpos.mp (v.2 ⟨u,b,rfl⟩))

variable (z : Disclosure.bit.limit.p < n.p)

include z

theorem strict_alternative (m : Mode) (v : m ∈ menu n) (l : m ≠ mark n) (k : m ≠ .both)
    (u : Mode → ℝ) (r : u ∈ tasks μ i W) :
    u m - u .both < cost (rate n) t d .both (mark n) := by
  have b : Repeats n .both := menu_both z
  have a := task_loss h e b.1 v.1
  refine lt_of_le_of_lt (a.2 ⟨u,r,rfl⟩) ?_
  rcases allowed_late z v with rfl|rfl|rfl|⟨rfl,g⟩
  · rw [(cost_zero (n := n) h.pos h.positive b.1 v.1).mpr (by decide)]
    exact (pair z h e).posY
  · exact (k rfl).elim
  · unfold mark at l ⊢
    split
    · exact reverse_lt h.pos h.positive n
    rename_i f
    exact (l (ite_eq_right f).symm).elim
  exact (l (ite_eq_left g).symm).elim

theorem lottery_game :
    let a := (losses n t d).1
    let b := (losses n t d).2
    IsLeast {ε | ∃ P, LotteryGuarantee n μ i W P ε} (Choice.risk a b) ∧
    Choice.risk a b < regret n t d ∧
    ∃ p : Choice.share a b ∈ Icc (0 : ℝ) 1, ∀ P, LotteryGuarantee n μ i W P (Choice.risk a b) ↔
      P = Choice.draw (mark n) .both (Choice.share a b) p := by
  have f := pair z h e
  have a := losses_first h.pos h.positive z
  rw [losses_eq] at a ⊢
  refine ⟨f.minimax,?_,Ioo_subset_Icc_self f.share_mem,f.unique (strict_alternative h e z)⟩
  exact f.improves.2.trans_le ((min_le_left _ _).trans_eq a.1)

omit e h in
theorem lottery_half (p : 0 < t) (v : 0 < d) :
    let a := (losses n t d).1
    let b := (losses n t d).2
    regret n t d / 2 ≤ Choice.risk a b ∧ Choice.share a b ≤ 1/2 ∧
    (Choice.risk a b = regret n t d / 2 ↔ heavy.limit.p < n.p ∧ t/(2-rate n) ≤ d) ∧
    (Choice.share a b = 1/2 ↔ heavy.limit.p < n.p ∧ t/(2-rate n) ≤ d) := by
  obtain ⟨r,x,y,a⟩ := losses_first p v z
  rw [← r,← a]
  exact Choice.half x y

omit e h z in
/-- At fixed late noise the randomization is fair from exactly
the contamination fraction where the deterministic winners tie. -/
theorem fair_iff {c : ℝ} (x : heavy.limit.p < n.p) (u : c ∈ Icc (0 : ℝ) 1) :
    let l := losses n (total c) (disagreement n c)
    Choice.share l.1 l.2 = 1/2 ↔ tieFraction n ≤ c := by
  have b := contaminated n (true,true) u
  have f := (lottery_half (order_limits.2.2.1.trans x) b.pos b.positive).2.2.2
  rw [and_iff_right x,late x,tie_iff] at f
  exact f

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
