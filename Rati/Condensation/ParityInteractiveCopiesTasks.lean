/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesUncertain
import Rati.Condensation.ParityInteractiveCopiesPlan
import Rati.Learning.BalancedChoice

/-!
# The full reply menu reduces to two competing choices
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning Disclosure
namespace Uncertain

/-- One task specifies a common prior, action set and reward.
The observer sees which reply was used before choosing an action. -/
def tasks (μ : Law Bool) (i : Binary.Report) (W : Priors) : Set (Mode → ℝ) :=
  {f | ∃ w ∈ W, ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D)
    (u : Bool × Bool → D → ℝ), Channel.UnitPayoff u ∧
      f = fun m => (Dialogue.signal μ μ (record i m)).bayesValue w u}

def menu (n : Noise) := {m | Repeats n m}

/-- Once revealing the bit is too expensive, the strongest way
to disclose disagreement uses the common face while affordable,
then the rare face. -/
def mark (n : Noise) : Mode :=
  if n.p ≤ heavy.limit.p then .heavy else .rare

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {W : Priors} {t d : ℝ} {m k : Mode}

theorem task_gains (μ : Law Bool) (i : Binary.Report) (W : Priors) (m k : Mode) :
    (fun f : Mode → ℝ => f k - f m) '' tasks μ i W =
      (Dialogue.signal μ μ (record i m)).gainsOn (Dialogue.signal μ μ (record i k))
        ((fun w : ProbDist (Bool × Bool) ℝ => w.prob) '' W) := by
  ext z
  constructor
  · rintro ⟨_,⟨w,h,D,f,b,u,a,rfl⟩,rfl⟩
    exact mem_iUnion₂.mpr ⟨w.prob,⟨w,h,rfl⟩,(Channel.gains_iff _ _ w).mpr ⟨D,f,b,u,a,rfl⟩⟩
  intro u
  obtain ⟨_,⟨w,h,rfl⟩,v⟩ := mem_iUnion₂.mp u
  obtain ⟨D,f,b,r,a,u⟩ := (Channel.gains_iff _ _ w).mp v
  exact ⟨_,⟨w,h,D,f,b,r,a,rfl⟩,u.symm⟩

theorem mark_distinct (n : Noise) : mark n ≠ .both := by unfold mark; split <;> decide

variable (z : Disclosure.bit.limit.p < n.p)

include z in
theorem menu_both : Mode.both ∈ menu n :=
  ⟨by decide,allowed_iff.mpr (order_limits.1.trans (order_limits.2.1.trans z)).le⟩

include z in
theorem menu_mark : mark n ∈ menu n := by
  have f := (order_limits.1.trans (order_limits.2.1.trans z)).le
  unfold mark
  split
  · rename_i b
    exact ⟨by decide,allowed_iff.mpr ⟨f,b⟩⟩
  exact ⟨by decide,allowed_iff.mpr f⟩

include z in
theorem mark_covers (p : k ∈ menu n) (v : k ≠ .both) : (mark n).covers k := by
  unfold mark
  rcases allowed_late z p with rfl|rfl|rfl|⟨rfl,w⟩
  · exact .inl rfl
  · exact (v rfl).elim
  · split <;> decide
  rw [ite_eq_left w]
  decide

variable (h : Range n i W t d) (e : μ.p i.2 = rate n)

include h e in
theorem task_loss (x : m ≠ .full) (y : k ≠ .full) :
    IsGreatest ((fun f : Mode → ℝ => f k - f m) '' tasks μ i W) (cost (rate n) t d m k) := by
  rw [task_gains]
  exact gains h e x y

include h e z in
theorem pair :
    Choice.Pair (menu n) (tasks μ i W) (mark n) .both
      (cost (rate n) t d (mark n) .both) (cost (rate n) t d .both (mark n)) := by
  have a : Repeats n (mark n) := menu_mark z
  have b : Repeats n .both := menu_both z
  refine ⟨a,b,mark_distinct n,?_,task_loss h e a.1 b.1,task_loss h e b.1 a.1,?_,?_⟩
  · intro u r k g v
    have f := task_loss h e a.1 (show k ≠ .full from g.1)
    rw [(cost_zero (n := n) h.pos h.positive a.1 g.1).mpr (mark_covers z g v)] at f
    exact sub_nonpos.mp (f.2 ⟨u,r,rfl⟩)
  · refine lt_of_le_of_ne (cost_nonneg (n := n) h.pos h.positive a.1 b.1) (Ne.symm ?_)
    rw [ne_eq,cost_zero (n := n) h.pos h.positive a.1 b.1]
    unfold mark
    split <;> decide
  refine lt_of_le_of_ne (cost_nonneg (n := n) h.pos h.positive b.1 a.1) (Ne.symm ?_)
  rw [ne_eq,cost_zero (n := n) h.pos h.positive b.1 a.1]
  unfold mark
  split <;> decide

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
