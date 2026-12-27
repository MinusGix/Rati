/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesTrace
import Rati.Condensation.ParityInteractiveWidthGap
import Rati.Condensation.ParityInteractiveOrdered

/-!
# Optimal conversations with independent copies of one binary law
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {U V : Type} [Fintype U] [Fintype V]
  {μ : Law U} {ν : Law V} {d : ℕ} {z : ℝ × ℝ × ℝ}

/-- Optimize the common bias. The two samples are independent,
and the entire public conversation must be retained. -/
def attainable (n : Noise) :=
  {z | ∃ (μ : Law Bool) (d : ℕ), z ∈ (protocol d).available n μ μ}

theorem single (n : Noise) : value n < price n 1 := by
  rcases le_or_gt n.p switchNoise.p with h|h
  · exact (early h).trans_lt (OneMask.reply_gain (h.trans_lt order.2))
  exact (late h.le).trans_lt ((separate_gain n).mpr (threshold_lt.trans h))

theorem depth (a : z ∈ (protocol d).available n μ ν) (b : maxExcess z ≤ value n) :
    2 ≤ d := by
  by_contra! h
  exact (single n).not_ge (((antitone n (by omega : d ≤ 1)).trans
    ((Interactive.minimum n d).2 ⟨z,(protocol d).of_available a,rfl⟩)).trans b)

theorem necessary (agree : AgreeBelowHalf μ ν) (a : z ∈ (protocol d).available n μ ν)
    (b : maxExcess z ≤ value n) : value n ≤ maxExcess z ∧ Events n μ ν := by
  obtain ⟨_,_,_,k,m⟩ := public_table a
  exact converse agree k (maxExcess_mono m) b

theorem lower (agree : AgreeBelowHalf μ ν) (a : z ∈ (protocol d).available n μ ν) :
    value n ≤ maxExcess z := le_of_not_gt fun h => h.not_ge (necessary agree a h.le).1

theorem matched (h : switchNoise.p ≤ n.p) :
    Priority.cost n.p (rate n) (rate n) = value n := by
  have k := (rate_mem n).1
  have b := Dialogue.discount n k ⟨k,(unit n).2⟩
  rw [Priority.cost,max_eq_right b.le,value,after h,balanced_joint,max_self]

/-- Even when many turns are allowed, a single reply attains the
binary-copy bound as soon as the necessary events exist. -/
theorem send (k : 2 ≤ d) (h : Events n μ ν) :
    ∃ z ∈ (protocol d).available n μ ν, maxExcess z = value n := by
  rcases le_or_gt n.p switchNoise.p with l|l
  · have w : Weak.HasEvent μ (rate n) ∨ Weak.HasEvent ν (rate n) :=
      h.elim And.right fun p => .inl p.1
    obtain ⟨z,a,e⟩ := send_ordered (n := n) (r := 1) k
      (w.imp (fun g => ⟨g,Weak.HasEvent.full ν⟩) (fun g => ⟨g,Weak.HasEvent.full μ⟩))
    exact ⟨z,a,by rw [e,early l,before l,Dialogue.full_cost]⟩
  have p := h.resolve_left (fun g => l.not_ge g.1)
  obtain ⟨z,a,e⟩ := send_ordered (n := n) (μ := μ) (ν := ν) k (.inl p)
  exact ⟨z,a,e.trans (matched l.le)⟩

theorem events_iff (agree : AgreeBelowHalf μ ν) :
    (∃ z ∈ (protocol d).available n μ ν, maxExcess z = value n) ↔ 2 ≤ d ∧ Events n μ ν := by
  constructor
  · rintro ⟨_,a,e⟩
    exact ⟨depth a e.le,(necessary agree a e.le).2⟩
  exact fun k => send k.1 k.2

theorem fixed_iff {μ : Law Bool} :
    (∃ z ∈ (protocol d).available n μ μ, maxExcess z = value n) ↔
      2 ≤ d ∧ Weak.HasEvent μ (rate n) := by rw [events_iff (binary μ),events_same]

theorem minimum (n : Noise) : IsLeast (maxExcess '' attainable n) (value n) := by
  constructor
  · obtain ⟨μ,h⟩ := Weak.HasEvent.binary (unit n)
    obtain ⟨z,a,e⟩ := fixed_iff.mpr ⟨le_refl 2,h⟩
    exact ⟨z,⟨μ,2,a⟩,e⟩
  rintro _ ⟨_,⟨μ,_,a⟩,rfl⟩
  exact lower (binary μ) a

/-- Strict improvement needs distinct sub-half probabilities, one
available to each reader, irrespective of the number of turns. -/
theorem different (a : z ∈ (protocol d).available n μ ν) (b : maxExcess z < value n) :
    ∃ p q, Weak.HasEvent μ p ∧ Weak.HasEvent ν q ∧
      p ∈ Ioo (0 : ℝ) (1/2) ∧ q ∈ Ioo (0 : ℝ) (1/2) ∧ p ≠ q := by
  by_contra! h
  exact b.not_ge (lower (fun _ _ i j l r => h _ _ i j l r) a)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
