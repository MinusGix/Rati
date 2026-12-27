/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactViews
import Rati.Condensation.DecisionEntropy
import Rati.Condensation.LocalIndependence
import Rati.Learning.DecisionInvariance

/-!
# Reverse simulation forces independence on every selected tuple

Only equality of the decision sets is needed. The conclusion applies
to the full message, including all unrequested labels.
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

open Local Marginal Function

variable {E F S D : Type} [Fintype E] [Fintype F] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {k n r : ℕ} {z : F → Fin n → E}
    {s : F → S} {y : F → Fin n → D} {K : Channel E D ℝ}
    {j : Fin k → Fin n} {h : ν.Push (μ.iid n) z}

theorem ExactViews.decisions (a : h.ExactViews s y K r) (p : Injective j) (b : k ≤ r) :
    ((h.select p).observe s).decisions = (K.power k).decisions :=
  Channel.decisions_eq.mpr ⟨a.forward p b,a.recover p b⟩

/-- No decoding hypothesis is needed if the whole message is
already decision-equivalent on every nonempty selected subword. -/
theorem independent_of_decisions
    (d : ∀ ⦃k : ℕ⦄ ⦃j : Fin k → Fin n⦄ (p : Injective j), 1 ≤ k → k ≤ r →
      ((h.select p).observe s).decisions = (K.power k).decisions)
    (u : ∀ i, ((h.letter i).observe s).decisions = K.decisions) :
    Local.Independent ν z s r := by
  apply Local.Independent.of_add
  intro A b
  rcases A.eq_empty_or_nonempty with e|e
  · subst A
    simp only [Local.empty,Finset.sum_empty]
  obtain ⟨i,m⟩ := e
  let f := (Fintype.equivFinOfCardEq (show Fintype.card A = A.card by simp)).symm
  let j : Fin A.card → Fin n := fun l => (f l).val
  have inj : Injective j := fun _ _ v => f.injective (Subtype.ext v)
  have p := d inj (Finset.card_pos.mpr ⟨i,m⟩) b
  have c : ((h.select inj).observe s).decisions =
      (((h.letter i).iid A.card).observe (word A.card s)).decisions := by
    rw [p,observe_word]
    exact Channel.power_of_decisions (u i).symm _
  have t : ν.given (atSet z A) s = ν.given (view j ∘ z) s := by
    unfold Law.given
    refine congrArg (· - _) (ν.H_congr fun a v => ?_)
    simp only [Prod.mk.injEq,atSet,view,comp_apply,funext_iff]
    refine and_congr_left' ⟨fun h l => h (f l),fun h a => ?_⟩
    obtain ⟨l,rfl⟩ := f.surjective a
    exact h l
  have w (l) : ν.given (fresh z l) s = ν.given (fresh z i) s :=
    state_entropy_eq ((u l).trans (u i).symm)
  rw [t,state_entropy_eq c,iid_given]
  simp only [w,Finset.sum_const,nsmul_eq_mul]
  rfl

theorem ExactViews.independent (a : h.ExactViews s y K r) (b : 1 ≤ r) :
    Local.Independent ν z s r :=
  independent_of_decisions (h := h) (K := K) (fun _ _ p _ l => a.decisions p l)
    (fun i => Channel.decisions_eq.mpr ⟨a.letter_forward b i,a.letter_recover b i⟩)

end Rati.Condensation.Law.Push
