/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderSupport
import Rati.Condensation.ExactEntropy

/-!
# A computable lower bound for each prescribed channel

The expected single-letter support defect is a decision invariant.
It vanishes precisely for experiments equivalent to the distinguished bit.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    {D Y : Type} [Fintype S] [Fintype D] {K : Channel State D ℝ}
    {h : ν.Push ((square p).iid n) z} {d : F → Fin n → D} {y : Bool → F → Y}

def channelDefect (K : Channel State D ℝ) := (square p).posteriorMean K (defect p)

theorem channelDefect_observe {x : F → State} (a : ν.Push (square p) x) (s : F → S) :
    channelDefect p (a.observe s) = single p ν x s := by
  rw [channelDefect,a.posteriorMean]
  exact single_eq _ _ _ _

theorem channelDefect_bit : channelDefect p (bitChannel p) = 0 := by
  rw [bitChannel,channelDefect_observe,single,sub_eq_zero,eq_comm]
  exact (support_given _ _ _ _).2.mpr (triple_extremal p)

theorem channelDefect_spec (K : Channel State D ℝ) :
    0 ≤ channelDefect p K ∧
      (channelDefect p K = 0 ↔ K.decisions = (bitChannel p).decisions) := by
  obtain ⟨F,_,μ,x,t,a,rfl⟩ := (square p).realize_channel K
  have : Nonempty D := μ.nonempty.map t
  rw [channelDefect_observe]
  refine ⟨single_nonneg _ _ _ _,?_⟩
  constructor
  · intro c
    rw [single,sub_eq_zero,eq_comm] at c
    have e := (support_given p μ x t).2.mp c
    have u := bit_equivalent p a t (((optimum_iff p a t).2.mpr e).le)
    exact (Channel.decisions_eq.mpr u).symm
  intro u
  rw [← channelDefect_observe p a]
  exact ((square p).posteriorMean_eq u _).trans (channelDefect_bit p)

theorem channelDefect_le (a : h.ExactViews s d K r) (u : 1 ≤ r) (b : r ≤ n) :
    r * channelDefect p K ≤ whole p ν z s Finset.univ := by
  obtain ⟨A,_,e⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n))
    (show r ≤ _ by simpa using b)
  have v (i : Fin n) : single p ν (fresh z i) s = channelDefect p K :=
    (single_eq p ν (fresh z i) s).symm.trans (a.statistic u i _)
  refine le_trans ?_ (whole_le p A)
  rw [whole_add p (a.independent u) e.le]
  simp only [v,Finset.sum_const,e,nsmul_eq_mul,le_refl]

/-- A pair of explicit lower bounds, linear in the inspection size.
Both apply before and after adding independent private masks. -/
theorem finite_bounds (a : h.ExactViews s d K r) (u : 1 ≤ r) (b : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    let Δ := objective ν y s - n * binaryRate p.p
    let m := (square p).posteriorMean K (mean (square p))
    let l := (square p).posteriorMean K (Local.peak (square p))
    r * channelDefect p K ≤ Δ ∧
    r * channelDefect p K + (2 * price p - 1) *
      (n * m + (r-1 : ℕ) * (l - m) - n * common p) ≤ 2 * price p * Δ := by
  obtain ⟨v,w⟩ := bills p h f g s
  have e := channelDefect_le p a u b
  exact ⟨e.trans v,(add_le_add e (mul_le_mul_of_nonneg_left
    (sub_le_sub (a.entropy u b) le_rfl) (coeff_pos p).le)).trans w⟩

end Rati.Condensation.NoisyParity.Words.Order
