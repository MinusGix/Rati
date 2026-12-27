/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactIndependence
import Rati.Condensation.PosteriorMean
import Rati.Condensation.ConditionalPeak

/-!
# Two entropy consequences of exact product observations

Having decoded the prescribed product channel, equality of one
conditional entropy per tuple suffices to check reverse simulation.
The entropy of the full message pays for peak likelihood ratios
at any r−1 positions and mean likelihood ratios elsewhere.
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

open Local Marginal Function

variable {E F S D : Type} [Fintype E] [Fintype F] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {k n r : ℕ} {z : F → Fin n → E}
    {s : F → S} {y : F → Fin n → D} {K : Channel E D ℝ}
    {j : Fin k → Fin n} {h : ν.Push (μ.iid n) z}

theorem ExactViews.letter_decisions (a : h.ExactViews s y K r) (u : 1 ≤ r) (i : Fin n) :
    ((h.letter i).observe s).decisions = K.decisions :=
  Channel.decisions_eq.mpr ⟨a.letter_forward u i,a.letter_recover u i⟩

theorem ExactViews.statistic (a : h.ExactViews s y K r) (u : 1 ≤ r) (i : Fin n)
    (f : (E → ℝ) → ℝ) :
    ν.p.expect (fun w => f (post ν z s w i)) = μ.posteriorMean K f :=
  ((h.letter i).posteriorMean s f).symm.trans (μ.posteriorMean_eq (a.letter_decisions u i) f)

/-- The forward law and decoder are fixed. Reverse simulation is
equivalent to conservation of conditional entropy of the named states. -/
theorem exact_iff_entropy (a : Function.FactorsThrough y s)
    (b : ∀ ⦃k : ℕ⦄ ⦃j : Fin k → Fin n⦄ (p : Injective j), k ≤ r →
      (h.select p).observe (view j ∘ y) = K.power k) :
    h.ExactViews s y K r ↔
      ∀ ⦃k : ℕ⦄ ⦃j : Fin k → Fin n⦄, Injective j → k ≤ r →
        ν.given (view j ∘ z) s = ν.given (view j ∘ z) (view j ∘ y) := by
  have t {k : ℕ} {j : Fin k → Fin n} (p : Injective j) :
      ((h.select p).observe s).BlackwellDominates ((h.select p).observe (view j ∘ y)) := by
    have := ν.nonempty.map y
    obtain ⟨g,e⟩ := (factorsThrough_iff y).mp a
    rw [e]
    exact ⟨_,(h.select p).observe_map s (view j ∘ g)⟩
  constructor
  · intro w k j p u
    apply (recover_iff (t p)).mp
    rw [b p u]
    exact w.recover p u
  intro e
  refine ⟨a,b,fun k j p u => ?_⟩
  rw [← b p u]
  exact (recover_iff (t p)).mpr (e p u)

theorem ExactViews.entropy [Nonempty E] (a : h.ExactViews s y K r)
    (u : 1 ≤ r) (b : r ≤ n) :
    n * μ.posteriorMean K (mean μ) + (r-1 : ℕ) *
      (μ.posteriorMean K (Local.peak μ) - μ.posteriorMean K (mean μ)) ≤ ν.H s := by
  obtain ⟨A,_,e⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n))
    (show r - 1 ≤ _ by simpa using (show r - 1 ≤ n by omega))
  have l := ν.p.expect_mono ((a.independent u).surprise (show A.card < r by omega) h)
  rw [← sum_expect] at l
  have g (i : Fin n) :
      ν.p.expect (fun v => if i ∈ A then Local.peak μ (post ν z s v i)
        else mean μ (post ν z s v i)) =
      μ.posteriorMean K (mean μ) + if i ∈ A then
        μ.posteriorMean K (Local.peak μ) - μ.posteriorMean K (mean μ) else 0 := by
    by_cases t : i ∈ A <;> simp only [t,↓reduceIte,a.statistic u,add_zero]
    ring
  simp only [g,Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,Finset.card_univ,Fintype.card_fin,e,nsmul_eq_mul] at l
  exact l

end Rati.Condensation.Law.Push
