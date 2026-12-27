/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TupleMoments
import Rati.Condensation.EquivalentLabels
import Rati.Condensation.InformationRoot

/-!
# How often can an exact message carry little surprise?

The tuple laws control every even moment of the average information
in the one-letter posteriors. The sum of their divergences from the
prior is a pointwise lower bound on the surprise of the entire message.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Marginal Local TwoReader.Experiment Function
variable {E F G S D : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G}
    {n r m : ℕ} {z : F → Fin n → E} {s : F → S} {y : F → Fin n → D}
    {p : G → E} {t : G → D} {h : ν.Push (μ.iid n) z}
    {b ε : ℝ}

theorem Push.ExactViews.tuples (g : ρ.Push μ p) (a : h.ExactViews s y (g.observe t) r) :
    Tuples ν y ρ t r := fun _ _ l u => (((h.exact_iff_posterior g a.read).mp a) l u).1

theorem Push.ExactViews.at_letter (g : ρ.Push μ p) (a : h.ExactViews s y (g.observe t) r)
    (u : 1 ≤ r) (w : F) (i : Fin n) :
    post ν z s w i = ρ.posterior p t (y w i) :=
  (((h.letter i).read_iff_posterior g (y := fun v => y v i)
    (fun _ _ e => congrFun (a.read e) i)).mp ⟨a.letter_law u i,a.letter_recover u i⟩).2 w

theorem Push.ExactViews.information (g : ρ.Push μ p) (a : h.ExactViews s y (g.observe t) r)
    (u : 1 ≤ r) (w : F) :
    (∑ i, mean μ (ρ.posterior p t (y w i))) ≤ -log (ν.mass s (s w)) := by
  simp_rw [← a.at_letter g u]
  exact individual_bound h s w

/-- Uniformly in the finite alphabet of the public labels. -/
theorem exact_shortfall (μ : Law E) (d : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r m : ℕ}, 0 < n → 0 < m → 2 * m ≤ r →
      ∀ {F S D : Type} [Fintype F] [Fintype S] [Fintype D]
        {ν : Law F} {z : F → Fin n → E} {h : ν.Push (μ.iid n) z}
        {s : F → S} {y : F → Fin n → D} {K : Channel E D ℝ} {b : ℝ},
        h.ExactViews s y K r → 0 ≤ b → b + ε ≤ mutualInfo μ.p K →
        ν.shortfall s (n * b) ≤ 2 * (n * b) * (C * m / n)^m := by
  obtain ⟨q,_,v⟩ := (Seed.weights_compact E).exists_isMaxOn ⟨_,Seed.in_weights μ id⟩
    (mean_continuous μ).abs.continuousOn
  let W := |mean μ q| + 1
  have j : 0 < W := by unfold W; positivity
  let η := ε / (2 * W)
  have e : 0 < η := by unfold η; positivity
  refine ⟨2 * exp 4 / η^2,by positivity,fun {n r m} a k l
    {F S D} _ _ _ {ν z h s y K b} u o i => ?_⟩
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  let I := mutualInfo μ.p (g.observe t)
  let M := fun y => mean μ (ρ.posterior p t y)
  have ht : ρ.p.expect (M ∘ t) = I := by
    rw [show I = _ from (posterior_information μ _).symm,g.posteriorMean]
    rfl
  have c (w) : |M (t w)| ≤ W := (v (ρ.posterior_simplex p t w)).trans
    (le_add_of_nonneg_right zero_le_one)
  have hI : I ≤ W :=
    ht.symm.trans_le ((ρ.p.expect_mono fun w => (abs_le.mp (c w)).2).trans_eq
      (ρ.p.expect_const _))
  have h' : 0 ≤ I := (add_nonneg o d.le).trans i
  let f := fun y => (I - M y) / (2 * W)
  have w : 0 < 2 * W := by positivity
  refine (u.tuples g).shortfall (f := f) a k l (mul_nonneg (Nat.cast_nonneg _) o) e ?_ ?_ ?_
  · simp only [f,comp_def,div_eq_mul_inv,ProbDist.expect_mul_const,ProbDist.expect_sub,
      ProbDist.expect_const]
    rw [show ρ.p.expect (fun w => M (t w)) = I from ht,sub_self,zero_mul]
  · intro x
    unfold f
    rw [abs_div,abs_of_pos w,div_le_one w,abs_le]
    constructor <;> linarith only [h',hI,(abs_le.mp (c x)).1,(abs_le.mp (c x)).2,j]
  intro x hx
  have s' : ∑ j, M (y x j) ≤ (n:ℝ) * b := (u.information g (by omega) x).trans hx.le
  have r : 0 < (n:ℝ) := Nat.cast_pos.mpr a
  unfold f η
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,div_right_comm,div_le_div_iff_of_pos_right w,le_div_iff₀ r]
  change b + ε ≤ I at i
  linarith only [s',mul_le_mul_of_nonneg_left i r.le]

end Rati.Condensation.Law
