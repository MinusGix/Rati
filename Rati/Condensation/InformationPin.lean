/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DirectPrice
import Rati.Condensation.BlockGap
import Rati.Condensation.ObservationInformation

/-!
# How much information a forecast carries at minimum price

The direct price controls the deficit in information, even for a
forecast with no optimality assumption. For a target attainable at
the minimum, the deficit also bounds the increase in direct price.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

theorem information_pin {p : F → E} (h : ν.Push μ p) (o : price x h s = singleRate μ x) :
    ν.H s - ν.given s p = singleRate μ x + info μ x := by
  have k := (pinned_iff x h s).mp (le_antisymm
    ((tension_le_price _ h _).trans_eq o) (singleRate_le x h s))
  unfold gained at k
  linarith only [k.1 false,(optimal_tie h o).1 false]

theorem direct_pin (o : directPrice μ x K = singleRate μ x) :
    mutualInfo μ.p K = singleRate μ x + info μ x := by
  obtain ⟨F,_,ν,p,d,h,rfl⟩ := μ.realize_channel K
  rw [direct_observe] at o
  rw [h.mutualInfo_observe,information_pin h o]

/-- The loss of information relative to the optimum is bounded
by the two private slacks. -/
theorem information_deficit {p : F → E} (h : ν.Push μ p) (x : Bool → E → X) (s : F → S) :
    singleRate μ x * (singleRate μ x + info μ x - (ν.H s - ν.given s p)) ≤
      (price x h s - singleRate μ x) * privateSum μ x := by
  let y := fun i => x i ∘ p
  let v := price x h s
  have a := (tension_slack x h (tension_le_price x h s)).1 false
  have b := (tension_slack x h (tension_le_price x h s)).1 true
  rw [Bool.not_false,h.given] at a
  rw [Bool.not_true,h.given] at b
  have d : info μ x + ν.given s (y false) + ν.given s (y true) - ν.H s ≤
      v + ν.given s p := by
    unfold v
    rw [← info_pull h,price,sub_add_cancel]
    exact le_max_right _ _
  have e : ν.given s p ≤ hiddenEntropy ν y s :=
    ν.given_le _ (fun _ _ l => congrArg (reports x) l)
  have j : singleRate μ x + info μ x - (ν.H s - ν.given s p) ≤
      (v - help ν y s false) + (v - help ν y s true) := by
    unfold help
    linarith only [d,e,show singleRate μ x ≤ v from price_floor x h s]
  refine (mul_le_mul_of_nonneg_left j (singleRate_nonneg μ x)).trans ?_
  rw [mul_add,privateSum,mul_add]
  exact add_le_add a b

theorem direct_deficit (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    singleRate μ x * (singleRate μ x + info μ x - mutualInfo μ.p K) ≤
      (directPrice μ x K - singleRate μ x) * privateSum μ x := by
  obtain ⟨F,_,ν,p,d,h,rfl⟩ := μ.realize_channel K
  rw [direct_observe,h.mutualInfo_observe]
  exact information_deficit h x d

/-- High information forces the residual cost away from the
other two costs unless the price rises. -/
theorem information_surplus {p : F → E} (h : ν.Push μ p) (x : Bool → E → X) (s : F → S)
    (a : price x h s ≤ v) :
    singleRate μ x * ((ν.H s - ν.given s p) - (singleRate μ x + info μ x)) ≤
      (v - singleRate μ x) * (singleRate μ x + info μ x) := by
  let y := fun i => x i ∘ p
  have b := (tension_slack x h ((tension_le_price x h s).trans a)).2
  rw [info_pull h] at b
  have l : ν.given s (y false) ≤ v + ν.given s p :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (sub_le_iff_le_add.mp a))
  have r : ν.given s (y true) ≤ v + ν.given s p :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (sub_le_iff_le_add.mp a))
  have e : ν.given s p ≤ hiddenEntropy ν y s :=
    ν.given_le _ (fun _ _ q => congrArg (reports x) q)
  have d : ν.H s - ν.given s p - (singleRate μ x + info μ x) ≤
      (v - residualInfo ν y s) + (v - singleRate μ x) := by
    have f := joint_gap ν y s
    rw [info_pull h] at f
    linarith only [f,l,r,e]
  refine (mul_le_mul_of_nonneg_left d (singleRate_nonneg μ x)).trans ?_
  rw [mul_add,mul_add,add_comm ((v - _) * _),mul_comm _ (v - singleRate μ x)]
  exact add_le_add b le_rfl

theorem direct_surplus (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    singleRate μ x * (mutualInfo μ.p K - (singleRate μ x + info μ x)) ≤
      (directPrice μ x K - singleRate μ x) * (singleRate μ x + info μ x) := by
  obtain ⟨F,_,ν,p,d,h,rfl⟩ := μ.realize_channel K
  rw [direct_observe,h.mutualInfo_observe]
  exact information_surplus h x d le_rfl

omit [Fintype D] in
/-- Passing to a readout can raise the price by at most the
information lost. -/
theorem readout_loss {p : F → E} (h : ν.Push μ p) (x : Bool → E → X) {t : F → D}
    (d : FactorsThrough t s) :
    price x h t ≤ price x h s + (ν.given p t - ν.given p s) := by
  have j (i : Bool) : ν.given (x i ∘ p) t - ν.given (x i ∘ p) s ≤
      ν.given p t - ν.given p s :=
    ν.given_gap (fun _ _ e => congrArg (x i) e) d
  have c := ν.given_le p d
  obtain ⟨l,r,b⟩ := (price_iff x h s).mp le_rfl
  rw [price_iff]
  exact ⟨by linarith only [l,j false,c],by linarith only [r,j true,c],
    by linarith only [b,j false,j true]⟩

theorem Dominated.loss (a : Dominated μ x K (singleRate μ x)) :
    directPrice μ x K - singleRate μ x ≤ singleRate μ x + info μ x - mutualInfo μ.p K := by
  obtain ⟨F,B,i,j,ν,p,q,t,h,c,d,rfl⟩ := a.with_label
  rw [direct_observe,h.mutualInfo_observe]
  have k := information_pin h (le_antisymm c (price_floor _ _ _))
  linarith only [k,c,readout_loss h x d,ν.given_swap p t,ν.given_swap p q]

theorem Dominated.information (a : Dominated μ x K (singleRate μ x)) :
    mutualInfo μ.p K ≤ singleRate μ x + info μ x :=
  sub_nonneg.mp ((sub_nonneg.mpr (direct_floor μ x K)).trans a.loss)

theorem Dominated.direct_iff (a : Dominated μ x K (singleRate μ x)) :
    directPrice μ x K = singleRate μ x ↔ mutualInfo μ.p K = singleRate μ x + info μ x := by
  refine ⟨direct_pin,fun b => le_antisymm ?_ (direct_floor μ x K)⟩
  linarith only [a.loss,b]

theorem maximal_iff [Nonempty D] (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    directPrice μ x K = singleRate μ x ↔
      ExactAt μ x K (singleRate μ x) ∧ mutualInfo μ.p K = singleRate μ x + info μ x := by
  refine ⟨fun a => ⟨(direct_exact μ x K).mono a.le,direct_pin a⟩,?_⟩
  exact fun ⟨h,b⟩ => ((exact_iff_dominated.mp h).direct_iff).mpr b

end Rati.Condensation.TwoReader.Experiment
