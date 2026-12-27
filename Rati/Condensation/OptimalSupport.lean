/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelOpening
import Rati.Condensation.ExperimentFloor

/-!
# The support of every optimal forecast

For an imperfect source, any label occurring at one state also
occurs at every state with either report in common. Iterating
this statement propagates the support across a whole component.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {u v : F} {t : ℝ}
    {x : Bool → E → X}
open Function

theorem reverse_price (x : Bool → E → X) (h : ν.Push μ p) (s : F → S) :
    price (fun i => x (!i)) h s = price x h s := by
  have a : μ.H (reports (fun i => x (!i))) = μ.H (reports x) :=
    μ.H_congr (by simp [reports,and_comm])
  rw [price_rates,price_rates,a]
  simp only [Bool.not_false,Bool.not_true]
  rw [max_comm (_ - _) (_ - _),add_comm (ν.given _ _) (ν.given _ _)]

theorem reverse_rate (μ : Law E) (x : Bool → E → X) :
    singleRate μ (fun i => x (!i)) = singleRate μ x := by
  obtain ⟨F,_,ν,p,q,h,b⟩ := floor_attained μ x
  obtain ⟨G,_,ρ,z,t,w,c⟩ := floor_attained μ (fun i => x (!i))
  refine le_antisymm ((singleRate_le _ h q).trans
    ((tension_le_price _ h q).trans_eq ((reverse_price x h _).trans b))) ?_
  exact (singleRate_le x w t).trans
    ((tension_le_price _ w t).trans_eq ((reverse_price x w _).symm.trans c))

private theorem propagate (h : ν.Push μ p) (r : 0 < singleRate μ x)
    (o : price x h s = singleRate μ x) (same : x false (p u) = x false (p v)) :
    ∃ w, p w = p v ∧ s w = s u := by
  by_contra! miss
  obtain ⟨d,g⟩ := opening h same miss
  let R := singleRate μ x
  let M := ν.mass p (p v)
  let H := μ.given (x true) (x false)
  have k : 0 < R * M := mul_pos r (ν.mass_pos _ _)
  let a := min (-1) (-(d*H+1)/(R*M))
  let t := exp a
  have b : t ∈ Ioo (0 : ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr
    ((min_le_left _ _).trans_lt (by norm_num))⟩
  obtain ⟨ρ,q,l,c,e⟩ := g t b
  rw [o] at c e
  have w := (tension_slack x l ((tension_le_price x l q).trans c)).1 false
  rw [Bool.not_false,l.given] at w
  have m : d*H < R*M*(-log t) := by
    rw [show log t = a from log_exp a]
    linarith only [(le_div_iff₀ k).mp (show a ≤ -(d*H+1)/(R*M) from min_le_right _ _)]
  have z := mul_lt_mul_of_pos_left m b.1
  unfold R M H at z
  linarith only [z,w,mul_le_mul_of_nonneg_left e r.le]

private theorem positive_support (h : ν.Push μ p) (r : 0 < singleRate μ x)
    (o : price x h s = singleRate μ x) (i : Bool) (same : x i (p u) = x i (p v)) :
    ∃ w, p w = p v ∧ s w = s u := by
  cases i
  · exact propagate h r o same
  exact propagate (x := fun j => x (!j)) h (r.trans_eq (reverse_rate μ x).symm)
    ((reverse_price x h s).trans (o.trans (reverse_rate μ x).symm)) same

theorem price_floor (x : Bool → E → X) (h : ν.Push μ p) (s : F → S) :
    singleRate μ x ≤ price x h s :=
  (singleRate_le x h s).trans (tension_le_price x h s)

theorem optimal_tie (h : ν.Push μ p) (o : price x h s = singleRate μ x) :
    (∀ i, ν.given s (x i ∘ p) - ν.given s p = singleRate μ x) ∧
      residualInfo ν (fun i => x i ∘ p) s = singleRate μ x := by
  let y := fun i => x i ∘ p
  have t : tension ν y s = singleRate μ x :=
    le_antisymm ((tension_le_price _ h s).trans_eq o) (singleRate_le _ h _)
  have k : hiddenEntropy ν y s = ν.given s p := by
    change objective ν y s - ν.given s p = _ at o
    rw [objective_eq_tension,t] at o
    linarith only [o]
  obtain ⟨l,r⟩ := tied_minimum x h t
  exact ⟨fun i => (congrArg (ν.given s (x i ∘ p) - ·) k.symm).trans (l i),r⟩

theorem perfect_rows (h : ν.Push μ p) (o : price x h s = 0) (i : Bool)
    (same : x i (p u) = x i (p v)) :
    ν.posterior s p (p u) = ν.posterior s p (p v) := by
  have a := le_antisymm ((price_floor x h s).trans_eq o) (singleRate_nonneg _ _)
  have b := (optimal_tie h (o.trans a.symm)).1 i
  rw [a] at b
  have g := (ν.given_eq_iff_posterior s (f := x i ∘ p) (g := p)
    (fun _ _ e => congrArg (x i) e)).mp (sub_eq_zero.mp b).symm
  rw [funext (g u),funext (g v),comp_apply,comp_apply,same]

theorem optimal_support (h : ν.Push μ p) (o : price x h s = singleRate μ x)
    (i : Bool) (same : x i (p u) = x i (p v)) :
    ∃ w, p w = p v ∧ s w = s u := by
  rcases (singleRate_nonneg μ x).eq_or_lt with a|r
  · have b := ν.posterior_pos s p u
    rw [perfect_rows h (o.trans a.symm) i same] at b
    exact ν.posterior_hit s p v _ b
  exact positive_support h r o i same

end Rati.Condensation.TwoReader.Experiment
