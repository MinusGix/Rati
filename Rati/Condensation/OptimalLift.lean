/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.OptimalExchange
import Rati.Condensation.SignedLift
import Rati.Condensation.PerfectCommon
import Rati.Condensation.HistogramCharge

/-!
# Extending the pins to a change of law

At the optimum the two conditional entropies agree with their
targets. One signed lifting rule makes the two *expected reference
charges* agree with their targets under every reweighting, even
before taking the expectation over samples.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {x : Bool → E → X}
open Histogram

theorem optimal_transfers (h : ν.Push μ p) (o : price x h s = singleRate μ x)
    (r : 0 < singleRate μ x) : FibreDirections p (bill ν x p s) := by
  classical
  intro i
  obtain ⟨a,b,c,d,⟨u,v,k,l,m⟩,ne⟩ := optimal_exchange h o r i
  let δ (a w : F) : ℝ := if w = a then 1 else 0
  let diff (f : F → ℝ) := (f a - f b) - (f c - f d)
  let z := diff (bill ν x p s i)
  let t (w : F) := ((δ a w - δ b w) - (δ c w - δ d w)) / z
  have eval (f : F → ℝ) : ∑ w, t w * f w = diff f / z := by
    simp [t,div_mul_eq_mul_div,← Finset.sum_div,sub_mul,Finset.sum_sub_distrib,
      δ,ite_mul,diff]
  refine ⟨t,fun g => ?_,fun j => ?_⟩
  · simpa only [comp_apply,diff,u,v,sub_self,zero_div] using eval (g ∘ p)
  rw [eval]
  split
  · rename_i e
    rw [← e]
    exact div_self (sub_ne_zero.mpr ne)
  rename_i e
  have w : j = !i := by cases i <;> cases j <;> first | rfl | exact (e rfl).elim
  subst j
  unfold diff
  rw [bill_eq (ν:=ν) k m,bill_eq (ν:=ν) (x:=x) (p:=p) (i:=!i) l (by rwa [← u,← v]),
    sub_self,zero_div]

def target (μ : Law E) (x : Bool → E → X) (i : Bool) (e : E) :=
  surprise μ (reports x) e - surprise μ (x (!i)) e

theorem target_eq (μ : Law E) (x : Bool → E → X) (i : Bool) (e : E) :
    target μ x i e = μ.charge (x i) (x (!i)) e := by
  have z : μ.mass (fun w => (x i w,x (!i) w)) (x i e,x (!i) e) =
      μ.mass (reports x) (reports x e) :=
    mass_congr fun _ => by cases i <;> simp [reports,and_comm]
  rw [target,surprise,surprise,charge,z,neg_sub_neg]

theorem target_mean (h : ν.Push μ p) (o : price x h s = singleRate μ x) (i : Bool) :
    μ.p.expect (target μ x i) = ν.p.expect (bill ν x p s i) := by
  rw [funext (target_eq μ x i),expect_charge,bill,expect_charge]
  have t : tension ν (fun k => x k ∘ p) s = singleRate μ x :=
    le_antisymm ((tension_le_price _ h s).trans_eq o) (singleRate_le _ h _)
  exact ((h.given _ _).symm.trans ((private_bound _ ν s i).2.mp
    ((((pinned_iff x h s).mp t).1 i).trans (info_pull h x).symm)).symm)

theorem perfect_bill (h : ν.Push μ p) (o : price x h s = singleRate μ x)
    (r : singleRate μ x = 0) (i : Bool) :
    bill ν x p s i = target μ x i ∘ p := by
  let j := part x Finset.univ
  have read : FactorsThrough (j ∘ p) s :=
    optimal_reads h o fun k _ _ e => visible x _ (Finset.mem_univ k) e
  have perf : info μ x = μ.H j := perfect_information ((singleRate_zero_iff μ x).mp r)
  have base := target_mean h o i
  rw [funext (target_eq μ x i),expect_charge,bill,expect_charge] at base
  have k : μ.given (x i) (x (!i)) = μ.given (x i) j := by
    symm
    apply (private_bound x μ j i).2.mp
    have d : μ.given j (x i) = 0 :=
      (μ.given_zero_iff _ _).mpr (visible x _ (Finset.mem_univ i))
    rw [gained,d,sub_zero,perf]
  have a := (ν.given_eq_iff_posterior _ read).mp
    (base.symm.trans (k.trans (h.given _ _).symm))
  have b := (μ.given_eq_iff_posterior _ (visible x _ (Finset.mem_univ (!i)))).mp k
  funext w
  have u : ν.charge (x i ∘ p) (j ∘ p) w = μ.charge (x i) j (p w) := by
    rw [charge,charge,h.mass,show (fun u => ((x i ∘ p) u,(j ∘ p) u)) =
      (fun u => (x i u,j u)) ∘ p from rfl,h.mass]
    rfl
  rw [bill,charge_log,a,← charge_log,u,comp_apply,target_eq,charge_log,charge_log,b]

/-- One signed lift is exact at the optimum and balances both readers'
reference charges at every state. At rate zero the ordinary conditional
channel already does this. -/
theorem optimal_lift (h : ν.Push μ p) (o : price x h s = singleRate μ x) :
    ∃ K, SignedLift μ ν p K ∧ ∀ a i, ∑ b, K a b * bill ν x p s i b = target μ x i a := by
  classical
  rcases (singleRate_nonneg μ x).eq_or_lt with zero|pos
  · refine ⟨fun a b => h.conditional a b,⟨fun b => ?_,h.conditional_fixed⟩,fun a i => ?_⟩
    · simpa [ProbDist.expect,mul_ite] using h.conditional_mean (fun u => if u = b then 1 else 0)
    rw [perfect_bill h o zero.symm]
    exact h.conditional_fixed _ _
  exact h.signed_lift (optimal_transfers h o pos) _ (target_mean h o)

end Rati.Condensation.TwoReader.Experiment
