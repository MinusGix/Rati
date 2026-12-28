/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RecurringValue
import Rati.Condensation.FifthBit
import Rati.Condensation.BitCopy
import Rati.Condensation.BitValues

/-!
# Why the signs at the other real images matter

The smaller root of 5p(1-p)=1 can copy itself indefinitely.
The number 1-2p belongs to the ring and field, even with signed
representatives at every order. It fails at the other root.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Marginal Marginal.Arithmetic
variable {σ : Law Bool}

theorem fifth_eval (t : ℝ) : aeval t fifth = 1 - 5*t*(1-t) := by
  simp only [fifth,map_sub,map_one,map_mul,aeval_C,aeval_X]
  norm_num

theorem fifth_no_event (z : aeval (σ.p true) fifth = 0) (l : σ.p true < 1 / 2)
    {n r : ℕ} : ¬ σ.IsolatedEvent n r (1 - 2 * σ.p true) := by
  rintro ⟨f,h⟩
  obtain ⟨F,v,t⟩ := mass_positive σ fifth f true
  rw [isolated_mass h] at v
  have g : F ≠ 0 := fun b => by rw [b,map_zero] at v; linarith
  have w : aeval (1-σ.p true) fifth = 0 := by
    rw [fifth_eval] at z ⊢
    linarith
  have e := transfer_zero fifth_irreducible z
    (H := F - (1 - C 2 * X)) (by rw [map_sub,map_sub,map_one,map_mul,aeval_C,aeval_X,v]; norm_num) w
  have p := t g (1-σ.p true) (by constructor <;> linarith [σ.pos true]) w
  simp only [map_sub,map_one,map_mul,aeval_X,aeval_C] at e
  norm_num at e
  linarith

/-- Even unlimited signed isolation and a positive complementary
coordinate do not imply that a single ordinary event exists. -/
theorem sign_gap :
    ∃ (σ : Law Bool) (q : ℝ), 5 * σ.p true * (1-σ.p true) = 1 ∧
      q = 1 - 2 * σ.p true ∧ q ∈ Ioo (0 : ℝ) 1 ∧
      FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) ∧
      Mixed σ ∧ q ∈ sourceRing σ ∧ q ∈ sourceField σ ∧ (∀ r, Signed σ r q) ∧
      Positive σ (1-q) ∧ ¬ Positive σ q ∧ ∀ n r, ¬ σ.IsolatedEvent n r q := by
  have c : Continuous (fun p : ℝ => aeval p fifth) := by
    simp_rw [fifth_eval]
    fun_prop
  obtain ⟨p,h,z⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    c.continuousOn (show (0 : ℝ) ∈ Ioo (aeval (1 / 2 : ℝ) fifth)
      (aeval (0 : ℝ) fifth) by rw [fifth_eval,fifth_eval]; norm_num)
  change aeval p fifth = 0 at z
  let σ := toss p ⟨h.1,by linarith [h.2]⟩
  have u : FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) :=
    finite_fraction_iff.mpr ((bit_orders_iff σ).mpr ⟨fifth,z,fifth_passes⟩)
  obtain ⟨m,b⟩ := finite_tag_arithmetic_iff.mp u
  have x : p ∈ sourceField σ := (b true).1
  have y : Positive σ p := (b true).2
  have a : 1-2*p ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [h.1,h.2]
  have f : 1-2*p ∈ sourceField σ := by rw [two_mul]; exact sub_mem (one_mem _) (add_mem x x)
  have t : Positive σ (1-(1-2*p)) := by rw [sub_sub_cancel,two_mul]; exact y.add y
  have no (n r) : ¬ σ.IsolatedEvent n r (1-2*p) := fifth_no_event z h.2
  refine ⟨σ,1-2*p,?_,rfl,a,u,m,?_,f,?_,t,fun i =>
    no _ 0 ((recurring_iff a).mpr ⟨m,f,i,t⟩ 0).choose_spec,no⟩
  · rw [fifth_eval,sub_eq_zero] at z
    exact z.symm
  · rw [two_mul]
    exact sub_mem (one_mem _) (add_mem y.mem y.mem)
  intro r
  obtain ⟨n,g,v⟩ := tag_isolated_iff.mp u.orders r
  obtain ⟨k,w,e⟩ := signed_of_event (row_event v true)
  change Realizes σ r p w at e
  refine ⟨k,fun a => 1 - 2 * w a,?_⟩
  simpa using (Realizes.const σ k r 1).sub (e.scale 2)

end Rati.Condensation.TwoReader.Experiment
