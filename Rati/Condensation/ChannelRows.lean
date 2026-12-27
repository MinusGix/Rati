/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RationalSupply
import Rati.Condensation.SharedZero

/-!
# The row probabilities of a free channel

Decision equivalence with the common part means the channel
can be realized by a rule on that part with one independent
seed. A single free test forces each of its rows to be
sampleable from the remaining shared word.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}
    {A : Type} [Fintype A] {M m : ℕ}

theorem shared_rule (μ : Law E) (j : E → J) {K : Channel E D ℝ}
    (a : (μ.push_id.observe j).decisions = K.decisions) :
    ∃ (U : Type) (_ : Fintype U) (τ : Law U) (f : J × U → D),
      (μ.prod_fst τ).observe (f ∘ Prod.map j id) = K := by
  obtain ⟨L,e⟩ := (Channel.decisions_eq.mp a).1
  obtain ⟨U,_,τ,f,v,_⟩ := μ.push_id.simulate_rule j L
  exact ⟨_,inferInstance,τ,f,v.trans e⟩

omit [Fintype D] in
theorem shared_rule_joint (u : μ.Push σ j) (ν : Law F) (f : J × F → D) (x : J) (d : D) :
    (μ.prod ν).mass (fun w => (j w.1,f (j w.1,w.2))) (x,d) =
      σ.p x * ν.mass (fun z => f (x,z)) d := by
  rw [← u x,← prod_mass μ ν j (fun z => f (x,z)) (x,d)]
  apply mass_congr
  rintro ⟨a,b⟩
  by_cases l : j a = x <;> simp [l]

omit [Fintype J] in
theorem shared_rule_row (μ : Law E) (ν : Law F) (j : E → J) (f : J × F → D)
    (e : E) (d : D) :
    (μ.prod_fst ν).observe (f ∘ Prod.map j id) e d =
      ν.mass (fun z => f (j e,z)) d := by
  rw [Push.observe_apply]
  have h := shared_rule_joint μ.push_id ν (f ∘ Prod.map j id) e d
  exact (congrArg (· / μ.p e) h).trans (mul_div_cancel_left₀ _ (μ.pos _).ne')

theorem ExactCodeOn.row_counts {z : F → Fin (m + 1) → E}
    {h : ν.Push (μ.iid (m + 1)) z} (a : ExactCodeOn h y K 1 0)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (f : ∀ i, FactorsThrough (words (m + 1) x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid (m + 1)) (words (m + 1) x))
    (p : HasDenominator M σ.p) (e : E) :
    HasDenominator (M ^ m) (K e) := by
  have o := a.shared_zero le_rfl (Nat.succ_pos _) read common f same
  have l := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp o).2
  obtain ⟨U,_,τ,g,rfl⟩ := shared_rule μ j l
  have c := (labelMap_iff (μ.prod_fst τ) u l read common f same).mp a
  obtain ⟨q,b⟩ := c.sampler
  intro d
  have v : (σ.iid m).mass (fun z => q (j e,z)) d = τ.mass (fun z => g (j e,z)) d :=
    mul_left_cancel₀ (σ.pos (j e)).ne' (((shared_rule_joint σ.push_id _ q (j e) d).symm.trans
      (b (j e,d))).trans (shared_rule_joint u _ g _ _))
  rw [shared_rule_row,← v]
  exact p.map_word _ d

/-- One uniform draw from some fixed block suffices to make
all compatible channels free through a positive fraction. -/
theorem free_of_rows (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (a : σ.DrawsUniform M) (l : 0 < M)
    (v : directPrice μ x K = 0) (p : ∀ e, HasDenominator (M ^ m) (K e)) :
    FreeFraction (ExactCode μ x K) := by
  have e := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp v).2
  obtain ⟨U,_,τ,f,rfl⟩ := shared_rule μ j e
  let _ : NeZero (M^m) := ⟨by positivity⟩
  let η := uniformOn (Fin (M^m))
  have b : η.IsUniform := uniformOn_uniform
  have h : HasDenominator (M^m) η.p := by
    intro w
    exact ⟨1,by rw [b.value,Fintype.card_fin,mul_inv_cancel₀ (by positivity),Nat.cast_one]⟩
  obtain ⟨L,q,s⟩ := draw_supply_rate a l h
  have c (y) : HasDenominator (Fintype.card (Fin (M^m))) (τ.mass (fun z => f (y,z))) := by
    obtain ⟨w,rfl⟩ := u.surjective y
    intro v
    rw [Fintype.card_fin,← shared_rule_row μ τ j f]
    exact p w v
  choose g t using fun y => b.sample (τ.mass_sum _) (c y)
  refine ⟨L,q,fun n r d k => exact_on_id.mp ((labelMap_iff (μ.prod_fst τ) u e read common
    (fun _ _ _ e => e) le_rfl).mpr ?_)⟩
  apply (s d k).labels (f := fun z => g z.1 z.2)
  rintro ⟨i,y⟩
  refine (shared_rule_joint σ.push_id _ (fun z => g z.1 z.2) i y).trans
    (Eq.trans ?_ (shared_rule_joint u _ f i y).symm)
  exact congrArg (σ.p i * ·) (congrFun (t i) y)

end Rati.Condensation.TwoReader.Experiment
