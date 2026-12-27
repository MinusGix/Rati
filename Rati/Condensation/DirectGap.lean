/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DirectPrice
import Rati.Condensation.FractionRefinement

/-!
# A finite price for using an inferior forecast

If the target itself is more expensive than the minimum, exact
inspection at all orders from two through n incurs at least a
constant times k log(en/k) in extra total price. This also holds
for arbitrary information-preserving refinements of both reports.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

/-- Discard a pair of refinements, preserving the whole public
observation with a controlled increase in excess over the limit. -/
theorem ExactCodeOn.forget {h : ν.Push (μ.iid n) z} (a : ExactCodeOn h y K r v)
    (no : ¬ HasPerfect x μ) (hn : 0 < n)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (g : info ν y ≤ info (μ.iid n) (words n x)) :
    ExactCode μ x K n r (singleRate μ x + (v - singleRate μ x) / retained μ x) := by
  obtain ⟨G,S,i,j,ρ,u,s,d,w,c,t⟩ := a
  refine ⟨G,S,i,j,ρ,z ∘ u,s,d,w.comp h,?_,t⟩
  have k := (word_message_gap no hn (w.comp h) (y := fun i => y i ∘ u)
    (fun i _ _ e => f i e) ((info_pull w _).trans_le g) s).trans c
  rw [mul_add,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (retained_pos μ x no)]
  linarith only [k]

theorem ExactCodeOn.transfer {h : ν.Push (μ.iid n) z} (a : ExactCodeOn h y K r v)
    (no : ¬ HasPerfect x μ) (hn : 0 < n)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (g : info ν y ≤ info (μ.iid n) (words n x)) {u : ℝ}
    (lower : ∀ {c : ℝ}, ExactCode μ x K n r c → singleRate μ x + u ≤ c) :
    singleRate μ x + retained μ x * u ≤ v := by
  have w := le_div_iff₀' (retained_pos μ x no) |>.mp
    (le_of_add_le_add_left (lower (a.forget no hn f g)))
  exact le_sub_iff_add_le'.mp w

theorem direct_gap (no : ¬ HasPerfect x μ) {ε : ℝ} (e : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {D : Type} [Fintype D] {K : Channel E D ℝ} {v : ℝ},
        singleRate μ x + ε ≤ directPrice μ x K → ExactCode μ x K n r v →
        singleRate μ x + c * modulus (r / (n : ℝ)) ≤ v := by
  obtain ⟨b,p,g⟩ := dependence_low μ x (singleRate_pos μ x no) (half_pos e)
  refine ⟨min (ε/2) b,lt_min (half_pos e) p,fun {n r} l k {D} _ {K v} w a => ?_⟩
  obtain ⟨F,S,i,j,ν,z,s,d,h,t,m⟩ := a
  let _ : NeZero n := ⟨by omega⟩
  have q : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have y := (price_le (words n x) h s).trans t
  have u : 1 ≤ r := by omega
  obtain ⟨r₁,r₂,r₃⟩ := fraction_scale u k
  have nn := (modulus_mem r₁).1.le
  by_contra! bad
  have low := g l k h s (m.independent u) y (bad.trans_le (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (min_le_right _ _) nn)))
  have b₁ := (mul_le_mul_of_nonneg_left w q.le).trans
    ((direct_dependence m u x).trans (add_le_add y low))
  rw [← mul_add] at b₁
  have b₂ := (mul_le_mul_of_nonneg_right (min_le_left (ε/2) b) nn).trans
    (mul_le_of_le_one_right (half_pos e).le r₃)
  linarith only [le_of_mul_le_mul_left b₁ q,bad,b₂]

theorem direct_gap_on (no : ¬ HasPerfect x μ) {ε : ℝ} (e : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {D F Y : Type} [Fintype D] [Fintype F] {K : Channel E D ℝ} {v : ℝ}
        {ν : Law F} {z : F → Fin n → E} {h : ν.Push (μ.iid n) z} {y : Bool → F → Y},
        (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
        info ν y ≤ info (μ.iid n) (words n x) →
        singleRate μ x + ε ≤ directPrice μ x K → ExactCodeOn h y K r v →
        singleRate μ x + c * modulus (r / (n : ℝ)) ≤ v := by
  obtain ⟨c,p,b⟩ := direct_gap no e
  refine ⟨retained μ x * c,mul_pos (retained_pos μ x no) p,
    fun {_ _} l k {_ _ _} _ _ {_ _ _ _ _ _} f g w a => ?_⟩
  rw [mul_assoc]
  exact a.transfer no (by omega) f g fun t => b l k w t

end Rati.Condensation.TwoReader.Experiment
