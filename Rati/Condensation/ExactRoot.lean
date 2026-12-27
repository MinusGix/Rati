/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeRootBudget
import Rati.Condensation.ExactFrontier
import Rati.Condensation.ExactFull

/-!
# A finite price bound for every attainable channel

No positive transition or equal divergence hypothesis is needed.
The same bound holds with any information-preserving refinements
of the reports, including independent private masks.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

open Marginal.Tape

theorem Dominated.root (a : Dominated μ x K v) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
      ExactCode μ x K n r (v + A * √((r:ℝ) / n)) := by
  obtain ⟨F,B,i',j',ν,p,q,t,h,b,d,rfl⟩ := a.with_label
  obtain ⟨J,A,U,i,k,j,σ,ξ,κ,z,w,f,y,g,s,l,o,m⟩ := presentation_of_read x h q d
  have u : Source ξ κ ξ y := fun j => (l.localLaw j).source
  obtain ⟨C,c,e⟩ := root_budget u (fun j => (l.localLaw j).connected) g
  obtain ⟨D,d',r⟩ := product_ceiling x μ (h.observe t) v
  refine ⟨max (3*C) (2*D),(by positivity : 0 < 3*C).trans_le (le_max_left _ _),?_⟩
  intro n k p' j'
  have a : 0 < (n:ℝ) := Nat.cast_pos.mpr (p'.trans j')
  have z' := sqrt_nonneg ((k:ℝ) / n)
  by_cases v' : (k:ℝ) / n ≤ 1/2
  · have j₀ : Scale n k ((k:ℝ) / n) :=
      ⟨p',⟨div_pos (Nat.cast_pos.mpr p') a,v'⟩,mul_div_cancel₀ _ a.ne'⟩
    choose b' r' using e j₀
    rw [← o]
    exact (code σ l r' s x (mul_nonneg c.le z')).mono (by
      rw [m]
      linarith only [b,mul_le_mul_of_nonneg_right (le_max_left (3*C) (2*D)) z']) le_rfl
  have y' : 1/2 ≤ √((k:ℝ) / n) := by
    rw [le_sqrt (by norm_num) (div_nonneg (Nat.cast_nonneg k) a.le)]
    linarith only [v']
  refine (r n k).mono (add_le_add le_rfl ?_) le_rfl
  linarith only [mul_le_mul_of_nonneg_right (le_max_right (3*C) (2*D)) z',
    mul_le_mul_of_nonneg_left y' d'.le]

theorem Dominated.root_on (a : Dominated μ x K v) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        (h : ν.Push (μ.iid n) z) {y : Bool → F → Y},
        (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
        info ν y ≤ info (μ.iid n) (words n x) →
        ExactCodeOn h y K r (v + A * √((r:ℝ) / n)) := by
  obtain ⟨A,b,c⟩ := a.root
  exact ⟨A,b,fun {_ _} l k {_ _} _ {_ _} h {_} f g => (c l k).refine h f g⟩

variable [Nonempty D]

theorem ExactAt.root (a : ExactAt μ x K v) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
      ExactCode μ x K n r (v + A * √((r:ℝ) / n)) :=
  (exact_iff_dominated.mp a).root

theorem price_root (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
      ExactCode μ x K n r (minimumPrice μ x K 0 + A * √((r:ℝ) / n)) :=
  (price_exact.mp le_rfl).root

theorem price_approx_root (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ)
    {a : ℝ} (b : 0 ≤ a) :
    ∃ (L : Channel E D ℝ) (A : ℝ), (∀ z, tvDist (K z) (L z) ≤ a) ∧ 0 < A ∧
      ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
        ExactCode μ x L n r (minimumPrice μ x K a + A * √((r:ℝ) / n)) := by
  obtain ⟨L,g,e⟩ := Region.realize (least_price μ x K b).1
  obtain ⟨A,p,c⟩ := g.root
  exact ⟨L,A,e,p,c⟩

end Rati.Condensation.TwoReader.Experiment
