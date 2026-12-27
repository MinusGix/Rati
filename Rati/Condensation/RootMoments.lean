/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SmoothMoments
import Rati.Condensation.LocalLikelihood

/-!
# An entropy bound for arbitrary posteriors

Move a fixed amount of probability towards the most informative
letter. The amount is set by the smallest prior probability and
works for all messages, including posteriors with zeros.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Marginal Rati.Learning

variable {E F S : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {μ : Law E} {ν : Law F} {z : F → Fin n → E} {s : F → S} {v : F}
    {p : Fin n → Law E} {P : E → Law E}
open Rati.Math

variable [Nonempty E]

def leastMass (μ : Law E) := finMin μ.p.prob

theorem leastMass_pos (μ : Law E) : 0 < leastMass μ := by
  obtain ⟨u,b⟩ := finMin_exists μ.p.prob
  exact (μ.pos u).trans_eq b.symm

theorem direction (μ p : Law E) :
    ∃ g : E → ℝ, p.p.expect g = 0 ∧ (∀ x, |g x| ≤ 1) ∧
      p.p.expect (fun x => g x * log (p.p x / μ.p x)) =
        leastMass μ * (peak μ p.p.prob - mean μ p.p.prob) := by
  classical
  have e : p.p.prob ∈ Seed.weights E := by
    rw [← show p.mass id = p.p.prob from funext p.push_id]
    exact Seed.in_weights p id
  obtain ⟨y,b⟩ := finMax_exists fun x => p.p x / μ.p x
  have k : 1 ≤ p.p y / μ.p y := (ratio_one μ e).trans_eq b
  have t : leastMass μ ≤ p.p y :=
    (finMin_le μ.p.prob y).trans ((one_le_div (μ.pos y)).mp k)
  let g := fun x => (if x = y then leastMass μ / p.p y else 0) - leastMass μ
  have j (f : E → ℝ) : p.p.expect (fun x => g x * f x) =
      leastMass μ * (f y - p.p.expect f) := by
    simp only [g,sub_mul,ProbDist.expect_sub,ProbDist.expect_const_mul]
    rw [mul_sub]
    congr 1
    have cancel : p.p y * (leastMass μ / p.p y) = leastMass μ := by field_simp [(p.pos y).ne']
    simp [ProbDist.expect,ite_mul,mul_ite,← mul_assoc,cancel]
  refine ⟨g,by simpa using j (fun _ => 1),?_,?_⟩
  · have w := (leastMass_pos μ).le
    have u := t.trans (p.p.le_one _)
    have m := div_nonneg w (p.pos y).le
    have l := (div_le_one (p.pos y)).mpr t
    intro x
    unfold g
    split <;> rw [abs_le] <;> constructor <;> linarith only [l,m,u,w]
  rw [j,peak,max_eq_right (ratio_one μ e),ratio,b,mean_law]
  rfl

theorem Independent.root_spread (a : Independent ν z s r) (h : ν.Push (μ.iid n) z)
    (l : 3 ≤ r) (t : r ≤ n) (v : F) :
    (∑ i, (mean μ (post ν z s v i) +
      stepSize n r * (leastMass μ * (peak μ (post ν z s v i) - mean μ (post ν z s v i))))) ≤
        -log (ν.mass s (s v)) := by
  let f := fun (q : Fin n → E → ℝ) => ∑ i, (mean μ (q i) +
    stepSize n r * (leastMass μ * (peak μ (q i) - mean μ (q i))))
  have c : Continuous f := by
    apply continuous_finsetSum
    intro i _
    have m : Continuous (fun q : Fin n → E → ℝ => q i) := continuous_apply _
    have u := (mean_continuous μ).comp m
    have w := (peak_continuous μ).comp m
    exact u.add (continuous_const.mul (continuous_const.mul (w.sub u)))
  apply a.closed_moments h v c
  intro p q b y d
  choose g j u e using fun i => direction μ (p i)
  have m := b.root y (ν.mass_pos s v) d l t j u
  refine le_trans ?_ m
  apply le_of_eq
  exact Finset.sum_congr rfl fun i _ => by rw [← e,mean_law]; rfl

end Rati.Condensation.Law.Local
