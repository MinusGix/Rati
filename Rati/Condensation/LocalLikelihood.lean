/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorSimplex
import Rati.Math.FinExtrema

/-!
# Average and largest information density of a posterior

The functions are continuous on the closed simplex, including at
posteriors with zero entries.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

open Rati.Math

variable {E F S : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {μ : Law E} {ν : Law F} {z : F → Fin n → E} {s : F → S}
    {A : Finset (Fin n)} {i : Fin n}

/-- Relative entropy, with the sum expressed using the continuous entropy. -/
def mean (μ : Law E) (q : E → ℝ) :=
  (∑ x, q x * (-log (μ.p x))) - Weighted.entropy q id

theorem mean_continuous (μ : Law E) : Continuous (mean μ) := by
  unfold mean
  refine Continuous.sub ?_ (Weighted.continuous_entropy id)
  apply continuous_finsetSum
  intro x _
  exact (continuous_apply x).mul continuous_const

theorem mean_mass {x : F → E} : mean μ (ν.mass x) =
    ν.p.expect (fun a => -log (μ.p (x a))) - ν.H x := by
  rw [mean,Weighted.entropy_eq (ρ := ν) (e := x) (fun _ => rfl),
    ν.group_on x Finset.univ (fun _ => Finset.mem_univ _) (fun i => -log (μ.p i))]
  rfl

theorem mean_law (q μ : Law E) : mean μ q.p.prob = klDiv q.p μ.p := by
  rw [← show q.mass id = q.p.prob from funext q.push_id,mean_mass,ProbDist.expect,H,klDiv,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [id_eq,q.push_id,log_div (q.pos _).ne' (μ.pos _).ne']
  ring

theorem mean_known {x : F → E} (a : FactorsThrough x s) (u : F) :
    mean μ (ν.posterior x s (s u)) = -log (μ.p (x u)) := by
  obtain ⟨T,j,σ,f,e,g⟩ := ν.slice_at s u
  have y : x ∘ f = fun _ => x u := funext fun i => a (e i)
  rw [g,y,mean_mass,H_const,ProbDist.expect_const,sub_zero]

variable [Nonempty E]

def ratio (μ : Law E) (q : E → ℝ) := finMax (fun x => q x / μ.p x)

/-- Logarithm of the maximum density ratio. The lower cutoff
only affects arguments outside the probability simplex. -/
def peak (μ : Law E) (q : E → ℝ) := log (max 1 (ratio μ q))

theorem peak_continuous (μ : Law E) : Continuous (peak μ) := by
  have h : Continuous (ratio μ) :=
    Continuous.finset_sup'_apply (f := fun x (w : E → ℝ) => w x / μ.p x)
      Finset.univ_nonempty (fun _ _ => by fun_prop)
  exact (continuous_const.max h).log (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')

theorem ratio_one (μ : Law E) {q : E → ℝ} (a : q ∈ Seed.weights E) : 1 ≤ ratio μ q := by
  obtain ⟨F,j,σ,f,e⟩ := Seed.support a
  have d : ∑ x, q x = 1 := by
    rw [← e]
    simpa [σ.p.sum_eq_one] using σ.group_on f Finset.univ (fun _ => Finset.mem_univ _)
      (fun _ => 1)
  rw [← d]
  refine le_trans (Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) =>
    (div_le_iff₀ (μ.pos x)).mp (le_finMax (fun y => q y / μ.p y) x))) ?_
  rw [← Finset.mul_sum,μ.p.sum_eq_one,mul_one]
  exact le_rfl

theorem peak_point (μ : Law E) {x : F → E} (u : F) :
    ∃ v, s v = s u ∧ peak μ (ν.posterior x s (s u)) =
      log (ν.posterior x s (s u) (x v)) - log (μ.p (x v)) := by
  have p := ratio_one μ (ν.posterior_simplex x s u)
  obtain ⟨a,k⟩ := finMax_exists (fun y => ν.posterior x s (s u) y / μ.p y)
  have l : 0 < ν.posterior x s (s u) a :=
    (μ.pos a).trans_le ((one_le_div (μ.pos a)).mp (p.trans_eq k))
  obtain ⟨v,e,rfl⟩ := ν.posterior_hit x s u a l
  exact ⟨v,e,by rw [peak,max_eq_right p,ratio,k,log_div l.ne' (μ.pos _).ne']⟩

end Rati.Condensation.Law.Local
