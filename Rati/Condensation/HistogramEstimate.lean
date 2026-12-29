/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramCompetitor

/-!
# A uniform comparison with the optimum at the empirical law

Choose one deterministic table. Compare it with a code optimized
inside each histogram. The price of this comparison depends on
the design alphabet and the length alone.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Filter Topology

variable {E F X : Type} [Fintype E] [Fintype F] [Finite X] {n : ℕ}
    {x : Bool → E → X} {f : Sample E n → Fin n → Labels E}

/-- The cover, exceptional announcements and two copies of the
histogram entropy bound. -/
def fee (d n : ℕ) := coding d n + 2 * (d * log (n + 1 : ℝ))

def file (f : Sample E n → Fin n → Labels E) (w : Sample E n) : Label E n :=
  (f w,counts n w)

omit [Finite X] in
theorem Selects.keeps (b : Selects (counts n) (words n x) f) :
    Keeps x (file f) (allowance (Fintype.card E) n) := by
  refine ⟨fun _ => rfl,raw_decodes _ _,fun μ => ⟨?_,?_⟩⟩
  · exact (block_lower μ x n).trans (best_le (x := words n x) (μ.iid n).push_id
      (raw_decodes _ (file f)))
  rw [raw_worst]
  exact b.fit μ

variable [NeZero n]

/-- Evaluate the optimum on the empirical distribution, including
missing letters. The table used to store the sample stays fixed. -/
def benchmark (x : Bool → E → X) (w : Sample E n) := n * rate x (Law.empirical w)

theorem Selects.estimate (b : Selects (counts n) (words n x) f) (μ : Law E) :
    objective (μ.iid n) (words n x) (file f) ≤
      (μ.iid n).p.expect (benchmark x) + fee (Fintype.card E) n := by
  let d := Fintype.card E
  let r (w : Sample E n) := benchmark x w + coding d n
  refine (b _ (flat μ n) r ?_).trans ?_
  · intro D _ ρ z m v h j same
    obtain ⟨F,_,κ,p,u,a,e,l⟩ := fibre ρ z same
    have avg : ρ.p.expect (r ∘ z) = n * singleRate κ (fun i => x i ∘ p) + coding d n := by
      refine (ρ.p.expect_congr (fun w => ?_)).trans (ρ.p.expect_const _)
      exact congrArg (fun c => n * c + coding d n) (rate_mass x κ p (l w))
    rw [avg]
    exact type_cost x a e (Fintype.card_le_of_injective _ p.injective) h v j
  unfold r
  rw [expect_add,expect_const,fee,add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (μ.counts_entropy n) zero_le_two))

omit [Finite X] in
theorem benchmark_map (x : Bool → E → X) (p : F → E) (w : Sample F n) :
    benchmark x (word n p w) = benchmark (fun i => x i ∘ p) w := by
  rw [benchmark,benchmark,rate_empirical,rate_empirical]
  rfl

/-- The comparison holds on every smaller support and on hidden
refinements. Only the fixed-length objective and an expectation
of a fixed function of the sample have to pass to the limit. -/
theorem Selects.image (b : Selects (counts n) (words n x) f) (μ : Law F) (p : F → E) :
    objective (μ.iid n) (words n (fun i => x i ∘ p)) (file f ∘ word n p) ≤
      (μ.iid n).p.expect (benchmark (fun i => x i ∘ p)) + fee (Fintype.card E) n := by
    obtain ⟨ν,t⟩ := approximate μ p
    have lim : Tendsto (fun j => ((ν j).iid n).p.expect (benchmark x))
        atTop (𝓝 ((μ.iid n).p.expect (benchmark (fun i => x i ∘ p)))) := by
      have u := tendsto_finsetSum Finset.univ fun w _ =>
        (tendsto_pi_nhds.mp (mass_limit t n) w).mul_const (benchmark x w)
      rw [(μ.iid n).group_on (word n p) _ (fun _ => Finset.mem_univ _) (benchmark x)] at u
      simp_rw [benchmark_map] at u
      exact u
    exact le_of_tendsto_of_tendsto (objective_limit t n x (file f)) (lim.add_const _)
      (Eventually.of_forall (fun j => b.estimate (ν j)))

end Rati.Condensation.TwoReader.Histogram
