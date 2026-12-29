/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramMixture

/-!
# A law-independent choice against arbitrary competing tables

The table minimizes the actual two-reader objective under
the uniform distribution on each fibre. For each new source
law the competing table and its bounds can be chosen afresh.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E X I : Type} [Fintype E]

/-- The mixture contains this component with weight at least m. -/
def Part {D : Type} [Fintype D] (μ : Law E) (ρ : Law D) (z : D → E) (m : ℝ) : Prop :=
  ∀ {Y : Type} (f : E → Y) (y : Y), m * ρ.mass (f ∘ z) y ≤ μ.mass f y

/-- A single competing table with costs bounded on every component.
Recording the identity of a component may cost its surprise. -/
def Trial (μ : Law E) (x : Bool → E → X) (B : Type) (r : E → ℝ) : Prop :=
  ∃ s : E → B, ∀ {D : Type} [Fintype D] (ρ : Law D) (z : D → E) {m : ℝ},
    0 < m → Part μ ρ z m →
    objective ρ (fun i => x i ∘ z) (s ∘ z) ≤ ρ.p.expect (r ∘ z) - log m

theorem choose (B : Type) [Finite B] [Nonempty B] (q : E → I) (x : Bool → E → X) :
    ∃ f : E → B, ∀ μ : Law E, Function.FactorsThrough μ.p q →
      ∀ r, Trial μ x B r →
      objective μ x (fun a => (f a,q a)) ≤ μ.p.expect r + 2 * μ.H q := by
  classical
  let := Fintype.ofFinite B
  obtain ⟨K,_,A,_,ρ,e,same,mix⟩ := Cover.flat_fibres q
  let z (k : K) (a : A k) := e ⟨k,a⟩
  let score (k : K) (s : A k → B) := objective (ρ k) (fun i => x i ∘ z k) s
  have pick (k : K) : ∃ s, ∀ t, score k s ≤ score k t := by
    obtain ⟨s,_,h⟩ := Finset.exists_min_image Finset.univ (score k) Finset.univ_nonempty
    exact ⟨s,fun t => h t (Finset.mem_univ _)⟩
  choose s best using pick
  let f : E → B := (fun a : Σ k, A k => s a.1 a.2) ∘ e.symm
  refine ⟨f,fun μ flat r => ?_⟩
  rintro ⟨t,cost⟩
  obtain ⟨w,push⟩ := mix μ flat
  have part (k : K) : Part μ (ρ k) (z k) (w.p k) := by
    intro Y g y
    rw [← push.mass,compound_mass]
    exact Finset.single_le_sum (f:=fun j => w.p j * (ρ j).mass (g ∘ z j) y)
      (fun j _ => mul_nonneg (w.p.nonneg _) ((ρ j).mass_nonneg _ _)) (Finset.mem_univ k)
  let v k := (ρ k).p.expect (r ∘ z k) - log (w.p k)
  refine (mixture_bound push same x f v ?_).trans_eq ?_
  · intro k
    have eq (a : A k) : f (e ⟨k,a⟩) = s k a := by
      unfold f
      rw [Function.comp_apply,e.symm_apply_apply]
    simp_rw [eq]
    exact (best k (t ∘ z k)).trans (cost (ρ k) _ (w.pos k) (part k))
  have ent : μ.H q = w.p.expect (fun k => -log (w.p k)) := by
    rw [← push.H,(w.compound ρ).H_congr (g:=Sigma.fst) same,
      show (w.compound ρ).H Sigma.fst = w.H id from (w.compound_fst ρ).H id]
    simp [H,expect,w.push_id _]
  have avg : w.p.expect (fun k => (ρ k).p.expect (r ∘ z k)) = μ.p.expect r :=
    (w.compound_expect ρ (r ∘ e)).symm.trans (push.expect r)
  simp only [v,sub_eq_add_neg,expect_add,avg,← ent]
  ring

end Rati.Condensation.TwoReader.Histogram
