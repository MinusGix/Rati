/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExperimentRefinement
import Rati.Condensation.TwoReaderRelabel

/-!
# Attainable experiments with arbitrary independent private masks
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter

variable {E X F Y D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {k : ℕ} [NeZero k] {p : F → Fin k → E}
    {x : Bool → E → X} {y : Bool → F → Y} {K : Channel E D ℝ} {v a b : ℝ}

/-- Code on a specified refinement, with targets about the
original state at the sampled position. -/
def CodeOn (h : ν.Push (μ.iid k) p) (y : Bool → F → Y) (K : Channel E D ℝ)
    (v a b : ℝ) : Prop :=
  ∃ (G S : Type) (_ : Fintype G) (_ : Fintype S) (ρ : Law G)
      (r : G → F) (s : G → S) (w : ρ.Push ν r),
    objective ρ (fun i => y i ∘ r) s ≤ k * v ∧
    ((w.comp h).withIndex s).Simulates K a ∧ K.Simulates ((w.comp h).withIndex s) b

theorem Code.refine (c : Code μ x K k v a b) (h : ν.Push (μ.iid k) p)
    (reads : ∀ i, Function.FactorsThrough (words k x i ∘ p) (y i))
    (same : info ν y ≤ info (μ.iid k) (words k x)) :
    CodeOn h y K v a b := by
  obtain ⟨G,S,i,j,ρ,r,s,w,f,out,back⟩ := c
  obtain ⟨T,t,ξ,u,z,g,l⟩ := lift_shared h reads same w s
  refine ⟨T,S,t,j,ξ,u,s ∘ z,g.fst,l.trans f,?_⟩
  have m : (g.fst.comp h).withIndex (s ∘ z) = w.withIndex s := by
    ext a b
    rw [Push.withIndex,Push.withIndex,Push.observe_apply,Push.observe_apply,
      ← (g.snd.prod_right (position k)).mass]
    simp only [Function.comp_apply,g.agree]
    rfl
  rw [m]
  exact ⟨out,back⟩

theorem CodeOn.region {h : ν.Push (μ.iid k) p} (c : CodeOn h y K v a b)
    (reads : ∀ i, Function.FactorsThrough (words k x i ∘ p) (y i))
    (same : info ν y ≤ info (μ.iid k) (words k x))
    (safe : stateGain (words k x) h y = 0) :
    Region μ x K v a := by
  obtain ⟨G,S,i,j,ρ,r,s,w,f,out,_⟩ := c
  have fine (i) : Function.FactorsThrough (words k x i ∘ (p ∘ r)) (y i ∘ r) :=
    fun _ _ e => reads i e
  have l := price_refinement (w.comp h) fine ((info_pull w _).trans_le same) s
  have e : stateGain (words k x) (w.comp h) (fun i => y i ∘ r) = 0 :=
    (congrArg (_ - ·) (w.given p (reports y))).trans safe
  rw [e,add_zero] at l
  exact of_price (w.comp h) s (l.trans f) out

open Classical in
/-- The converse applies directly to every decodable encoder,
with the actual range as its common alphabet. -/
theorem of_refined {C : Finset Bool → Type} {s : (I : Finset Bool) → F → C I}
    (h : ν.Push (μ.iid k) p) (reads : ∀ i, Function.FactorsThrough (words k x i ∘ p) (y i))
    (same : info ν y ≤ info (μ.iid k) (words k x))
    (dec : Decodes y s) (cost : worst ν y s + stateGain (words k x) h y ≤ k * v)
    (t : (h.withIndex (rangeFactorization (s Finset.univ))).Simulates K a) :
    Region μ x K v a := by
  refine of_price h _ ((price_refinement h reads same _).trans ?_) t
  rw [← objective_range]
  exact (add_le_add_left (lower ν dec) _).trans cost

variable [Nonempty D]

/-- Each refinement can be chosen separately at each length. -/
theorem refinement_iff {A B : ℕ → Type} [∀ k, Fintype (A k)] (ρ : ∀ k, Law (A k))
    (r : ∀ k, A k → Fin k → E) (u : ∀ k, Bool → A k → B k)
    (w : ∀ k, (ρ k).Push (μ.iid k) (r k))
    (reads : ∀ k i, Function.FactorsThrough (words k x i ∘ r k) (u k i))
    (same : ∀ k, info (ρ k) (u k) ≤ info (μ.iid k) (words k x))
    (safe : ∀ k, stateGain (words k x) (w k) (u k) = 0) :
    Region μ x K v a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      CodeOn (w k) (u k) K (v + ε) (a + ε) (a + ε) := by
  constructor
  · intro z ε e
    filter_upwards [region_iff.mp z ε e] with k c hk
    exact Code.refine c (w k) (reads k) (same k)
  intro z
  apply of_approx
  intro δ d
  obtain ⟨k,g,c⟩ := ((eventually_gt_atTop 0).and (z δ d)).exists
  have : NeZero k := ⟨g.ne'⟩
  exact CodeOn.region c (reads k) (same k) (safe k)

/-- All finite independent private masks, with alphabets and laws
allowed to grow arbitrarily with the block length, give exactly
the original cost and error region. -/
theorem masked_iff {U V : ℕ → Type} [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    (α : ∀ k, Law (U k)) (β : ∀ k, Law (V k)) :
    Region μ x K v a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      CodeOn ((μ.iid k).prod_fst ((α k).prod (β k))) (masked (words k x)) K
        (v + ε) (a + ε) (a + ε) :=
  refinement_iff (fun k => (μ.iid k).prod ((α k).prod (β k))) (fun _ => Prod.fst)
    (fun k => masked (words k x)) (fun _ => prod_fst _ _)
    (fun _ _ _ _ e => congrArg Prod.fst e) (fun _ => (info_masked _ _ _ _).le)
    (fun _ => masked_gain _ _ _ _)

end Rati.Condensation.TwoReader.Experiment
