/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionWords
import Rati.Condensation.DecisionRefinement

/-!
# Transfer to refined words and equivalence with pooled entropy
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

open Filter
variable {t v : ℝ} {k : ℕ} {n : Noise}
    {D X : Type} [Fintype D] {ν : Law D} {p : D → Fin k → Bool × Bool} {x : Bool → D → X}

/-- Both enlarged observations are recovered exactly. Entropy and
prediction budgets still concern just the original bits. -/
def CodeOn (ν : Law D) (x : Bool → D → X) (p : D → Fin k → Bool × Bool) (t v : ℝ) : Prop :=
  ∃ (E B : Type) (_ : Fintype E) (μ : Law E) (r : E → D)
      (s : E → B) (d : B → Fin k → Bool × Bool),
    μ.Push ν r ∧ objective μ (fun i => x i ∘ r) s ≤ v ∧
    ∀ i, μ.mistakes (words k read i ∘ (p ∘ r)) s (fun b => read i ∘ d b) = k * t ∧
      μ.given (words k read i ∘ (p ∘ r)) s ≤ k * binEntropy t

theorem Code.refine (h : Code n k t v) (push : ν.Push ((square n).iid k) p)
    (finer : ∀ i, Function.FactorsThrough (words k read i ∘ p) (x i))
    (same : info ν x ≤ info ((square n).iid k) (words k read)) :
    CodeOn ν x p t v := by
  obtain ⟨E,B,_,μ,z,s,d,b,c,l⟩ := h
  obtain ⟨T,inst,ξ,u,w,a,r⟩ := lift_shared push finer same b s
  refine ⟨T,B,inst,ξ,u,_,d,a.fst,r.trans c,fun i => ?_⟩
  have eq : p ∘ u = z ∘ w := funext a.agree
  rw [eq]
  exact ⟨(a.snd.expect (fun e =>
    ∑ j, Law.miss ((words k read i ∘ z) e j) (read i (d (s e) j)))).trans (l i).1,
    (a.snd.given (words k read i ∘ z) s).trans_le (l i).2⟩

theorem Code.masked {U V : Type} [Fintype U] [Fintype V] (h : Code n k t v)
    (α : Law U) (β : Law V) :
    CodeOn (((square n).iid k).prod (α.prod β))
      (TwoReader.masked (words k read)) Prod.fst t v :=
  h.refine (Law.prod_fst _ _) (fun _ _ _ e => congrArg Prod.fst e) (info_masked _ _ _ _).le

/-- Feasibility with only a pooled entropy cap on the words. Both
cost and entropy can have arbitrarily small slack per source pair. -/
def Compressible (n : Noise) (v t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ (E B : Type) (_ : Fintype E) (μ : Law E) (z : E → Fin k → Bool × Bool) (s : E → B),
      μ.Push ((square n).iid k) z ∧
      objective μ (fun i => words k read i ∘ z) s ≤ k * (v+ε) ∧
      privateMean μ z s ≤ k * (binEntropy t + ε)

theorem compressible_lower (ht : t ∈ Icc 0 n.p) (ok : Compressible n v t) :
    cost n.p t ≤ v := by
  obtain ⟨a,ha,h⟩ := support_at n ht
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨k,hk,E,B,_,μ,z,s,push,c,priv⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (ok _ (half_pos pos))).exists
  have b := (h.word ha.1.le hk push s).trans
    ((meanHelp_le _ _ _).trans ((tension_le _ _ _).trans c))
  have l : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  apply le_of_mul_le_mul_left _ l
  linarith only [b,mul_le_mul_of_nonneg_left priv ha.1.le,
    mul_le_mul_of_nonneg_right ha.2 (mul_pos l pos).le]

theorem eventually_code (ht : t ∈ Icc 0 n.p) (h : cost n.p t ≤ v)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ k : ℕ in atTop, Code n k t (k * (v+ε)) := by
  filter_upwards [overhead_small 16 (k := 4) (by decide) he] with k b
  exact (finite_code n ht k).relax
    (by linarith only [b,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)])

/-- The same curve solves the entropy-only problem. The attaining
codes even meet separate entropy caps and both error targets. -/
theorem compressible_iff (ht : t ∈ Icc 0 n.p) :
    Compressible n v t ↔ cost n.p t ≤ v := by
  refine ⟨compressible_lower ht,fun h ε he => ?_⟩
  filter_upwards [eventually_code ht h he] with k ok
  obtain ⟨E,B,_,μ,z,s,d,push,c,l⟩ := ok
  refine ⟨E,B,inferInstance,μ,z,s,push,c,?_⟩
  unfold privateMean
  linarith only [(l false).2,(l true).2,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he.le]

theorem prediction_iff_entropy (ht : t ∈ Icc 0 n.p) :
    Predictable n v t ↔ Compressible n v t :=
  (cost_iff n ht.1).trans (compressible_iff ht).symm

end Rati.Condensation.NoisyParity.Words.Distortion
