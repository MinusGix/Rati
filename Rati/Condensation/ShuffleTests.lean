/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TypeInformation
import Rati.Condensation.MixtureSample

/-!
# Sampling permutations while protecting a family of local tests
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {A F E I X B J D : Type} [Fintype A] [Fintype F] [Fintype B] [Fintype J]
    [Fintype I] {n : ℕ}

theorem H_card (ν : Law A) (j : A → J) : ν.H j ≤ log (Fintype.card J) := by
  classical
  have : Nonempty J := ν.nonempty.map j
  rw [← entropy_map]
  exact entropy_le_log_card _

theorem given_via (ν : Law A) (s : A → D) (j : A → J) (q : A → X)
    (r : Function.FactorsThrough q (fun a => (j a, s a))) :
    ν.given q s ≤ log (Fintype.card J) := by
  have b : ν.H (fun a => (q a,s a)) ≤ ν.H (fun a => (j a, s a)) :=
    ν.H_mono (fun _ _ h => Prod.ext (r h) (Prod.mk.inj h).2)
  exact (sub_le_sub b le_rfl).trans ((ν.given_le_H j s).trans (ν.H_card j))

/-- A permutation of the positions just reindexes the family. -/
def SymmetricTests (x : I → (Fin n → E) → X) : Prop :=
  ∀ σ : Shuffle n, ∃ d : Equiv.Perm I, ∀ i v, x i (v ∘ σ) = x (d i) v

theorem SymmetricTests.average {x : I → (Fin n → E) → X} (h : SymmetricTests x)
    (ν : Law B) (z : B → Fin n → E) (w : Law A) (f : A → Shuffle n) :
    (∑ i, (ν.prod w).given (fun a => x i (z a.1 ∘ f a.2)) Prod.snd) =
      ∑ i, ν.H (x i ∘ z) := by
  simp_rw [prod_given_snd]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (w.p.expect_const _)
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  apply congrArg (w.p a * ·)
  obtain ⟨d,b⟩ := h (f a)
  exact Fintype.sum_equiv d _ _ fun i => congrArg ν.H (funext fun u => b i (z u))

namespace Slice

variable {μ : Law F} {ν : Law A} {e : A → Fin n → F} (p : (μ.iid n).Slice (counts n) ν e)
    (z : F → E) (τ : Law B) (l : B → A)

include p

theorem shuffled_mean (v : Fin n → E) :
    (shuffles n).p.expect (fun σ => τ.mass (fun b => word n z (e (l b)) ∘ σ) v) =
      ν.mass (word n z ∘ e) v := by
  classical
  have m (b) : (shuffles n).mass (fun σ => word n z (e (l b)) ∘ σ) v =
      ν.mass (word n z ∘ e) v := p.shuffle (word n z) (l b) v
  refine Eq.trans ?_ (τ.p.expect_const _)
  rw [ProbDist.expect,ProbDist.expect]
  conv_lhs => simp only [mass,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← m b,mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs
  · exact mul_comm _ _
  simp

theorem shuffled_cap {R : ℝ}
    (cap : ∀ u, τ.mass (word n z ∘ e ∘ l) u ≤ R * ν.mass (word n z ∘ e) u)
    (σ : Shuffle n) (v : Fin n → E) :
    τ.mass (fun b => word n z (e (l b)) ∘ σ) v ≤ R * ν.mass (word n z ∘ e) v := by
  have h := cap (v ∘ σ.symm)
  rw [p.word_mass] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro b _
  have r : word n z (e (l b)) ∘ σ = v ↔ (word n z ∘ e ∘ l) b = v ∘ σ.symm := by
    rw [funext_iff,funext_iff]
    exact ⟨fun h j => by simpa using h (σ.symm j),fun h j => by simpa using h (σ j)⟩
  split_ifs with u y y
  · rfl
  · exact False.elim (y (r.mp u))
  · exact False.elim (u (r.mpr y))
  rfl

end Slice

end Rati.Condensation.Law
