/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MixtureEntropy

/-!
# Individual laws in a conditioning decomposition

The probability formula holds for every test. A cap on the
likelihood ratio at a fine signal holds inside each coarser slice.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F S A Q U K : Type} [Fintype F] [Fintype A] [Fintype K]
    {μ : Law F} {s : F → S} {ν : Law A} {e : A → F}

structure Slice (μ : Law F) (s : F → S) (ν : Law A) (e : A → F) : Prop where
  same : ∀ a b, s (e a) = s (e b)
  pair : ∀ {T : Type} (x : F → T) (a : A) (t : T),
    μ.mass (fun i => (x i,s i)) (t,s (e a)) = μ.mass s (s (e a)) * ν.mass (x ∘ e) t

theorem compound_slice {B : K → Type} [∀ k, Fintype (B k)] {w : Law K} {ρ : ∀ k, Law (B k)}
    {f : (Σ k, B k) → F} (h : (w.compound ρ).Push μ f)
    (l : ∀ a b, s (f a) = s (f b) ↔ a.1 = b.1) (k : K) :
    μ.Slice s (ρ k) (fun a => f ⟨k,a⟩) := by
  refine ⟨fun a b => (l _ _).mpr rfl,?_⟩
  intro T x a t
  have p : μ.mass s (s (f ⟨k,a⟩)) = w.p k := by
    rw [← h.mass,← w.compound_fst ρ k]
    apply Finset.sum_congr rfl
    intro i _
    by_cases d : i.1 = k
    · exact (ite_eq_left ((l i ⟨k,a⟩).mpr d)).trans (ite_eq_left d).symm
    exact (ite_eq_right (mt (l i ⟨k,a⟩).mp d)).trans (ite_eq_right d).symm
  rw [p,← h.mass]
  refine Eq.trans ?_ (w.compound_pair ρ (x ∘ f) t k)
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with j r r
  · rfl
  · exact False.elim (r (Prod.ext (Prod.mk.inj j).1 ((l i ⟨k,a⟩).mp (Prod.mk.inj j).2)))
  · exact False.elim (j (Prod.ext (Prod.mk.inj r).1 ((l i ⟨k,a⟩).mpr (Prod.mk.inj r).2)))
  rfl

theorem pair_mass_of_factors {q : F → Q} (g : Function.FactorsThrough s q)
    (u : F) (μ : Law F) :
    μ.mass (fun w => (q w,s w)) (q u,s u) = μ.mass q (q u) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases l : q i = q u
  · simp [l,g l]
  simp [l]

theorem Slice.cap (a : μ.Slice s ν e) (z : F → U) {q : F → Q} (g : Function.FactorsThrough s q)
    {R : U → ℝ} (b : ∀ u i, μ.mass (fun w => (z w, q w)) (u, q i) ≤ R u * μ.mass q (q i))
    (u : U) (i : A) :
    ν.mass (fun w => (z (e w), q (e w))) (u, q (e i)) ≤ R u * ν.mass (q ∘ e) (q (e i)) := by
  have x := a.pair q i (q (e i))
  rw [pair_mass_of_factors g] at x
  have y := a.pair (fun w => (z w, q w)) i (u, q (e i))
  have r : μ.mass (fun w => ((z w, q w),s w)) ((u, q (e i)),s (e i)) =
      μ.mass (fun w => (z w, q w)) (u, q (e i)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (z j, q j) = (u, q (e i))
    · exact (ite_eq_left (Prod.ext h (g (congrArg Prod.snd h)))).trans (ite_eq_left h).symm
    exact (ite_eq_right (mt (congrArg Prod.fst) h)).trans (ite_eq_right h).symm
  rw [r] at y
  apply le_of_mul_le_mul_left _ (μ.mass_pos s (e i))
  rw [mul_left_comm,← x]
  exact y.symm.trans_le (b _ _)

end Rati.Condensation.Law
