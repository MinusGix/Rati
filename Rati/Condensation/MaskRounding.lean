/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskFrontier
import Rati.Condensation.RoundLaw

/-!
# Evaluating a finite plan on fine-grained private randomness
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E D X U V S J A : Type} [Fintype E] [Fintype D] [Fintype U] [Fintype V] [Fintype J]
  (μ : Law D) (p : D → E) (x : Bool → E → X) (loss : J → X × X → A → ℝ)

theorem sample {K : Type} [Fintype K] {w : K → ℝ} (h : w ∈ Seed.weights K)
    (α : Law U) {δ : ℝ} (small : ∀ u, α.p u < δ) :
    ∃ f : U → K, dist (α.mass f) w < δ := by
  obtain ⟨_,_,κ,e,rfl⟩ := Seed.support h
  exact α.approximate _ (κ.mass_nonneg _) (κ.mass_sum _) small

/-- Binning is done separately on each private input. The label only
needs to use the bin. The reader still receives the original input. -/
def bin (f : U → Key J) (g : V → Key J) : D × U × V → Grid E J :=
  Prod.map p (Prod.map f g)

variable (α : Law U) (β : Law V) (f : U → Key J) (g : V → Key J)

omit [Fintype E] in
theorem bin_prob (z : Grid E J) :
    (μ.prod (α.prod β)).mass (bin p f g) z = prob (μ.mass p) (α.mass f,β.mass g) z := by
  rw [bin,prod_mass,prod_mass]
  rfl

theorem bin_term (s : Grid E J → S) (i : Bool) :
    (μ.prod (α.prod β)).given (s ∘ bin p f g) (masked (fun j => x j ∘ p) i) ≤
      term (μ.mass p) x s i (α.mass f,β.mass g) := by
  unfold term H
  rw [Weighted.entropy_eq (bin_prob μ p α β f g),Weighted.entropy_eq (bin_prob μ p α β f g)]
  change _ ≤ (μ.prod (α.prod β)).given (s ∘ bin p f g) (masked x i ∘ bin p f g)
  apply Law.given_le
  intro w v eq
  cases i <;> simp only [masked,Bool.false_eq_true,ite_false,ite_true,
    Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,bin,Function.comp_apply] at eq ⊢
  · exact ⟨eq.1,congrArg f eq.2⟩
  exact ⟨eq.1,congrArg g eq.2⟩

theorem bin_profile (c : Plan E J A) :
    let t := c ∘ bin p f g
    let v := profile (μ.mass p) x loss c (α.mass f,β.mass g)
    objective (μ.prod (α.prod β)) (masked (fun j => x j ∘ p)) t ≤ v.1 ∧
    ∀ j, (μ.prod (α.prod β)).p.expect (fun w => loss j (reports x (p w.1)) (t w).1) = v.2 j := by
  constructor
  · have a := bin_term μ p x α β f g c
    simp only [profile,cost,H,Weighted.entropy_eq (bin_prob μ p α β f g) c,objective,
      info_masked,info_eq]
    exact max_le_max (max_le_max (a _) (a _))
      (sub_le_sub (add_le_add (add_le_add le_rfl (a _)) (a _)) le_rfl)
  intro j
  have k := (μ.prod (α.prod β)).group_on (bin p f g)
    Finset.univ (fun _ => Finset.mem_univ _)
    (fun z => loss j (reports x z.1) (c z).1)
  simp_rw [bin_prob] at k
  exact k.symm

end Rati.Condensation.TwoReader.Private
