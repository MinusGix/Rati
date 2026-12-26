/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMaskTable
import Rati.Condensation.TwoReaderRefinement

/-!
# The best common mask law

For each fixed finite alphabet the optimum over identically
distributed independent masks exists and varies continuously with
the noise. Splitting atoms allows the whole alphabet to be used.
-/

noncomputable section
namespace Rati.Condensation
open Set TwoReader

/-- Split each positive mass over its nonempty fiber in proportion
to an arbitrary positive reference law. -/
theorem Law.split_onto {E F : Type} [Fintype E] [Fintype F] (μ : Law E) (ν : Law F)
    {f : F → E} (onto : Function.Surjective f) : ∃ ρ : Law F, ρ.Push μ f := by
  classical
  have pos (i) := (ν.mass_pos_iff f i).mpr (onto i)
  let w := fun j => ν.p j * (μ.p (f j) / ν.mass f (f j))
  have hw (j) : 0 < w j := mul_pos (ν.pos _) (div_pos (μ.pos _) (pos _))
  have h (i) : (∑ j, if f j = i then w j else 0) = μ.p i := by
    calc
      _ = ν.mass f i * (μ.p i / ν.mass f i) := by
        rw [Law.mass,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : f j = i <;> simp [e,w,Law.mass]
      _ = _ := mul_div_cancel₀ _ (pos _).ne'
  have sum : ∑ j, w j = 1 := by
    rw [← μ.p.sum_eq_one]
    simp_rw [← h]
    rw [Finset.sum_comm]
    simp
  exact ⟨⟨⟨w,fun j => (hw j).le,sum⟩,hw⟩,h⟩

namespace NoisyParity.Masks
open Priority

variable {U V P Q : Type} [Fintype U] [Fintype V] [Fintype P] [Fintype Q]
  {μ : Law U} {ν : Law V} {α : Law P} {β : Law Q}

theorem fixed_refine (n : Noise) {f : U → P} {g : V → Q} (h : μ.Push α f) (k : ν.Push β g) :
    fixedValue n μ ν ≤ fixedValue n α β := by
  have push : (law n μ ν).Push (law n α β) (Table.rename f g) := by
    intro x
    rw [Table.rename_mass,show μ.mass f = α.p from funext h,show ν.mass g = β.p from funext k]
    rfl
  apply TwoReader.best_of_refinement push
  · intro i x y e
    cases i
    · exact congrArg Sum.inl (congrArg (Prod.map id f) (Sum.inl.inj e))
    exact congrArg Sum.inr (congrArg (Prod.map id g) (Sum.inr.inj e))
  rw [info_eq,info_eq]

/-- Best value for two independent copies of the same law, allowing
at most the indicated alphabet size. -/
def commonValue (U : Type) [Fintype U] (p : ℝ) :=
  sInf ((fun w => Table.value p w w) '' Seed.weights U)

private theorem continuous_diagonal {X : Type} [TopologicalSpace X] {f : ℝ → X → X → ℝ}
    {S : Set X} (hc : IsCompact S) (hf : Continuous fun z : ℝ × X × X => f z.1 z.2.1 z.2.2) :
    Continuous (fun p => sInf ((fun w => f p w w) '' S)) ∧
    ∀ p, Continuous (fun w => f p w w) := by
  have h := hf.comp (show Continuous fun z : ℝ × X => (z.1,z.2,z.2) by fun_prop)
  exact ⟨hc.continuous_sInf (f := fun p w => f p w w) h,
    fun p => h.comp (show Continuous fun w : X => (p,w) by fun_prop)⟩

theorem continuous_commonValue (U : Type) [Fintype U] :
    Continuous (commonValue U) :=
  (continuous_diagonal (f := Table.value) (Seed.weights_compact U)
    (Table.continuous_value (P := U) (Q := U))).1

theorem common_minimum (n : Noise) (U : Type) [Fintype U] [Nonempty U] :
    ∃ μ : Law U, fixedValue n μ μ = commonValue U n.p ∧
      ∀ (V : Type) [Fintype V] (ν : Law V), Fintype.card V ≤ Fintype.card U →
        commonValue U n.p ≤ fixedValue n ν ν := by
  have cont := (continuous_diagonal (f := Table.value) (Seed.weights_compact U)
    (Table.continuous_value (P := U) (Q := U))).2 n.p
  obtain ⟨w,hw,min⟩ := (Seed.weights_compact U).exists_isMinOn
    ⟨_,Seed.in_weights (uniform U) id⟩ cont.continuousOn
  have eq : commonValue U n.p = Table.value n.p w w :=
    (show IsLeast ((fun u => Table.value n.p u u) '' Seed.weights U) (Table.value n.p w w)
      from ⟨⟨_,hw,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact min hu⟩).csInf_eq
  have low (V : Type) [Fintype V] (ν : Law V) (card : Fintype.card V ≤ Fintype.card U) :
      commonValue U n.p ≤ fixedValue n ν ν := by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card
    rw [eq,← Table.value_eq n ν ν f f]
    exact min (Seed.in_weights ν f)
  obtain ⟨F,inst,ρ,e,he⟩ := Seed.support hw
  have := ρ.nonempty
  obtain ⟨μ,h⟩ := ρ.split_onto (uniform U) (Function.leftInverse_invFun e.injective).surjective
  refine ⟨μ,le_antisymm ((fixed_refine n h h).trans_eq ?_) (low U μ le_rfl),low⟩
  rw [eq,← he,Table.value_eq]

theorem common_bounds (n : Noise) (U : Type) [Fintype U] [Nonempty U] :
    optimum n ≤ commonValue U n.p ∧ commonValue U n.p ≤ n.target := by
  obtain ⟨μ,eq,_⟩ := common_minimum n U
  rw [← eq]
  exact fixed_bounds n μ μ

/-- The entire alphabet-size test, now including equality of infima
even if the two identical laws can vary with each approximation. -/
theorem common_eq_iff (n : Noise) (U : Type) [Fintype U] [Nonempty U] :
    commonValue U n.p = optimum n ↔ n.p ≤ star.p ∨ 3 ≤ Fintype.card U := by
  obtain ⟨μ,eq,low⟩ := common_minimum n U
  constructor
  · intro h
    by_cases lo : n.p ≤ star.p
    · exact Or.inl lo
    have fit := (fixed_eq_iff.mp (eq.trans h)).resolve_left lo
    exact Or.inr (fit.identical_lower (pinScore_pinned n (le_of_not_ge lo)))
  intro h
  by_cases lo : n.p ≤ star.p
  · exact eq.symm.trans (fixed_eq_iff.mpr (Or.inl lo))
  obtain ⟨ν,fit⟩ := Weak.fits_ternary (pinScore_pinned n (le_of_not_ge lo))
  exact le_antisymm ((low _ ν (by simpa using h.resolve_left lo)).trans_eq
    (fixed_eq_iff.mpr (Or.inr fit))) (common_bounds n U).1

theorem common_le {n : Noise} {E : Type} [Fintype E] {ρ : Law E} {proj : E → World V V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (U : Type) [Fintype U] [Nonempty U] (size : Fintype.card V ≤ Fintype.card U)
    (push : ρ.Push (law n ν ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a) :
    commonValue U n.p ≤ worst ρ (fun i => obs i ∘ proj) a := by
  obtain ⟨_,_,low⟩ := common_minimum n U
  exact (low _ ν size).trans (fixed_le push dec)

/-- One positive gap works for every common binary bias, every finite
hidden extension and all decodable systems of records. -/
theorem binary_gap {n : Noise} (high : star.p < n.p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (ν : Law V)
      (ρ : Law E) (proj : E → World V V) (Y : Finset Bool → Type) (a : (B : Finset Bool) → E → Y B),
      Fintype.card V ≤ 2 → ρ.Push (law n ν ν) proj → Decodes (fun i => obs i ∘ proj) a →
        optimum n + δ ≤ worst ρ (fun i => obs i ∘ proj) a := by
  have lt := (common_bounds n Bool).1.lt_of_ne fun h => by
    simpa [high.not_ge] using (common_eq_iff n Bool).mp h.symm
  refine ⟨_,sub_pos.mpr lt,?_⟩
  intro V E _ _ ν ρ proj Y a size push d
  rw [add_sub_cancel]
  exact common_le Bool (by simpa using size) push d

end NoisyParity.Masks

end Rati.Condensation
