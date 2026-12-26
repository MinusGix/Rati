/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockDecision
import Rati.Condensation.BlockRefinement

/-!
# Uniform decision bounds for all block codes
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E X F B Y A J : Type} [Fintype E] [Fintype F]
    {μ : Law E} {x : Bool → E → X} {loss : J → X × X → A → ℝ}
    {ν : Law F} {v : ℝ} {n : ℕ} {p : F → Fin n → E}

/-- A strict test valid at a given budget remains valid with some
positive slack, uniformly over all auxiliaries. -/
theorem feasible_open [Finite A] [Finite J] {U : Set (J → ℝ)} (op : IsOpen U)
    (h : ∀ y, Feasible μ x loss v y → y ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, Feasible μ x loss (v+δ) y → y ∈ U := by
  let := Fintype.ofFinite J
  let bad := experiments μ x loss ∩ Prod.snd ⁻¹' Uᶜ
  have compact : IsCompact bad :=
    (experiments_compact μ x loss).inter_right (op.isClosed_compl.preimage continuous_snd)
  by_cases ne : bad.Nonempty
  · obtain ⟨⟨c,y⟩,mem,min⟩ := compact.exists_isMinOn ne continuous_fst.continuousOn
    have high : v < c := by
      by_contra! low
      exact mem.2 (h y ((feasible_iff _ _ _).mpr ⟨_,low,mem.1⟩))
    refine ⟨(c-v)/2,half_pos (sub_pos.mpr high),fun z ok => ?_⟩
    by_contra no
    obtain ⟨a,b,k⟩ := (feasible_iff _ _ _).mp ok
    have le : c ≤ a := min (show (a,z) ∈ bad from ⟨k,no⟩)
    linarith only [high,b,le]
  refine ⟨1,one_pos,fun z ok => ?_⟩
  by_contra no
  obtain ⟨a,_,k⟩ := (feasible_iff _ _ _).mp ok
  exact ne ⟨(a,z),k,no⟩

/-- An exact finite test with the current code's per-letter losses.
The converse permits finer reports such as independent private masks. -/
theorem feasible_of_slots (hn : 0 < n) (push : ν.Push (μ.iid n) p)
    {y : Bool → F → Y} (refines : ∀ i, Function.FactorsThrough (words n x i ∘ p) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x))
    {C : Finset Bool → Type} {s : (I : Finset Bool) → F → C I} (dec : Decodes y s)
    (cost : worst ν y s ≤ n * v) (d : C Finset.univ → Fin n → A) :
    Feasible μ x loss v (fun j => testLoss x ν p (s Finset.univ) d (loss j) / n) := by
  have pos : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  exact feasible_of_word hn push d ((tension_refinement ν _ refines
    (same.trans_eq (info_pull push _).symm)).trans
      ((tension_le _ _ _).trans ((lower ν dec).trans cost))) (fun _ =>
        (mul_div_cancel₀ _ pos).symm)

/-- The same slack works at every positive block length even when
the decoder sees the entire common slot and extra private observations
preserve the mutual information of the two words. -/
theorem stable_tests [Finite A] [Finite J] {U : Set (J → ℝ)} (op : IsOpen U)
    (h : ∀ t, Feasible μ x loss v t → t ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {p : F → Fin n → E},
      ν.Push (μ.iid n) p →
      ∀ {y : Bool → F → Y}, (∀ i, Function.FactorsThrough (words n x i ∘ p) (y i)) →
      info ν y ≤ info (μ.iid n) (words n x) →
      ∀ {C : Finset Bool → Type} {s : (I : Finset Bool) → F → C I}, Decodes y s →
      worst ν y s ≤ n * (v+δ) → ∀ d : C Finset.univ → Fin n → A,
      (fun j => testLoss x ν p (s Finset.univ) d (loss j) / n) ∈ U := by
  obtain ⟨δ,pos,all⟩ := feasible_open op h
  refine ⟨δ,pos,?_⟩
  intro n hn F Y inst ν p push y finer same C s dec bound d
  exact all _ (feasible_of_slots hn push finer same dec bound d)

/-- There is a best single decision problem value at any feasible
budget, even when optimizing the encoder and decoder together. -/
theorem best_test [Finite A] {l : X × X → A → ℝ}
    (h : ∃ y, Feasible μ x (fun _ : Unit => l) v y) :
    ∃ b : ℝ, Feasible μ x (fun _ : Unit => l) v (fun _ => b) ∧
      ∀ y, Feasible μ x (fun _ : Unit => l) v y → b ≤ y () := by
  obtain ⟨y,w⟩ := h
  obtain ⟨c,b,k⟩ := (feasible_iff _ _ _).mp w
  let S := experiments μ x (fun _ : Unit => l) ∩ {z | z.1 ≤ v}
  have good : IsCompact S :=
    (experiments_compact _ _ _).inter_right (isClosed_le continuous_fst continuous_const)
  obtain ⟨⟨a,t⟩,mem,low⟩ := good.exists_isMinOn ⟨(c,y),k,b⟩
    (show Continuous (fun z : ℝ × (Unit → ℝ) => z.2 ()) by fun_prop).continuousOn
  refine ⟨t (), (feasible_iff _ _ _).mpr ⟨a,mem.2,mem.1⟩,fun u ok => ?_⟩
  obtain ⟨r,e,j⟩ := (feasible_iff _ _ _).mp ok
  exact low (show (r,u) ∈ S from ⟨j,e⟩)

end Rati.Condensation.TwoReader
