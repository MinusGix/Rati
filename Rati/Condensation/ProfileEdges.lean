/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SlotProducts
import Rati.Condensation.SourceInterpolation
import Rati.Condensation.ComparisonPatterns

/-!
# Integral comparisons on any finite list of embeddings

Each edge consumes one source factor at each endpoint. Only
a finite alphabet of such factors is needed.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
variable {E D I K : Type} [Fintype E] [Fintype D] {σ : Law E} {κ : Law D}
    {A : Set ℝ} {i : I → Aut} {π : I → K} {W : I → I → ℂ} {t : ℕ}

structure Gate (A : Set ℝ) (i : I → Aut) (π : I → K) (W : I → I → ℂ) : Prop where
  diag : ∀ z, W z z = 1
  agree : ∀ z y, W z y ≠ 0 → π z = π y
  edgeForm : ∀ {t : ℕ} (u : Slot t × Slot t), edge W u ∈ forms A i (fee u)

theorem Compares.gate (h : Compares σ κ.p.prob) (P : Spectrum κ K) :
    ∃ S : Set ℝ, S.Finite ∧ S ⊆ sourceRing σ ∧ ∀ {A : Set ℝ}, S ⊆ A →
      ∀ {I : Type} (i : I → Aut), ∃ W, Gate A i (P.node ∘ i) W := by
  obtain ⟨w,v,r⟩ := h
  obtain ⟨J,_,a,b,d⟩ := expand_joint w
  let S := Set.range (fun j => (a j).val) ∪ Set.range (fun j => (b j).val)
  refine ⟨S,(Set.finite_range _).union (Set.finite_range _),?_,
    fun {A} u {I} i => ⟨fun z y => w.val (i z,i y),fun z => v _,fun z y f => ?_,
      fun {t} x => ?_⟩⟩
  · rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact (a j).property
    exact (b j).property
  · apply P.inj
    exact funext fun k => by simp only [comp_apply,P.value,r _ _ f]
  simp only [d]
  exact forms.sum (F := fun j y => act (i (y x.1)) (a j).val * act (i (y x.2)) (b j).val)
    fun j _ => forms.mul (forms.slot _ (u (Or.inl (Set.mem_range_self j))))
      (forms.slot _ (u (Or.inr (Set.mem_range_self j))))

theorem Gate.pattern_form (a : Gate A i π W) {e s : Edges t} (h : s ∈ e.powerset) :
    pattern W e s ∈ forms A i (degree e) := by
  have c := forms.prod (B := fee) (F := edge W) (s := s) fun j _ => a.edgeForm j
  have f := forms.prod (A := A) (i := i) (B := fee) (F := fun j x => 1 - edge W j x)
    (s := e \ s) fun j _ => (forms A i (fee j)).sub_mem forms.one (a.edgeForm j)
  have l (v : Slot t) :
      ∑ j ∈ s, fee j v + ∑ j ∈ e \ s, fee j v ≤ degree e v := by
    rw [add_comm,sum_sdiff (mem_powerset.mp h)]
    exact le_rfl
  exact forms.mono l (forms.mul c f)

theorem word_form {m : ℕ} (j : Fin m ↪ Slot t) {q : Fin m → ℝ} (a : ∀ k, q k ∈ A) :
    (fun x => ∏ k, act (i (x (j k))) (q k)) ∈ forms A i (fun _ => 1) := by
  refine forms.mono ?_ (forms.prod (B := fun k v => if j k = v then 1 else 0)
    (F := fun k x => act (i (x (j k))) (q k)) (s := univ)
    fun k _ => forms.slot _ (a k))
  intro v
  change ∑ k, (if j k = v then 1 else 0 : ℕ) ≤ 1
  by_cases h : ∃ k, j k = v
  · obtain ⟨k,rfl⟩ := h
    simp [j.injective.eq_iff]
  simp [not_exists.mp h]

end Rati.Condensation.Law.Marginal.Arithmetic
