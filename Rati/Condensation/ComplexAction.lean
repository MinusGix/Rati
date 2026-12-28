/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Field automorphisms as a test for rationality

The fixed field of all (possibly discontinuous) automorphisms of
the complex numbers is the rationals. We use this to test linear
relations among a finite number of word masses.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function

open Cardinal Polynomial

/-- Two embeddings of the same countable ring into uncountable
algebraically closed fields of the same size are conjugate. -/
private theorem extend {R K L : Type} [CommRing R] [Nontrivial R] [Countable R]
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (i : R →+* K) (j : R →+* L) (u : Injective i) (v : Injective j)
    (a : ℵ₀ < #K) (b : #K = #L) :
    ∃ e : K ≃+* L, ∀ x, e (i x) = j x := by
  let := i.toAlgebra
  let := j.toAlgebra
  let : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr u
  let : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr v
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t,g⟩ := exists_isTranscendenceBasis R L
  have r := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ h mk_le_aleph0 a
  have w := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ g mk_le_aleph0 (a.trans_eq b)
  obtain ⟨e⟩ := Cardinal.eq.mp (r.symm.trans (b.trans w))
  let l := h.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans g.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ h
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ g
  refine ⟨IsAlgClosure.equivOfEquiv K L l.toRingEquiv,fun x => ?_⟩
  have y := IsAlgClosure.equivOfEquiv_algebraMap K L l.toRingEquiv
    (algebraMap R (Algebra.adjoin R (Set.range (Subtype.val : s → K))) x)
  rw [AlgEquiv.coe_toRingEquiv,l.commutes] at y
  exact y

private theorem realization {f : ℚ[X]} {x : ℂ} (h : f = minpoly ℚ x) :
    ∃ i : AdjoinRoot f →+* ℂ, Injective i ∧ i (AdjoinRoot.root f) = x := by
  subst f
  have v : eval₂ (algebraMap ℚ ℂ) x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
  refine ⟨AdjoinRoot.lift _ _ v,?_,AdjoinRoot.lift_root v⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro z e
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [AdjoinRoot.lift_mk] at e
  exact AdjoinRoot.mk_eq_zero.mpr (minpoly.dvd _ _ e)

theorem conjugate_action {x y : ℂ} (h : minpoly ℚ x = minpoly ℚ y) :
    ∃ e : ℂ ≃+* ℂ, e x = y := by
  let R := AdjoinRoot (minpoly ℚ x)
  obtain ⟨i,u,p⟩ := realization (x := x) rfl
  obtain ⟨j,v,q⟩ := realization h
  let : Nontrivial R := RingHom.domain_nontrivial i
  let : Countable ℚ[X] := show Countable (AddMonoidAlgebra ℚ ℕ) from
    AddMonoidAlgebra.coeff_injective.countable
  let : Countable R := (AdjoinRoot.mk_surjective (g := minpoly ℚ x)).countable
  obtain ⟨e,t⟩ := extend i j u v (by rw [mk_complex]; exact aleph0_lt_continuum) rfl
  exact ⟨e,by rw [← p,t,q]⟩

theorem fixed_rational {x : ℂ} (h : ∀ e : ℂ ≃+* ℂ, e x = x) : ∃ q : ℚ, x = q := by
  have b (y : ℂ) (t : minpoly ℚ x = minpoly ℚ y) : x = y := by
    obtain ⟨e,u⟩ := conjugate_action t
    exact (h e).symm.trans u
  have v : IsIntegral ℚ x := by
    by_contra a
    have l : ¬IsIntegral ℚ (x+1) := fun t => a (by simpa using t.sub isIntegral_one)
    exact (by simp : x ≠ x+1) (b _ ((minpoly.eq_zero a).trans (minpoly.eq_zero l).symm))
  have s : IsSeparable ℚ x := (minpoly.irreducible v).separable
  have a : x ∈ (⊥ : Subalgebra ℚ ℂ) := by
    by_contra t
    obtain ⟨y,k,d⟩ := (notMem_iff_exists_ne_and_isConjRoot s (IsAlgClosed.splits _)).mp t
    exact k (b y d)
  obtain ⟨q,g⟩ := Algebra.mem_bot.mp a
  exact ⟨q,by simpa using g.symm⟩

end Rati.Condensation.Law.Marginal.Arithmetic
