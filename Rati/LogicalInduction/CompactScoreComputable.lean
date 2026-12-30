/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreCertificate
import Rati.LogicalInduction.CompactScoreCompression

/-!
# Which positive mixtures can be computed?

A computable schedule of positive coefficients is possible precisely
when some finite pool has a computable schedule of comparison bounds.
The same equivalence holds at the primitive recursive level. Evaluation
of the combined rational price response is uniform in the score table.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open scoped Groups.Program

variable {a x : ℕ → ℚ} {w : ℕ → ℕ → ℚ} {k m n : ℕ} {M : ℕ → ℕ}

open Groups.Program (mkRat_prim mul_prim add_prim den_prim sub_prim)

def piece (i m : ℕ) := (price ℚ i / 2) / ((m : ℚ) + 1)

open Primrec in
theorem piece_prim : Primrec₂ piece := by
  have fraction : Primrec fun n : ℕ => 1 / (n : ℚ) := by
    refine (mkRat_prim.comp (const 1) Primrec.id).of_eq ?_
    intro n
    simp [Rat.mkRat_eq_divInt, Rat.divInt_eq_div]
  have power : Primrec (price ℚ) := by
    refine (Primrec.nat_rec₁ (1 : ℚ)
      (mul_prim.comp₂ Primrec₂.right (Primrec₂.const (1 / 2)))).of_eq ?_
    intro n
    unfold price
    induction n with
    | zero => exact (pow_zero _).symm
    | succ n ih => rw [pow_succ, ← ih]
  refine (mul_prim.comp (power.comp (succ.comp fst))
    (fraction.comp (succ.comp snd))).to₂.of_eq fun i j => ?_
  simp only [piece, price, Nat.cast_succ, pow_succ]
  ring

theorem computable_iff (h : Weights w) :
    (∃ a, Computable a ∧ Positive a ∧ Exact w a) ↔
      ∃ k M, Computable M ∧ Certificate w k M := by
  constructor
  · rintro ⟨a, alg, p, law⟩
    obtain ⟨k, K, ok⟩ := law.certificate h p
    have c : Computable (sizes a K) := Primrec.nat_add.to_comp.comp .id
      (Primrec.nat_mul.to_comp.comp (den_prim.to_comp.comp alg) (.const K))
    exact ⟨_, _, c, ok⟩
  rintro ⟨k, M, alg, ok⟩
  exact ⟨shares M, piece_prim.to_comp.comp .id alg, ok.mixture h⟩

theorem primitive_iff (h : Weights w) :
    (∃ a, Primrec a ∧ Positive a ∧ Exact w a) ↔
      ∃ k M, Primrec M ∧ Certificate w k M := by
  constructor
  · rintro ⟨a, alg, p, law⟩
    obtain ⟨k, K, ok⟩ := law.certificate h p
    have c : Primrec (sizes a K) := Primrec.nat_add.comp .id
      (Primrec.nat_mul.comp (den_prim.comp alg) (.const K))
    exact ⟨_, _, c, ok⟩
  rintro ⟨k, M, alg, ok⟩
  exact ⟨shares M, piece_prim.comp .id alg, ok.mixture h⟩

open Computable in
theorem blend_comp (coeff : Computable a) (table : Computable₂ w) :
    Computable (blend a w) :=
  Effective.sum_computable (f := fun t i => a i * w i t)
    (mul_prim.to_comp.comp (coeff.comp snd) (table.comp snd fst)) Computable.succ

open Primrec in
theorem blend_prim (coeff : Primrec a) (table : Primrec₂ w) : Primrec (blend a w) := by
  let step (t : ℕ) (s : ℕ × ℚ) := s.2 + a s.1 * w s.1 t
  have hs : Primrec₂ step := add_prim.comp (snd.comp snd)
    (mul_prim.comp (coeff.comp (fst.comp snd)) (table.comp (fst.comp snd) fst))
  have sum : Primrec₂ fun t m => ∑ i ∈ range m, a i * w i t := by
    refine (nat_rec (const (0 : ℚ)) hs).of_eq ?_
    intro t m
    induction m with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ← ih]
  exact sum.comp .id .succ

/-- Read the date and a single price to return the position on
the only claim traded. -/
theorem response_comp (coeff : Computable a) (table : Computable₂ w) :
    Computable₂ (fun (n : ℕ) (p : ℚ) => position (blend a w) (fun _ _ => p) n) :=
  mul_prim.to_comp.comp ((blend_comp coeff table).comp .fst)
    (sub_prim.to_comp.comp (.const 1) .snd)

theorem response_prim (coeff : Primrec a) (table : Primrec₂ w) :
    Primrec₂ (fun (n : ℕ) (p : ℚ) => position (blend a w) (fun _ _ => p) n) :=
  mul_prim.comp ((blend_prim coeff table).comp .fst) (sub_prim.comp (.const 1) .snd)

open OpenFrontier in
/-- A market test already enforces exactness on all unit loss
streams. It is enough to take losses from binary prices. -/
theorem market_exact_iff (h : Weights w) (p : Positive a) :
    (∀ P, Effective.Reader.UnitPrices P → (Protects bits bitPayoff
      (tests w) P ↔ ¬ ExploitsStream bits bitPayoff P
        (trader (blend a w) P))) ↔ Exact w a := by
  constructor
  · intro law
    obtain ⟨k, control⟩ := (consequence h (p.valid h)).mp fun P ok => (law P ok).mp
    exact fun x unit => ⟨p.covers h unit, fun all =>
      control.transfer (p.valid h) unit ((pool_iff h unit).mpr fun i _ => all i)⟩
  intro ok P valid
  exact (family h P).trans ((ok _ (error_unit valid)).symm.trans (safe (p.valid h) P).symm)

end Score

end Rati.LogicalInduction.Compact
