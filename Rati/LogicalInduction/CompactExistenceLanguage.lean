/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniform
import Rati.LogicalInduction.CompactExistenceSolver
import Rati.LogicalInduction.CompactProfileCode

/-!
# The continuous trading language and the full rational menu

The parameter supplies a locally determined finite expression list
per trader per day. With every rational price in the unit interval
available, the entire market can be chosen by finite observations
of the parameter at each date.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

namespace Language

open Profile.Syntax (Code Feature)
open Adaptive (Policy)

abbrev Programs (I : Type*) := Bits → I → Code

variable {C : Programs I}

noncomputable def traders (C : Programs I) : Family I := fun u i => (C u i).toTrader

def Described (C : Programs I) := ∀ i n, Reads fun u => (C u i).day n

theorem timely (C : Programs I) : Timely (traders C) := fun u i => (C u i).isCausal

theorem read_day (d : DayStrategy ℕ ℚ) :
    Reads fun x : Input => d.toPortfolio (market x) := by
  have look (f : Feature) : Reads fun x : Input => f.eval (market x) :=
    (Profile.Syntax.feature_reads f).comp (u := fun x => Function.uncurry (market x))
      (fun z => price_reads z.1 z.2)
  obtain ⟨l⟩ := d
  induction l with
  | nil => exact Reads.const 0
  | cons x xs ih =>
    exact ((look x.2).pair ih).map fun z => Finsupp.single x.1 z.1 + z.2

theorem Described.locality (h : Described C) : Local (traders C) := by
  intro i n
  exact ((h i n).comp (u := parameter) param_reads).bind
    (u := fun d x => d.toPortfolio (market x)) read_day

theorem Described.rational_path [Countable I] (h : Described C) :
    ∃ P : Bits → Path, (∀ n, Reads fun u => P u n) ∧
      ∀ u, Admits rational (P u) ∧ Protects bits bitPayoff (traders C u) (P u) := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    exact ⟨fun _ _ _ => 0, fun _ => Reads.const _, fun _ =>
      ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, protects_iff.mpr fun i => isEmptyElim i⟩⟩
  | inr active =>
    obtain ⟨g, onto⟩ := exists_surjective_nat I
    let e (u) (k) := Policy.ofStrategy (C u (g k))
    have d : Uniform.Described e := fun k n _ => h (g k) n
    have boolean : ∀ w ∈ bits.atDay 0, ∀ j, bitPayoff w j = 0 ∨ bitPayoff w j = 1 := by
      intro w _ j
      simp only [bitPayoff]
      split <;> simp
    have unit : ∀ w ∈ bits.atDay 0, ∀ j, 0 ≤ bitPayoff w j ∧ bitPayoff w j ≤ 1 := by
      intro w hw j
      rcases boolean w hw j with eq | eq <;> simp [eq]
    obtain ⟨P, read, legal, safe⟩ := Uniform.market
      (Rati.LogicalInduction.Existence.FiniteProjectionStream.ofBoolean boolean) unit d
    refine ⟨P, read, fun u => ⟨legal u, protects_iff.mpr fun i => ?_⟩⟩
    obtain ⟨k, rfl⟩ := onto i
    exact safe u _ ⟨k, rfl⟩

theorem Described.rational [Countable I] (h : Described C) :
    region (traders C) rational = Set.univ ∧ Solver (traders C) rational := by
  obtain ⟨P, read, yes⟩ := h.rational_path
  exact ⟨Set.eq_univ_of_forall fun u => ⟨P u, yes u⟩,
    P, fun n j => observed ((read n).map fun v => v j), fun u _ => yes u⟩

end Language

end Existence

end Rati.LogicalInduction.Compact
