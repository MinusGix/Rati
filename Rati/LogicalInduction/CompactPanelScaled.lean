/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelGrowth
import Rati.LogicalInduction.CompactPanelResponse

/-!
# Finite tests with amplified constant positions

For each constant-payoff portfolio demand unit accuracy after
multiplying its error by any prescribed finite product of quote
sizes. There is no lower limit on the accuracy since every multiple
of the portfolio is also a test.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

open Filter
open Universal

variable {u : Ultrafilter (Φ → ℚ)} {F : Finset Φ}
  {H : (Φ → ℚ) → Portfolio Φ ℚ} {y z : (Φ → ℚ) → ℚ}

namespace Scaled


abbrev Check (Φ : Type*) := Portfolio Φ ℚ × List Φ

def Pass (s : Set World) (eval : World → Φ → ℚ) (r p : Φ → ℚ) (x : Check Φ) :=
  Spread s eval x.1 0 → |factor p x.2 * edge r p x.1| ≤ 1

def restrict (s : Set World) (eval : World → Φ → ℚ)
    (r : Φ → ℚ) (A : Set (Φ → ℚ)) (E : Finset (Check Φ)) :=
  {p ∈ A | ∀ x ∈ E, Pass s eval r p x}

def Test (s : Set World) (eval : World → Φ → ℚ)
    (r : Φ → ℚ) (A : Set (Φ → ℚ)) (a : ℚ) :=
  ∀ E : Finset (Check Φ), Panel.Test s eval r (restrict s eval r A E) a

def Budget (W : WorldStream World) (eval : World → Φ → ℚ)
    (Q : Market Φ ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  (∀ n, (D n).Nonempty) ∧ ∃ m e, FiniteCost e ∧
    ∀ n ≥ m, Test (W.atDay n) eval (Q n) (D n) (e n)

theorem Test.plain (h : Test s eval r A a) : Panel.Test s eval r A a := by
  intro F
  obtain ⟨p, ok, pass⟩ := h ∅ F
  exact ⟨p, ok.1, pass⟩

theorem Budget.plain (h : Budget W eval Q D) : Panel.Budget W eval Q D := by
  obtain ⟨fit, m, g, cost, pass⟩ := h
  exact ⟨fit, m, g, cost, fun n late => (pass n late).plain⟩

def Exact (u : Ultrafilter (Φ → ℚ)) (s : Set World) (eval : World → Φ → ℚ) (r : Φ → ℚ) :=
  ∀ x : Check Φ, ∀ᶠ p in u, Pass s eval r p x

theorem Test.filter (ok : Test s eval r A a) :
    ∃ u : Ultrafilter (Φ → ℚ),
      (∀ᶠ p in u, p ∈ A) ∧ Trials u s eval r a ∧ Exact u s eval r := by
  classical
  let ι := Finset (Check Φ) × Finset (Portfolio Φ ℚ)
  choose p inside pass using fun t : ι => ok t.1 t.2
  let v := Ultrafilter.of (atTop : Filter ι)
  have late (E : Finset (Check Φ)) (F : Finset (Portfolio Φ ℚ)) :
      ∀ᶠ t in v, (E, F) ≤ t := (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  refine ⟨v.map p, Ultrafilter.mem_map.mpr (Eventually.of_forall fun i => (inside i).1),
    fun q wide => ?_, fun x => ?_⟩
  · exact Ultrafilter.mem_map.mpr ((late ∅ {q}).mono fun t ht =>
      pass t q (ht.2 (mem_singleton_self _)) wide)
  exact Ultrafilter.mem_map.mpr ((late {x} ∅).mono fun t ht =>
    (inside t).2 x (ht.1 (mem_singleton_self _)))

theorem flat_eq (flat : Spread s eval q 0) {w v} (hw : w ∈ s) (hv : v ∈ s) :
    value (eval w) q = value (eval v) q :=
  le_antisymm (sub_nonpos.mp (flat _ hw _ hv)) (sub_nonpos.mp (flat _ hv _ hw))

theorem flat_scale (flat : Spread s eval q 0) (c : ℚ) : Spread s eval (c • q) 0 := by
  intro w hw v hv
  rw [value_smul, value_smul, flat_eq flat hw hv, sub_self]

theorem Exact.scaled (ok : Exact u s eval r) (flat : Spread s eval q 0)
    (coeff : Moderate y) (pos : 0 < ε) :
    ∀ᶠ p in u, |y p * edge r p q| ≤ ε := by
  obtain ⟨b, bp, l, cap⟩ := coeff
  refine (ok ((b / ε) • q, l)).mono fun p pass => ?_
  have le := pass (flat_scale flat (b / ε))
  have eq : factor p l * edge r p ((b / ε) • q) = (b / ε) * (factor p l * edge r p q) := by
    simp only [edge, value_smul]
    ring
  change |factor p l * edge r p ((b / ε) • q)| ≤ 1 at le
  rw [eq, abs_mul, abs_of_pos (div_pos bp pos), abs_mul,
    abs_of_nonneg (zero_le_one.trans (one_le p l)), div_mul_eq_mul_div, div_le_iff₀ pos,
    one_mul, ← mul_assoc] at le
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (cap p) (abs_nonneg _)).trans le

end Scaled
end Panel

end Rati.LogicalInduction.Compact
