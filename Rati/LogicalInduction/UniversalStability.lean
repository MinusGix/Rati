/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRadius
import Rati.LogicalInduction.UniversalSums

/-!
# Stability of unrestricted safety under quote errors

Measure the difference in price of each portfolio in units of its range
on the day being priced. A perturbation with bounded total cost contributes
at most twice its budget to overnight variation. It also preserves every
eventual depth bound up to arbitrary slack. Nothing constrains the first
finitely many price differences.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

/-- An error schedule matches from a given date onward. -/
def NearOn (W : WorldStream World) (eval : World → Φ → R) (P Q : Market Φ R)
    (m : ℕ) (g : ℕ → R) : Prop :=
  ∀ i ≥ m, Within (W.atDay i) eval (P i) (Q i) (g i)

omit [IsStrictOrderedRing R] in
theorem NearOn.symm (near : NearOn W eval P Q m g) : NearOn W eval Q P m g :=
  fun i hi => (near i hi).symm

omit [IsStrictOrderedRing R] in
theorem NearOn.later (near : NearOn W eval P Q m g) (le : m ≤ n) :
    NearOn W eval P Q n g :=
  fun i hi => near i (le.trans hi)

theorem NearOn.tick (near : NearOn W eval P Q m g) (le : m ≤ i)
    (width : Spread (W.atDay i) eval q 1) :
    |Universal.tick Q i q| ≤ |Universal.tick P i q| + (g i + g (i+1)) := by
  have cur := near i le q 1 zero_le_one width
  have next := near (i+1) (le.trans (Nat.le_succ _)) q 1 zero_le_one
    (width.mono (W.anti (Nat.le_succ _)))
  simp only [mul_one, abs_le] at cur next
  unfold Universal.tick
  rw [abs_le]
  constructor <;> linarith [cur.1, cur.2, next.1, next.2,
    le_abs_self (value (P (i+1)) q - value (P i) q),
    neg_le_abs (value (P (i+1)) q - value (P i) q)]

theorem VariationAt.transfer (var : VariationAt W eval P m V)
    (near : NearOn W eval P Q m g) (nn : ∀ i, 0 ≤ g i)
    (cap : ∀ n, ∑ i ∈ Finset.range n, g i ≤ B) :
    VariationAt W eval Q m (V + (B+B)) := by
  intro n hn live H width
  refine le_trans (Finset.sum_le_sum fun i hi =>
    near.tick (Finset.mem_Ico.mp hi).1 (width i hi)) ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (var n hn live H width) (pair_bound nn cap _ _)

/-- Eventually arbitrarily close on all directions simultaneously. -/
def Approaches (W : WorldStream World) (eval : World → Φ → R) (P Q : Market Φ R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ m, NearOn W eval P Q m (fun _ => ε)

theorem NearOn.approaches [Archimedean R] (near : NearOn W eval P Q m g)
    (budget : FiniteCost g) : Approaches W eval P Q := by
  intro ε pos
  obtain ⟨n, hn, small⟩ := budget.small m pos
  exact ⟨n, fun i hi => (near i (hn.trans hi)).mono (small i hi)⟩

/-- Vanishing errors suffice for preserving a one-day bound to arbitrary slack. -/
theorem Approaches.depth [Archimedean R] (h : Approaches W eval P Q) (hk : 0 ≤ K)
    (deep : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K) (lt : K < L) :
    ∃ n ≥ m, ∀ i ≥ n, Centered (W.atDay i) eval (Q i) L := by
  obtain ⟨a, near⟩ := h _ (show 0 < 1 / (K+1) - 1 / (L+1) from
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith)))
  refine ⟨max m a, le_max_left .., fun i hi => ?_⟩
  exact (deep i ((le_max_left ..).trans hi)).transfer hk
    (near i ((le_max_right ..).trans hi)) (hk.trans lt.le) (sub_add_cancel ..).le

theorem NearOn.depth [Archimedean R] (near : NearOn W eval P Q m g)
    (budget : FiniteCost g) (hk : 0 ≤ K)
    (deep : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K) (lt : K < L) :
    ∃ n ≥ m, ∀ i ≥ n, Centered (W.atDay i) eval (Q i) L :=
  (near.approaches budget).depth hk deep lt

/-- Safety survives summably small relative quote errors, even if
some claims are unbounded and there is no world common to all dates. -/
theorem NearOn.safe [Archimedean R] (near : NearOn W eval P Q m g)
    (budget : FiniteCost g) (safe : IsLogicalInductorStream W eval Set.univ P) :
    IsLogicalInductorStream W eval Set.univ Q := by
  obtain ⟨localCap, ⟨i, K, hk, deep⟩, j, V, var⟩ := unrestricted_iff.mp safe
  obtain ⟨n, _, depth⟩ := (near.later (le_max_left m i)).depth budget (zero_le_one.trans hk)
    (fun k h => deep k ((le_max_right ..).trans h)) (show K < K+1 by linarith)
  obtain ⟨B, cap⟩ := budget.2
  exact unrestricted_iff.mpr ⟨localCap, ⟨n, K+1, by linarith, depth⟩,
    max m j, V + (B+B), (var.later (le_max_right ..)).transfer
      (near.later (le_max_left ..)) budget.1 cap⟩

theorem NearOn.safe_iff [Archimedean R] (near : NearOn W eval P Q m g)
    (budget : FiniteCost g) :
    IsLogicalInductorStream W eval Set.univ P ↔ IsLogicalInductorStream W eval Set.univ Q :=
  ⟨near.safe budget, near.symm.safe budget⟩

end Rati.LogicalInduction.Universal
