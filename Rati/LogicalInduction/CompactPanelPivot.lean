/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelFilter

/-!
# Controlling a finite book in units of spread

A finite set of claims supports no nonzero constant position exactly
when payoff differences detect every nonzero position on that set.
Then bounded spreads imply bounded coefficients, even if individual
claims are unbounded on the world set. The proof eliminates one
coordinate at a time.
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

variable {u : Ultrafilter (Φ → ℚ)} {F : Finset Φ}
  {H : (Φ → ℚ) → Portfolio Φ ℚ} {y z : (Φ → ℚ) → ℚ}

theorem LocalBound.add (left : LocalBound u y) (right : LocalBound u z) :
    LocalBound u (fun p => y p + z p) := by
  obtain ⟨b, bp, l⟩ := left
  obtain ⟨c, cp, r⟩ := right
  exact ⟨b+c, add_pos bp cp, (l.and r).mono fun _ h =>
    (abs_add_le ..).trans (add_le_add h.1 h.2)⟩

theorem LocalBound.mul (left : LocalBound u y) (right : LocalBound u z) :
    LocalBound u (fun p => y p * z p) := by
  obtain ⟨b, bp, l⟩ := left
  obtain ⟨c, cp, r⟩ := right
  exact ⟨b*c, mul_pos bp cp, (l.and r).mono fun _ h =>
    (abs_mul ..).trans_le (mul_le_mul h.1 h.2 (abs_nonneg _) bp.le)⟩

theorem LocalBound.sub (left : LocalBound u y) (right : LocalBound u z) :
    LocalBound u (fun p => y p - z p) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using left.add ((LocalBound.const (-1)).mul right)

theorem LocalBound.value (x : Φ → ℚ) (small : ∀ p, (H p).support ⊆ F)
    (fixed : ∀ j ∈ F, LocalBound u (fun p => H p j)) :
    LocalBound u (fun p => Universal.value x (H p)) := by
  classical
  have sum (S : Finset Φ) (sub : S ⊆ F) :
      LocalBound u (fun p => ∑ j ∈ S, H p j * x j) := by
    induction S using Finset.induction_on with
    | empty => simpa using (LocalBound.const (u := u) 0)
    | @insert j S miss ih =>
      simp only [sum_insert miss]
      exact ((fixed j (sub (mem_insert_self ..))).mul (.const _)).add
        (ih (fun _ hj => sub (mem_insert_of_mem hj)))
  have eq : (fun p => Universal.value x (H p)) =
      (fun p => ∑ j ∈ F, H p j * x j) := by
    funext p
    exact Finsupp.sum_of_support_subset _ (small p) _ (fun _ _ => zero_mul _)
  rw [eq]
  exact sum F (Subset.refl _)

/-- The rows need not span all functions on the language. It suffices
that they distinguish the positions in this finite book. -/
theorem detect (rows : Set (Φ → ℚ)) (small : ∀ p, (H p).support ⊆ F)
    (separate : ∀ q : Portfolio Φ ℚ, q.support ⊆ F →
      (∀ x ∈ rows, value x q = 0) → q = 0)
    (pay : ∀ x ∈ rows, LocalBound u (fun p => value x (H p))) :
    ∀ j, LocalBound u (fun p => H p j) := by
  classical
  induction F using Finset.induction_on generalizing rows H with
  | empty =>
    have eq (p) : H p = 0 := Finsupp.support_eq_empty.mp (subset_empty.mp (small p))
    intro j
    simp only [eq, Finsupp.coe_zero, Pi.zero_apply]
    exact .const _
  | @insert j F miss ih =>
    have witness : ∃ x ∈ rows, x j ≠ 0 := by
      by_contra! flat
      have eq := separate (Finsupp.single j 1)
        (by simp) (by intro x hx; simp [flat x hx])
      simp at eq
    obtain ⟨x, hx, pivot⟩ := witness
    let reduce (y : Φ → ℚ) := y - (y j / x j) • x
    have zero (y) : reduce y j = 0 := by
      simp [reduce, div_mul_cancel₀ _ pivot]
    let G (p) := (H p).erase j
    have sub (p) : (G p).support ⊆ F := by
      simp only [G, Finsupp.support_erase]
      intro k hk
      obtain ⟨ne, hit⟩ := mem_erase.mp hk
      exact (mem_insert.mp (small p hit)).resolve_left ne
    have sep (q : Portfolio Φ ℚ) (hq : q.support ⊆ F)
        (flat : ∀ y ∈ reduce '' rows, value y q = 0) : q = 0 := by
      let c := value x q / x j
      have fixed : q + Finsupp.single j (-c) = 0 := by
        refine separate _ (Finsupp.support_add.trans (union_subset
          (hq.trans (subset_insert ..)) (Finsupp.support_single_subset.trans ?_))) ?_
        · simp
        intro y hy
        have branch := flat (reduce y) ⟨y, hy, rfl⟩
        simp only [reduce, value_sub_left, value_smul_left] at branch
        rw [value_add, value_single]
        unfold c
        rw [sub_eq_zero.mp branch]
        ring
      have off : q j = 0 := Finsupp.notMem_support_iff.mp (fun hj => miss (hq hj))
      have c0 := DFunLike.congr_fun fixed j
      simp [off] at c0
      simpa [c0] using fixed
    have portion (y : Φ → ℚ) (p) : value y (G p) + H p j * y j = value y (H p) := by
      unfold G
      rw [← value_single, ← value_add, Finsupp.erase_add_single]
    have prices : ∀ y ∈ reduce '' rows, LocalBound u (fun p => value y (G p)) := by
      rintro _ ⟨y, hy, rfl⟩
      have eq (p) : value (reduce y) (G p) = value y (H p) - y j / x j * value x (H p) := by
        have eq := portion (reduce y) p
        rw [zero, mul_zero, add_zero] at eq
        rw [eq]
        simp only [reduce, value_sub_left, value_smul_left]
      simp only [eq]
      exact (pay y hy).sub ((LocalBound.const _).mul (pay x hx))
    have rest := ih _ sub sep prices
    have atJ : LocalBound u (fun p => H p j) := by
      have eq : (fun p => H p j) = fun p =>
          (value x (H p) - value x (G p)) * (x j)⁻¹ := by
        funext p
        rw [← portion, add_sub_cancel_left, mul_inv_cancel_right₀ pivot]
      rw [eq]
      exact ((pay x hx).sub (LocalBound.value x sub fun k _ => rest k)).mul (.const _)
    intro k
    by_cases same : k = j
    · exact same.symm ▸ atJ
    simpa [G, same] using rest k

theorem spread_controls (small : ∀ p, (H p).support ⊆ F)
    (free : ∀ q : Portfolio Φ ℚ, q.support ⊆ F → Spread s eval q 0 → q = 0)
    (unit : ∀ p, Spread s eval (H p) 1) :
    ∀ j, LocalBound u (fun p => H p j) := by
  refine detect (Set.image2 (fun w v => eval w - eval v) s s) small ?_ ?_
  · intro q hq flat
    refine free q hq fun w hw v hv => ?_
    rw [← value_sub_left, flat _ ⟨w, hw, v, hv, rfl⟩]
  rintro _ ⟨w, hw, v, hv, rfl⟩
  refine ⟨1, one_pos, Eventually.of_forall fun p => ?_⟩
  simp only [value_sub_left]
  exact abs_sub_le_iff.mpr ⟨unit p w hw v hv, unit p v hv w hw⟩
end Panel

end Rati.LogicalInduction.Compact
