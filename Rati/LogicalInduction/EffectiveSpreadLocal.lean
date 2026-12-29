/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadCriterion

/-!
# Two signals on separate prices

Suppose a single answer of one signal is dense on an open interval.
Fix the opposite price, then blend the whole market toward the midpoint
of the interval. This is feasible because the added failure world and
the surviving all-one world allow every constant reference price in
the unit interval. The moving price now reads the spread through an
affine change of variable. The other signal sees a constant price.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive Reader

variable {σ τ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {f : ℚ → σ} {g : ℚ → τ} {claim : ℕ → Φ} {v : World} {l u : ℚ}

/-- Observe the reference price and the current claim through separate signals. -/
noncomputable def joint (f : ℚ → σ) (g : ℚ → τ) (claim : ℕ → Φ)
    (r : σ × τ → Policy (Option Φ)) (P : Market (Option Φ) ℚ) : Trader (Option Φ) ℚ :=
  fun n => (r (f (P n none), g (P n (some (claim n))))).toTrader P n

def Joint (W : WorldStream World) (eval : World → Φ → ℚ) (f : ℚ → σ) (g : ℚ → τ)
    (claim : ℕ → Φ) : Prop :=
  ∀ C : Set (σ × τ → Policy (Option Φ)), C.Countable →
    ∃ P : Market (Option Φ) ℚ, UnitPrices P ∧
      IsLogicalInductorStream (worlds W) (pay eval) ((fun r => joint f g claim r P) '' C) P

/-- Both the history and every price expression are evaluated at the blended quotes. -/
def blended (p : Φ → ℚ) (c : ℚ) (r : Policy Φ) : Policy Φ where
  day n h := Compile.orders p c 0 0 (r.day n fun i j => (1 - c) * p j + c * h i j)
  causal n _ := (Compile.orders_rank ..).trans (r.causal n _)

theorem blended_eq (p : Φ → ℚ) (c : ℚ) (r : Policy Φ) (P : Market Φ ℚ) :
    (blended p c r).toTrader P = r.toTrader (blend p c P) := by
  funext n
  have same : Compile.combine 0 (blend p c P) 0 = blend p c P := by
    funext i
    simp [Compile.combine]
  change (Compile.orders p c 0 0 (r.day n fun i => blend p c P i.val)).toPortfolio P = _
  rw [Compile.orders_eval p c P (Q := 0) (fun _ _ => rfl), same]
  rfl

theorem flat_respects (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    {z : ℚ} (lo : 0 ≤ z) (hi : z ≤ 1) (n : ℕ) :
    Respects ((worlds W).atDay n) (pay eval) (fun _ => z) := by
  intro q b bound _
  have low := bound none (bottom_mem W n)
  have high := bound (some v) (some_mem.mpr (W.limit_subset n live))
  have eq : (fun _ : Option Φ => z) = z • pay eval (some v) := by
    funext j
    cases j <;> simp [pay, top]
  simp [value, Finsupp.sum, pay] at low
  rw [eq, value_smul_left]
  linarith only [mul_le_mul_of_nonneg_left high lo,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) low]

private theorem windows_of_dense {h : ℚ → σ} {b : σ} (hit : Signal.DenseAnswer h 0 1 b) :
    Moving.Windows (fun _ => h) :=
  ⟨1, one_pos, le_rfl, fun _ => 0, ⟨fun _ => le_rfl, 0, by simp⟩, fun _ => ⟨b, hit⟩⟩

/-- When one price is pinned at half, the spread alone determines both answers. -/
private theorem local_windows {x c : ℚ} (pos : 0 < c) (left : l ≤ x - c) (right : x + c ≤ u)
    (room : (∃ b, Signal.DenseAnswer f l u b) ∨ (∃ b, Signal.DenseAnswer g l u b)) :
    ∃ (pin : Bool) (s : ℚ → σ × τ), Moving.Windows (fun _ => s) ∧
      ∀ p q : ℚ, (if pin then q else p) = 1 / 2 →
        s (p - q) = (f (x + c * (p - 1 / 2)), g (x + c * (q - 1 / 2))) := by
  rcases room with ⟨b, hit⟩ | ⟨b, hit⟩
  · refine ⟨true, fun d => (f (x + c * d), g x), windows_of_dense (b := (b, g x)) ?_, ?_⟩
    · intro a z low gap high
      obtain ⟨y, ay, yz, eq⟩ := hit (x + c * a) (x + c * z)
        (by linarith [mul_pos pos low]) (by linarith [mul_lt_mul_of_pos_left gap pos])
        (by linarith [mul_lt_mul_of_pos_left high pos])
      refine ⟨(y - x) / c, (lt_div_iff₀ pos).mpr (by linarith),
        (div_lt_iff₀ pos).mpr (by linarith), ?_⟩
      simp [mul_div_cancel₀ _ pos.ne', eq]
    intro p q fixed
    change q = 1 / 2 at fixed
    simp [fixed]
  refine ⟨false, fun d => (f x, g (x - c * d)), windows_of_dense (b := (f x, b)) ?_, ?_⟩
  · intro a z low gap high
    obtain ⟨y, zy, ya, eq⟩ := hit (x - c * z) (x - c * a)
      (by linarith [mul_lt_mul_of_pos_left high pos]) (by linarith [mul_lt_mul_of_pos_left gap pos])
      (by linarith [mul_pos pos low])
    refine ⟨(x - y) / c, (lt_div_iff₀ pos).mpr (by linarith),
      (div_lt_iff₀ pos).mpr (by linarith), ?_⟩
    simp [mul_div_cancel₀ _ pos.ne', eq]
  intro p q fixed
  change p = 1 / 2 at fixed
  simp only [fixed, sub_self, mul_zero, add_zero,
    show x - c * (1 / 2 - q) = x + c * (q - 1 / 2) by ring]

/-- Every price can be kept strictly inside the interval of density, including
prices of claims whose signals are never observed. -/
theorem joint_in_interval (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    (lo : 0 ≤ l) (lt : l < u) (hi : u ≤ 1)
    (room : (∃ b, Signal.DenseAnswer f l u b) ∨ (∃ b, Signal.DenseAnswer g l u b))
    (C : Set (σ × τ → Policy (Option Φ))) (count : C.Countable) :
    ∃ P : Market (Option Φ) ℚ, (∀ n j, l < P n j ∧ P n j < u) ∧
      IsLogicalInductorStream (worlds W) (pay eval) ((fun r => joint f g claim r P) '' C) P := by
  let z := (l + u) / 2
  let c := (u - l) / 4
  let x := (1 - c) * z + c / 2
  have low : 0 ≤ z := by unfold z; linarith
  have high : z ≤ 1 := by unfold z; linarith
  have pos : 0 < c := by unfold c; linarith
  have le : c ≤ 1 := by unfold c; linarith
  have left : l ≤ x - c := by
    unfold x
    linarith only [show z - l = 2 * c by unfold z c; ring, pos, mul_le_of_le_one_right pos.le high]
  have right : x + c ≤ u := by
    unfold x
    linarith only [show u - z = 2 * c by unfold z c; ring, pos, mul_nonneg pos.le low]
  obtain ⟨pin, s, rich, read⟩ := local_windows pos left right room
  let ref : Option Φ → ℚ := fun _ => z
  let build (r : σ × τ → Policy (Option Φ)) : Rule (σ × τ) Φ :=
    fun a => blended ref c (r a.2)
  have base := (scaled rich).protects unit live (fun n => top (claim n)) zero
  obtain ⟨P, prices, pinned, safe⟩ :=
    pinned_of_base cap live top (fun _ => pin) base _ (count.image build)
  let Q := blend ref c P
  have price (n j) : Q n j = x + c * (P n j - 1 / 2) := by
    unfold Q blend ref x
    ring
  refine ⟨Q, fun n j => ?_, ?_⟩
  · rw [price]
    constructor
    · linarith only [left, pos, mul_nonneg pos.le (prices n j).1]
    linarith only [right, pos, mul_le_of_le_one_right pos.le (prices n j).2]
  rintro _ ⟨r, hr, rfl⟩
  apply blend_safe pos le (flat_respects live top low high)
  apply safe
  refine ⟨build r, ⟨r, hr, rfl⟩, ?_⟩
  funext n
  have answers := read (P n none) (P n (some (claim n))) (by
    simpa only [leg, apply_ite (P n)] using pinned n)
  simp only [execute, build, answer, blended_eq, joint, answers, price]
  rfl

/-- Local density of one answer of either signal suffices, even if the
other signal discloses its entire price. -/
theorem joint_of_local (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    (room : (∃ l u : ℚ, 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ ∃ b, Signal.DenseAnswer f l u b) ∨
      (∃ l u : ℚ, 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ ∃ b, Signal.DenseAnswer g l u b)) :
    Joint W eval f g claim := by
  intro C count
  obtain ⟨l, u, lo, lt, hi, dense⟩ : ∃ l u : ℚ, 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧
      ((∃ b, Signal.DenseAnswer f l u b) ∨ (∃ b, Signal.DenseAnswer g l u b)) := by
    rcases room with ⟨l, u, lo, lt, hi, hit⟩ | ⟨l, u, lo, lt, hi, hit⟩
    · exact ⟨l, u, lo, lt, hi, .inl hit⟩
    exact ⟨l, u, lo, lt, hi, .inr hit⟩
  obtain ⟨P, prices, safe⟩ := joint_in_interval cap unit zero live top lo lt hi dense C count
  exact ⟨P, fun n j => ⟨lo.trans (prices n j).1.le, (prices n j).2.le.trans hi⟩, safe⟩

end Rati.LogicalInduction.Universal.Effective.Spread
