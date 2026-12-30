/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Adaptive
import Rati.LogicalInduction.CompactReads

/-!
# Uniform rational markets for adaptive policies

An arbitrary external input chooses the policies. At each fixed
history every daily order list is locally determined by this input.
The market itself can then have the same property, for an entire
date at once. Policies keep unrestricted access to the strict past.
No bound on the number of claims or worlds is needed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Uniform

open Adaptive
open Rati.LogicalInduction.Existence

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {e : (C → V) → ℕ → Policy Φ} {r : (C → V) → Rule Φ}

def Described (e : (C → V) → ℕ → Policy Φ) :=
  ∀ k d (P : Market Φ ℚ), Reads fun u => ((e u k).freeze P).day d

def DailyRule (r : (C → V) → Rule Φ) := ∀ n h, Reads (fun u => r u n h)

theorem DailyRule.history (h : DailyRule r) (n : ℕ) :
    Reads fun u => Rule.history (r u) n := by
  classical
  induction n with
  | zero => exact Reads.const _
  | succ n ih =>
    intro u
    obtain ⟨F, prev⟩ := ih u
    obtain ⟨G, now⟩ := h n (Rule.history (r u) n) u
    refine ⟨F ∪ G, fun v eq => ?_⟩
    have p := prev v fun i hi => eq i (mem_union_left _ hi)
    have q := now v fun i hi => eq i (mem_union_right _ hi)
    dsimp only at p q ⊢
    simp only [Rule.history, ← p, q]

theorem DailyRule.row (h : DailyRule r) (n : ℕ) :
    Reads fun u => Rule.market (r u) n :=
  (h.history (n+1)).map fun x => x.val n

theorem Described.replay (h : Described e) (n : ℕ) (P : Market Φ ℚ) (u : C → V) :
    ∃ F : Finset C, ∀ v, (∀ i ∈ F, u i = v i) →
      Replay (freeze (e u) P) (freeze (e v) P) n := by
  classical
  obtain ⟨F, read⟩ := Reads.finite
    (u := fun c : ℕ × ℕ => fun v => ((e v c.1).freeze P).day c.2)
    (fun c => h c.1 c.2 P) ((range (n+1)) ×ˢ (range (n+1))) u
  refine ⟨F, fun v eq k lk d ld => read v eq (k, d) ?_⟩
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le lk), mem_range.mpr (Nat.lt_succ_of_le ld)⟩

private theorem stable {α : Type*} {p q : α → Prop} (a : ∃ x, p x) (b : ∃ x, q x)
    (eq : ∀ x, p x ↔ q x) : Classical.choose a = Classical.choose b := by
  have same : p = q := funext fun x => propext (eq x)
  subst q
  rfl

/-- The chosen row depends only on the set of passing quotes. -/
theorem rule {pass : (C → V) → ℕ → History Φ → Proposer.Quote Φ → Prop}
    (ok : ∀ u n h, ∃ q, pass u n h q)
    (see : ∀ n h, Reads fun u => pass u n h) :
    ∃ r, DailyRule r ∧ ∀ u n h, pass u n h (r u n h) := by
  refine ⟨fun u n h => Classical.choose (ok u n h), fun n h u => ?_,
    fun u n h => Classical.choose_spec (ok u n h)⟩
  obtain ⟨F, same⟩ := see n h u
  exact ⟨F, fun v eq => stable _ _ fun q => iff_of_eq (congrFun (same v eq) q)⟩

theorem restricted [DecidableEq Φ] (allowed : ℕ → (Φ → ℚ) → Prop)
    (fp : FiniteProjectionStream W eval)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (step : ∀ (book : ℕ → ExprStrategy Φ ℚ) (a : History Φ) (n : ℕ),
      ∃ q : Proposer.Quote Φ, allowed n q.val ∧ Proposer.passes fp book a.val n q.val = true)
    (h : Described e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u n j, 0 ≤ P u n j ∧ P u n j ≤ 1) ∧
      (∀ u n, allowed n (P u n)) ∧
      ∀ u, IsLogicalInductorStream W eval
        (Set.range fun k => (e u k).toTrader (P u)) (P u) := by
  classical
  let test (u : C → V) (n) (a : History Φ) (q : Proposer.Quote Φ) :=
    allowed n q.val ∧ Proposer.passes fp (freeze (e u) a.val) a.val n q.val = true
  have ok (u n a) : ∃ q, test u n a q :=
    step (freeze (e u) a.val) a n
  have visible (n a) : Reads fun u => test u n a := by
    intro u
    obtain ⟨F, same⟩ := h.replay n a.val u
    refine ⟨F, fun v eq => funext fun q => ?_⟩
    exact congrArg (fun b => allowed n q.val ∧ b = true) ((same v eq).check fp a.val q.val)
  obtain ⟨r, localRule, valid⟩ := rule ok visible
  refine ⟨fun u => Rule.market (r u), localRule.row, fun u => Rule.unit (r u), ?_,
    fun u => Rule.li (r u) fp unit (e u) (fun n a => (valid u n a).2)⟩
  intro u n
  change allowed n (Rule.market (r u) n)
  rw [Rule.market_eq]
  exact (valid u n _).1

/-- The whole response, including the choice of clearing prices, can
be selected with finite dependence on the external input per date. -/
theorem market (fp : FiniteProjectionStream W eval)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (h : Described e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u n j, 0 ≤ P u n j ∧ P u n j ≤ 1) ∧
      ∀ u, IsLogicalInductorStream W eval
        (Set.range fun k => (e u k).toTrader (P u)) (P u) := by
  classical
  have step (book : ℕ → ExprStrategy Φ ℚ) (a : History Φ) (n : ℕ) :
      ∃ q : Proposer.Quote Φ, True ∧ Proposer.passes fp book a.val n q.val = true := by
    obtain ⟨q, legal, cap⟩ := exists_lia_step fp unit book a.val a.property n
    exact ⟨⟨q, legal⟩, trivial, (Proposer.passes_iff ..).mpr fun w hw =>
      cap w (unit w (W.anti (Nat.zero_le n) hw))⟩
  obtain ⟨P, read, prices, _, safe⟩ := restricted (fun _ _ => True) fp unit step h
  exact ⟨P, read, prices, safe⟩

end Uniform

end Rati.LogicalInduction.Compact
