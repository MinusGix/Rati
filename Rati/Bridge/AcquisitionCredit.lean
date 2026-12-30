/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Bridge.AcquisitionOption
import Mathlib.Tactic.Linarith

/-!
# How many different policies can discounting future use produce?

Freeze the continuation values of a fitted purchase tree. At each unowned
node give a fraction of the original ownership premium as credit toward
the purchase. This interpolates between Myopic and Option. Recomputing
all the continuation values with a different time preference is a different
experiment.

We characterize equality of entire plans, including decisions at histories
the plan itself never reaches. The list of breakpoints may have duplicates.
Ties at a breakpoint take the less expensive action of skipping setup.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionOption

variable {S : Type}

namespace Request

variable (r : Request S) (v : Values)

/-- Scale the premium, leaving the reuse decision unchanged. -/
def scaled (a : ℚ) (paid : Bool) : Bool :=
  if paid then decide (0 < r.gross) else decide (r.setup < r.gross + a * v.premium)

/-- The points in [0,1) where increasing credit changes an unowned decision. -/
def cuts : List ℚ :=
  if r.gross ≤ r.setup ∧ r.setup < r.gross + v.premium then
    [(r.setup - r.gross) / v.premium]
  else []

theorem cut_bounds {x : ℚ} (h : x ∈ r.cuts v) : 0 ≤ x ∧ x < 1 := by
  unfold cuts at h
  split at h
  · rename_i hit
    obtain ⟨le, lt⟩ := hit
    have hp : 0 < v.premium := by linarith
    obtain rfl := List.mem_singleton.mp h
    exact ⟨div_nonneg (sub_nonneg.mpr le) hp.le, (div_lt_iff₀ hp).mpr (by linarith)⟩
  · cases h

theorem scaled_zero : r.scaled v 0 = r.prefer ⟨0, 0⟩ := by
  funext paid
  cases paid <;> simp [scaled, prefer, Values.premium, sub_pos]

theorem scaled_one : r.scaled v 1 = r.prefer v := by
  funext paid
  cases paid <;> simp [scaled, prefer, sub_pos]

/-- The fitting criterion uses a strict inequality. In particular a purchase
that just breaks even on the immediate attempt can have a cut at zero. -/
theorem scaled_eq_iff {a b : ℚ} (hp : 0 ≤ v.premium)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    r.scaled v a = r.scaled v b ↔ ∀ x ∈ r.cuts v, (x < a ↔ x < b) := by
  have eq : r.scaled v a = r.scaled v b ↔
      (r.setup < r.gross + a * v.premium ↔ r.setup < r.gross + b * v.premium) := by
    constructor
    · intro h
      simpa [scaled] using congrArg (· = true) (congrFun h false)
    · intro h
      funext paid
      cases paid <;> simp [scaled, h]
  rw [eq]
  unfold cuts
  split
  · rename_i hit
    have pos : 0 < v.premium := by linarith [hit.1, hit.2]
    simp [div_lt_iff₀ pos, sub_lt_iff_lt_add']
  · rename_i miss
    simp only [List.not_mem_nil, false_implies, implies_true, iff_true]
    rcases lt_or_ge r.setup r.gross with low | high
    · exact iff_of_true (by linarith [mul_nonneg ha hp]) (by linarith [mul_nonneg hb hp])
    · have top : r.gross + v.premium ≤ r.setup := le_of_not_gt (fun h => miss ⟨high, h⟩)
      exact iff_of_false (by linarith [mul_le_mul_of_nonneg_right ha' hp])
        (by linarith [mul_le_mul_of_nonneg_right hb' hp])

end Request

namespace Forest

/-- The same fractional credit at every history. -/
def scaled (a : ℚ) : (t : Forest S) → t.Plan
  | nil => ()
  | cons r f g => (fun paid => (r.scaled f.value a paid, scaled a f), scaled a g)

def cuts : Forest S → List ℚ
  | nil => []
  | cons r f g => r.cuts f.value ++ f.cuts ++ g.cuts

@[simp] theorem scaled_zero (t : Forest S) : t.scaled 0 = t.myopic := by
  induction t with
  | nil => rfl
  | cons r f g ih jh =>
    rw [scaled, ih, jh, Request.scaled_zero]
    rfl

@[simp] theorem scaled_one (t : Forest S) : t.scaled 1 = t.best := by
  induction t with
  | nil => rfl
  | cons r f g ih jh =>
    rw [scaled, ih, jh, Request.scaled_one]
    rfl

theorem cut_bounds (t : Forest S) {x : ℚ} (h : x ∈ t.cuts) : 0 ≤ x ∧ x < 1 := by
  induction t with
  | nil => cases h
  | cons r f g ih jh =>
    simp only [cuts, List.mem_append] at h
    rcases h with (root | child) | sibling
    · exact r.cut_bounds _ root
    · exact ih child
    · exact jh sibling

/-- Complete characterization on the fitted tree. Two credit fractions
lead to the same plan exactly when they cross the same thresholds. -/
theorem scaled_eq_iff (t : Forest S) (hc : t.Consistent) {a b : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    t.scaled a = t.scaled b ↔ ∀ x ∈ t.cuts, (x < a ↔ x < b) := by
  induction t with
  | nil =>
    simp [scaled, cuts]
    rfl
  | cons r f g ih jh =>
    have root := r.scaled_eq_iff f.value (f.premium_bounds hc.2.1).1 ha ha' hb hb'
    rw [cuts, List.forall_mem_append, List.forall_mem_append, ← root, ← ih hc.2.1,
      ← jh hc.2.2]
    change ((fun p => (r.scaled f.value a p, f.scaled a)), g.scaled a) =
      ((fun p => (r.scaled f.value b p, f.scaled b)), g.scaled b) ↔ _
    rw [Prod.mk.injEq]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h
      exact ⟨funext fun p => congrArg Prod.fst (congrFun h p), congrArg Prod.snd (congrFun h false)⟩
    · rintro ⟨left, right⟩
      rw [left, right]

/-- A single distinct cut leaves no third strategy to find by tuning.
The same conclusion holds if the fitting procedure produced no cuts. -/
theorem endpoints (t : Forest S) (hc : t.Consistent) {a z : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (only : ∀ x ∈ t.cuts, x = z) :
    t.scaled a = if z < a then t.best else t.myopic := by
  split
  · rename_i h
    rw [← scaled_one, scaled_eq_iff t hc ha ha' zero_le_one le_rfl]
    intro x hx
    exact iff_of_true ((only x hx).symm ▸ h) (t.cut_bounds hx).2
  · rename_i h
    rw [← scaled_zero, scaled_eq_iff t hc ha ha' le_rfl zero_le_one]
    intro x hx
    exact iff_of_false ((only x hx).symm ▸ h) (not_lt.mpr (t.cut_bounds hx).1)

end Forest

end Rati.Bridge.AcquisitionOption
