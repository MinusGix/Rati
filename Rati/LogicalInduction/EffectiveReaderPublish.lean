/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderAsk
import Rati.LogicalInduction.EffectiveReaderTransfer

/-!
# Publishing quotes in the dense answer pattern

Blend each price vector toward a fixed reference vector at which all
the observed claims pay one. This places the desired discount inside
the interval of dense answers. Only one coordinate needs to change
after this step. The recursion builds a complete market from the
original price history, one day at a time.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

def UnitPrices (P : Market Φ ℚ) : Prop := ∀ n j, 0 ≤ P n j ∧ P n j ≤ 1

/-- Each emitted price vector can depend on the whole published
history and the current proposal. -/
structure View (Φ : Type*) where
  publish : (n : ℕ) → (Fin n → Φ → ℚ) → (Φ → ℚ) → Φ → ℚ

namespace View

variable (e : View Φ) {n i : ℕ}

/-- Extend the prices one day at a time, keeping all previously
published rows fixed. Unused rows are set to zero. -/
noncomputable def decode : (n : ℕ) → (Fin n → Φ → ℚ) → Market Φ ℚ
  | 0, _ => fun _ _ => 0
  | n+1, h =>
    let prev := decode n (fun i => h i.castSucc)
    fun k => if k = n then e.publish n (fun i => prev i.val) (h (Fin.last n)) else prev k

noncomputable def past (P : Market Φ ℚ) (n : ℕ) := e.decode n (fun i => P i.val)

noncomputable def output (P : Market Φ ℚ) : Market Φ ℚ := fun n => e.past P (n+1) n

theorem past_eq (P : Market Φ ℚ) (lt : i < n) : e.past P n i = e.output P i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i = n
    · subst i
      rfl
    change (if i = n then e.publish n (fun j => e.past P n j.val) (P n)
      else e.past P n i) = _
    rw [ite_eq_right eq, ih (by omega)]

theorem output_eq (P : Market Φ ℚ) (n : ℕ) :
    e.output P n = e.publish n (fun i => e.output P i.val) (P n) := by
  have eq : (fun i : Fin n => e.past P n i.val) = fun i => e.output P i.val :=
    funext fun i => e.past_eq P i.isLt
  rw [← eq]
  change (if n = n then e.publish n (fun i => e.past P n i.val) (P n) else e.past P n n) = _
  rw [ite_eq_left rfl]

noncomputable def tape (P : Market Φ ℚ) (n : ℕ) (i : Fin n) : Φ → ℚ := e.output P i.val

end View

/-- Data fixed before the market is chosen. -/
structure Engine (ι Φ : Type*) where
  test : ι → ℚ → Bool
  claim : ℕ → Φ
  readers : ℕ → Reader ι Φ
  ref : Φ → ℚ
  bound : ∀ j, 0 ≤ ref j ∧ ref j ≤ 1
  top : ∀ n, ref (claim n) = 1
  c : ℚ
  pos : 0 < c
  le : c ≤ 1
  rich : Thick test c

namespace Engine

variable (e : Engine ι Φ) {n i : ℕ}

theorem blend_unit (unit : UnitPrices P) : UnitPrices (blend e.ref e.c P) := by
  intro n j
  have left := mul_nonneg (sub_nonneg.mpr e.le) (e.bound j).1
  have right := mul_nonneg e.pos.le (unit n j).1
  refine ⟨add_nonneg left right, ?_⟩
  unfold blend
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr e.le) (e.bound j).2,
    mul_le_of_le_one_right e.pos.le (unit n j).2]

private noncomputable def tune (n : ℕ) (h : Fin n → Φ → ℚ) (x : ℚ) : ℚ :=
  if good : 0 ≤ x ∧ x ≤ e.c then
    (e.rich.approx e.pos (joint e.readers n h) good.1 good.2
      (tolerance_pos e.readers e.rich n h)).choose
  else x

private theorem tune_spec (h : Fin n → Φ → ℚ) {x : ℚ} (safe : 0 ≤ x ∧ x ≤ e.c) :
    let d := e.tune n h x
    0 < d ∧ d < e.c ∧
      pattern e.test (joint e.readers n h) d = e.rich.label (joint e.readers n h) ∧
      |d - x| ≤ tolerance e.readers e.rich n h := by
  rw [tune, dite_eq_left safe]
  exact (e.rich.approx e.pos (joint e.readers n h) safe.1 safe.2
    (tolerance_pos e.readers e.rich n h)).choose_spec

noncomputable def publish (n : ℕ) (h : Fin n → Φ → ℚ) (v : Φ → ℚ) (j : Φ) : ℚ := by
  classical
  exact if j = e.claim n then 1 - e.tune n h (e.c * (1 - v j))
    else (1 - e.c) * e.ref j + e.c * v j

private theorem fits (unit : UnitPrices P) (n : ℕ) (j : Φ) :
    0 ≤ e.c * (1 - P n j) ∧ e.c * (1 - P n j) ≤ e.c :=
  ⟨mul_nonneg e.pos.le (sub_nonneg.mpr (unit n j).2),
    mul_le_of_le_one_right e.pos.le (sub_le_self 1 (unit n j).1)⟩

noncomputable def view : View Φ := ⟨e.publish⟩

theorem output_eq (P : Market Φ ℚ) (n : ℕ) :
    e.view.output P n = e.publish n (fun i => e.view.output P i.val) (P n) :=
  e.view.output_eq P n

theorem output_unit (unit : UnitPrices P) : UnitPrices (e.view.output P) := by
  intro n j
  rw [e.output_eq, publish]
  split
  · obtain ⟨lo, hi, _⟩ := e.tune_spec (e.view.tape P n) (e.fits unit n j)
    exact ⟨sub_nonneg.mpr (hi.le.trans e.le), sub_le_self _ lo.le⟩
  exact e.blend_unit unit n j

theorem output_near (unit : UnitPrices P) (n : ℕ) (j : Φ) :
    |e.view.output P n j - blend e.ref e.c P n j| ≤
      tolerance e.readers e.rich n (e.view.tape P n) := by
  rw [e.output_eq, publish, blend]
  split
  · next eq =>
      subst j
      rw [e.top, mul_one]
      have close := (e.tune_spec (e.view.tape P n) (e.fits unit n (e.claim n))).2.2.2
      rw [abs_sub_comm] at close
      convert close using 2
      unfold View.tape
      ring
  rw [sub_self, abs_zero]
  exact (tolerance_pos ..).le

theorem answers (unit : UnitPrices P) (le : i ≤ n) :
    (e.readers i).choose e.test e.claim (e.view.output P) n =
      menu e.readers e.rich n (e.view.tape P n) i := by
  apply menu_eq e.readers e.rich (e.view.tape P n) le
  rw [e.output_eq, publish, ite_eq_left rfl, sub_sub_cancel]
  exact (e.tune_spec (e.view.tape P n) (e.fits unit n (e.claim n))).2.2.1

end Engine

end Rati.LogicalInduction.Universal.Effective.Reader
