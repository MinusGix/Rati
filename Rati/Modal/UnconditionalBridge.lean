/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Data.Nat.Pairing
import Rati.LogicalInduction.Complete
import Rati.Modal.DecidableBoundedBridge

/-!
# Unconditional End-to-End Rational `LIA` over Concrete Modal & Bounded-Löb Streams

This module instantiates `Rati.LogicalInduction.Complete.unconditional_lia_exists_over_rat`
directly on all three concrete modal `WorldStream`s of `Rati/Modal/`:

1. **`Countable FinCofin` & `Countable DiagForm`:**
   * Explicit injective Gödel-numbering of `FinCofin` and the mutual self-referential syntax
     `DiagForm` / `OpenTmpl` / `GuardedTmpl` into `ℕ` via `Nat.pair`.
2. **`unconditional_lia_exists_natKripke`:**
   * Zero-hypothesis rational market `P : Market FinCofin ℚ` over `natKripkeCompactStream`
     satisfying all 10 properties of `SatisfiesCompleteLIA` plus convergence of every finite
     consistency level `P n (boxPow (k + 1)) → 0`.
3. **`unconditional_lia_exists_diagProof`:**
   * Zero-hypothesis rational market `P : Market DiagForm ℚ` over `Σ₁` `diagDeductiveStream`
     satisfying all 10 properties of `SatisfiesCompleteLIA`, `boundedFairBotA 40 50 → 1`,
     `boundedTake5 150 → 1`, AND **strict interior Non-Dogmatism** on `boundedFairBotA 4 4`
     (since `allBoxTrueWorld` and `trueDiagWorld` disagree on `(4, 4)` inside `limit`!).
4. **`unconditional_lia_exists_diagDec`:**
   * Zero-hypothesis rational market `P : Market DiagForm ℚ` over `Δ₁` `diagDecStream`
     satisfying all 10 properties of `SatisfiesCompleteLIA` AND **unconditional capability
     inversion** (`boundedFairBotA 4 4 → 0`, `boundedFairBotA 40 50 → 1`, `boundedTake10 4 → 1`,
     `boundedTake5 150 → 1`) with **ZERO trader-membership hypotheses**!
-/

namespace Rati.Modal.UnconditionalBridge

open Rati.Modal Rati.Modal.Semantics Rati.Modal.Boolos Rati.Modal.Intensional
  Rati.Modal.LogicalInductionBridge Rati.Modal.DecidableBoundedBridge
  Rati.LogicalInduction Rati.LogicalInduction.Complete

/-! ## §1 Constructive Countability of `FinCofin` and `DiagForm` -/

section CountableInstances

/-- `FinCofin` is `Countable` via `(s.cofin, s.pts.toList)`. -/
instance : Countable FinCofin := by
  let enc : FinCofin → Bool × Finset ℕ := fun s => (s.cofin, s.pts)
  refine Function.Injective.countable (f := enc) ?_
  intro x y h
  rcases x with ⟨cx, px⟩
  rcases y with ⟨cy, py⟩
  cases h
  rfl

/-- Injective encoding of `List ℕ` into `ℕ` via `Nat.pair`. -/
private def encList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.pair x (encList xs) + 1

private theorem encList_injective : Function.Injective encList := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encList] at h
  | cons x xs ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encList] at h
    | cons y ys =>
      simp only [encList, Nat.add_right_cancel_iff] at h
      have hp : x = y ∧ encList xs = encList ys := by
        have h1 := congrArg Nat.unpair h
        simp only [Nat.unpair_pair, Prod.mk.injEq] at h1
        exact h1
      rw [hp.1, ih hp.2]

mutual
  /-- Mutual injective Gödel numbering of `DiagForm` into `ℕ`. -/
  private def encDiag : DiagForm → ℕ
    | .atom k => encList [0, k]
    | .top => encList [1]
    | .bot => encList [2]
    | .imp a b => encList [3, encDiag a, encDiag b]
    | .box k a => encList [4, k, encDiag a]
    | @DiagForm.fix n sys i =>
        encList (5 :: n :: i.val :: (List.finRange n).map fun j => encGuarded (sys j))

  /-- Mutual injective Gödel numbering of `OpenTmpl n` into `ℕ`. -/
  private def encOpen : {n : ℕ} → OpenTmpl n → ℕ
    | _, .var i => encList [0, i.val]
    | _, .lit φ => encList [1, encDiag φ]
    | _, .top => encList [2]
    | _, .bot => encList [3]
    | _, .imp a b => encList [4, encOpen a, encOpen b]
    | _, .box k a => encList [5, k, encOpen a]

  /-- Mutual injective Gödel numbering of `GuardedTmpl n` into `ℕ`. -/
  private def encGuarded : {n : ℕ} → GuardedTmpl n → ℕ
    | _, .lit φ => encList [0, encDiag φ]
    | _, .top => encList [1]
    | _, .bot => encList [2]
    | _, .imp a b => encList [3, encGuarded a, encGuarded b]
    | _, .box k a => encList [4, k, encOpen a]
end

mutual
  private theorem encDiag_inj : ∀ {φ ψ : DiagForm}, encDiag φ = encDiag ψ → φ = ψ
    | .atom k₁, .atom k₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [hl]
    | .top, .top, _ => rfl
    | .bot, .bot, _ => rfl
    | .imp a₁ b₁, .imp a₂ b₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [encDiag_inj hl.1, encDiag_inj hl.2]
    | .box k₁ a₁, .box k₂ a₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [hl.1, encDiag_inj hl.2]
    | @DiagForm.fix n₁ sys₁ i₁, @DiagForm.fix n₂ sys₂ i₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, true_and] at hl
      rcases hl with ⟨rfl, hi, hmap⟩
      have hi_eq : i₁ = i₂ := Fin.ext hi
      subst hi_eq
      have hsys : sys₁ = sys₂ := by
        funext j
        have hget : ((List.finRange n₁).map fun k => encGuarded (sys₁ k))[j.val]'(by simp) =
            ((List.finRange n₁).map fun k => encGuarded (sys₂ k))[j.val]'(by simp) := by
          simp only [hmap]
        simp only [List.getElem_map, List.getElem_finRange] at hget
        exact encGuarded_inj hget
      rw [hsys]
    | .atom _, .top, h | .atom _, .bot, h | .atom _, .imp _ _, h
    | .atom _, .box _ _, h | .atom _, .fix _ _, h
    | .top, .atom _, h | .top, .bot, h | .top, .imp _ _, h
    | .top, .box _ _, h | .top, .fix _ _, h
    | .bot, .atom _, h | .bot, .top, h | .bot, .imp _ _, h
    | .bot, .box _ _, h | .bot, .fix _ _, h
    | .imp _ _, .atom _, h | .imp _ _, .top, h | .imp _ _, .bot, h
    | .imp _ _, .box _ _, h | .imp _ _, .fix _ _, h
    | .box _ _, .atom _, h | .box _ _, .top, h | .box _ _, .bot, h
    | .box _ _, .imp _ _, h | .box _ _, .fix _ _, h
    | .fix _ _, .atom _, h | .fix _ _, .top, h | .fix _ _, .bot, h
    | .fix _ _, .imp _ _, h | .fix _ _, .box _ _, h => by
      have hl := encList_injective h
      simp at hl

  private theorem encOpen_inj : ∀ {n : ℕ} {t₁ t₂ : OpenTmpl n}, encOpen t₁ = encOpen t₂ → t₁ = t₂
    | _, .var i₁, .var i₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [Fin.ext hl]
    | _, .lit φ₁, .lit φ₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [encDiag_inj hl]
    | _, .top, .top, _ => rfl
    | _, .bot, .bot, _ => rfl
    | _, .imp a₁ b₁, .imp a₂ b₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [encOpen_inj hl.1, encOpen_inj hl.2]
    | _, .box k₁ a₁, .box k₂ a₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [hl.1, encOpen_inj hl.2]
    | _, .var _, .lit _, h | _, .var _, .top, h | _, .var _, .bot, h
    | _, .var _, .imp _ _, h | _, .var _, .box _ _, h
    | _, .lit _, .var _, h | _, .lit _, .top, h | _, .lit _, .bot, h
    | _, .lit _, .imp _ _, h | _, .lit _, .box _ _, h
    | _, .top, .var _, h | _, .top, .lit _, h | _, .top, .bot, h
    | _, .top, .imp _ _, h | _, .top, .box _ _, h
    | _, .bot, .var _, h | _, .bot, .lit _, h | _, .bot, .top, h
    | _, .bot, .imp _ _, h | _, .bot, .box _ _, h
    | _, .imp _ _, .var _, h | _, .imp _ _, .lit _, h | _, .imp _ _, .top, h
    | _, .imp _ _, .bot, h | _, .imp _ _, .box _ _, h
    | _, .box _ _, .var _, h | _, .box _ _, .lit _, h | _, .box _ _, .top, h
    | _, .box _ _, .bot, h | _, .box _ _, .imp _ _, h => by
      have hl := encList_injective h
      simp at hl

  private theorem encGuarded_inj :
      ∀ {n : ℕ} {g₁ g₂ : GuardedTmpl n}, encGuarded g₁ = encGuarded g₂ → g₁ = g₂
    | _, .lit φ₁, .lit φ₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [encDiag_inj hl]
    | _, .top, .top, _ => rfl
    | _, .bot, .bot, _ => rfl
    | _, .imp a₁ b₁, .imp a₂ b₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [encGuarded_inj hl.1, encGuarded_inj hl.2]
    | _, .box k₁ a₁, .box k₂ a₂, h => by
      have hl := encList_injective h
      simp only [List.cons.injEq, and_true, true_and] at hl
      rw [hl.1, encOpen_inj hl.2]
    | _, .lit _, .top, h | _, .lit _, .bot, h | _, .lit _, .imp _ _, h | _, .lit _, .box _ _, h
    | _, .top, .lit _, h | _, .top, .bot, h | _, .top, .imp _ _, h | _, .top, .box _ _, h
    | _, .bot, .lit _, h | _, .bot, .top, h | _, .bot, .imp _ _, h | _, .bot, .box _ _, h
    | _, .imp _ _, .lit _, h | _, .imp _ _, .top, h | _, .imp _ _, .bot, h
    | _, .imp _ _, .box _ _, h
    | _, .box _ _, .lit _, h | _, .box _ _, .top, h | _, .box _ _, .bot, h
    | _, .box _ _, .imp _ _, h => by
      have hl := encList_injective h
      simp at hl
end

/-- `DiagForm` is constructively `Countable`! -/
instance : Countable DiagForm :=
  Function.Injective.countable (f := encDiag) fun _ _ h => encDiag_inj h

end CountableInstances

/-! ## §2 Unconditional Zero-Hypothesis Rational `LIA` on Concrete Modal Streams -/

section ConcreteModalLIA

/-- Boolean evaluation of `FinCofin` claims along `natKripkeCompactStream`. -/
noncomputable def finCofinEval (w : Option ℕ) (a : FinCofin) : ℚ :=
  natKripkeEval (R := ℚ) w a.toNatKripke

theorem finCofinEval_bool (w : Option ℕ) (a : FinCofin) :
    finCofinEval w a = 0 ∨ finCofinEval w a = 1 := by
  unfold finCofinEval natKripkeEval
  cases w
  · by_cases h : NatKripke.standardModel.eval a.toNatKripke <;> simp [h]
  · rename_i n; by_cases h : n ∈ a.toNatKripke.toSet <;> simp [h]

/-- **Unconditional Rational `LIA` over `NatKripke` (`natKripkeCompactStream`)**:
With ZERO trader-membership hypotheses, there exists a rational market `P : Market FinCofin ℚ`
satisfying all 10 properties of `SatisfiesCompleteLIA` AND sending every finite consistency level
`boxPow (k + 1) ⊥` to `0` (`∀ k, ∀ ε > 0, ∃ N, ∀ n ≥ N, P n (boxPow (k + 1) ⊥) < ε`)! -/
theorem unconditional_lia_exists_natKripke :
    ∃ P : Market FinCofin ℚ,
      IsLogicalInductorStream natKripkeCompactStream finCofinEval
        ((completeEfficiencyClass (Φ := FinCofin)).toTraderClass P) P ∧
      SatisfiesCompleteLIA natKripkeCompactStream finCofinEval P ∧
      (∀ k : ℕ, ∀ ε : ℚ, 0 < ε →
        ∃ N : ℕ, ∀ n ≥ N, P n (boxPow (α := FinCofin) (k + 1)) < ε) := by
  obtain ⟨P, hLI, hSat⟩ := unconditional_lia_exists_over_rat
    natKripkeCompactStream_limit_nonempty
    (eval := finCofinEval) (fun w _ a => finCofinEval_bool w a)
  refine ⟨P, hLI, hSat, fun k ε hε => ?_⟩
  refine hSat.disproof (boxPow (α := FinCofin) (k + 1)) (k + 1) (fun n hn w hw => ?_) ε hε
  have hw' : w ∈ natKripkeCompactStream.atDay (k + 1) := natKripkeCompactStream.anti hn hw
  unfold finCofinEval
  have hmap : ∀ m, (boxPow (α := FinCofin) m).toNatKripke =
      boxPow (α := NatKripke) m := fun m => by
    induction m with
    | zero => exact FinCofin.toNatKripke.map_bot
    | succ m ih =>
      rw [boxPow_succ, boxPow_succ, FinCofin.toNatKripke.map_box, ih]
  rw [hmap (k + 1)]
  exact natKripkeEval_boxPow_zero (R := ℚ) k hw'

theorem diagEval_bool (w : DiagPropWorld) (φ : DiagForm) :
    diagEval (R := ℚ) w φ = 0 ∨ diagEval (R := ℚ) w φ = 1 := by
  unfold diagEval
  cases w.val φ <;> simp

/-- **Unconditional Rational `LIA` over `Σ₁` `diagDeductiveStream`**:
With ZERO trader-membership hypotheses, there exists a rational market `P : Market DiagForm ℚ`
satisfying all 10 properties of `SatisfiesCompleteLIA` AND:
1. `boundedFairBotA 40 50 → 1` (cooperation above threshold),
2. `boundedTake5 150 → 1` (spurious 5-and-10 above threshold),
3. **Strict Interior Non-Dogmatism on `boundedFairBotA 4 4`**: bounded strictly away from BOTH
   `0` AND `1` (since `allBoxTrueWorld` satisfies `(4, 4)` while `trueDiagWorld` refutes it inside
   `diagDeductiveStream.limit`)! -/
theorem unconditional_lia_exists_diagProof :
    ∃ P : Market DiagForm ℚ,
      IsLogicalInductorStream diagDeductiveStream (diagEval (R := ℚ))
        ((completeEfficiencyClass (Φ := DiagForm)).toTraderClass P) P ∧
      SatisfiesCompleteLIA diagDeductiveStream (diagEval (R := ℚ)) P ∧
      (∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, 1 - ε < P n (DiagProof.boundedFairBotA 40 50)) ∧
      (∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, 1 - ε < P n (boundedTake5 150)) ∧
      (∃ c₁ > 0, ∃ N₁, ∀ n ≥ N₁, c₁ ≤ P n (DiagProof.boundedFairBotA 4 4)) ∧
      (∃ c₂ > 0, ∃ N₂, ∀ n ≥ N₂, P n (DiagProof.boundedFairBotA 4 4) ≤ 1 - c₂) := by
  obtain ⟨P, hLI, hSat⟩ := unconditional_lia_exists_over_rat
    diagDeductiveStream_limit_nonempty
    (eval := diagEval (R := ℚ)) (fun w _ φ => diagEval_bool w φ)
  refine ⟨P, hLI, hSat, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hprf : DiagProof 92 (DiagProof.boundedFairBotA 40 50) :=
      DiagProof.mono (by omega)
        (DiagProof.diagProof_boundedFairBot_coop (N := 40) (M := 50) (by omega) (by omega)).1
    refine hSat.provability _ 92 (fun n hn w hw => ?_) ε hε
    have hw' := hw _ (DiagProof.mono hn hprf)
    simp [diagEval, hw']
  · intro ε hε
    have hprf : DiagProof 164 (boundedTake5 150) :=
      boundedTake5_falls_into_paradox (N := 150) (by omega)
    refine hSat.provability _ 164 (fun n hn w hw => ?_) ε hε
    have hw' := hw _ (DiagProof.mono hn hprf)
    simp [diagEval, hw']
  · refine hSat.nonDogmatism_pos _ ⟨allBoxTrueWorld, allBoxTrueWorld_mem_limit, ?_⟩
    simp [diagEval, allBoxTrueWorld, DiagProof.boundedFairBotA, DiagProof.boundedFairBotSys,
      allBoxTrueEval, allBoxTrueGuardedEval]
  · refine hSat.nonDogmatism_lt_one _
      ⟨trueDiagWorld (fun _ => False), trueDiagWorld_mem_limit (fun _ => False), ?_⟩
    have hdef : ¬ (DiagProof.boundedFairBotA 4 4).eval (fun _ => False) :=
      DiagProof.diagProof_boundedFairBot_A_defects_below_five (N := 4) (M := 4) (by omega)
        (fun _ => False)
    simp [diagEval, trueDiagWorld, hdef]

/-- **Unconditional Rational `LIA` & Zero-Hypothesis Capability Inversion over `Δ₁`
`diagDecStream`**:
With ZERO trader-membership hypotheses, there exists a rational market `P : Market DiagForm ℚ`
satisfying all 10 properties of `SatisfiesCompleteLIA` AND simultaneously forcing BOTH sides of
the capability inversion:
1. `boundedFairBotA 4 4 → 0` (defection below threshold),
2. `boundedFairBotA 40 50 → 1` (cooperation above threshold),
3. `boundedTake10 4 → 1` (`$10` escape below threshold),
4. `boundedTake5 150 → 1` (`$5` spurious proof above threshold)! -/
theorem unconditional_lia_exists_diagDec :
    ∃ P : Market DiagForm ℚ,
      IsLogicalInductorStream diagDecStream (diagEval (R := ℚ))
        ((completeEfficiencyClass (Φ := DiagForm)).toTraderClass P) P ∧
      SatisfiesCompleteLIA diagDecStream (diagEval (R := ℚ)) P ∧
      (∀ ε : ℚ, 0 < ε →
        (∃ N₁, ∀ n ≥ N₁, P n (DiagProof.boundedFairBotA 4 4) < ε) ∧
        (∃ N₂, ∀ n ≥ N₂, 1 - ε < P n (DiagProof.boundedFairBotA 40 50)) ∧
        (∃ N₃, ∀ n ≥ N₃, 1 - ε < P n (boundedTake10 4)) ∧
        (∃ N₄, ∀ n ≥ N₄, 1 - ε < P n (boundedTake5 150))) := by
  obtain ⟨P, hLI, hSat⟩ := unconditional_lia_exists_over_rat
    diagDecStream_limit_nonempty
    (eval := diagEval (R := ℚ)) (fun w _ φ => diagEval_bool w φ)
  refine ⟨P, hLI, hSat, fun ε hε => ⟨?_, ?_, ?_, ?_⟩⟩
  · have href : DiagDecProof 135 (.imp (DiagProof.boundedFairBotA 4 4) .bot) :=
      diagDecProof_refutes_fairBotA_four 4
    refine hSat.disproof _ 135 (fun n hn w hw => ?_) ε hε
    have hwimp := hw _ (DiagDecProof.mono hn href)
    rw [w.val_imp, w.val_bot] at hwimp
    have hf : w.val (DiagProof.boundedFairBotA 4 4) = false := by
      cases h : w.val (DiagProof.boundedFairBotA 4 4)
      · rfl
      · simp [h] at hwimp
    simp [diagEval, hf]
  · have hprf : DiagDecProof 92 (DiagProof.boundedFairBotA 40 50) :=
      DiagDecProof.mono (by omega)
        (DiagDecProof.of_diagProof
          (DiagProof.diagProof_boundedFairBot_coop (N := 40) (M := 50) (by omega) (by omega)).1)
    refine hSat.provability _ 92 (fun n hn w hw => ?_) ε hε
    have hw' := hw _ (DiagDecProof.mono hn hprf)
    simp [diagEval, hw']
  · have hprf : DiagDecProof 135 (boundedTake10 4) := diagDecProof_proves_boundedTake10_four
    refine hSat.provability _ 135 (fun n hn w hw => ?_) ε hε
    have hw' := hw _ (DiagDecProof.mono hn hprf)
    simp [diagEval, hw']
  · have hprf : DiagDecProof 164 (boundedTake5 150) :=
      DiagDecProof.of_diagProof (boundedTake5_falls_into_paradox (N := 150) (by omega))
    refine hSat.provability _ 164 (fun n hn w hw => ?_) ε hε
    have hw' := hw _ (DiagDecProof.mono hn hprf)
    simp [diagEval, hw']

end ConcreteModalLIA

end Rati.Modal.UnconditionalBridge
