/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.LogicalInductionBridge

/-!
# `Δ₁`-Decidable Bounded Provability & Probabilistic Anti-Löb (`Modal` vs. `LIA`)

This module sharpens the two main foundational edges of `Rati.Modal.LogicalInductionBridge`:

## Part 1: `Δ₁`-Decidable Bounded Provability (`DiagDecProof` & `diagDecStream`)
In `EffectiveDiagonal.lean`, `DiagProof` only includes positive bounded verification (`Σ₁`:
`DiagProof k φ → DiagProof (k + 1) (□⟨k⟩ φ)`), leaving `allBoxTrueWorld` permanently consistent
with `DiagProof`. In real arithmetic (`PA`), however, **bounded** provability `□⟨k⟩ φ` is
**decidable (`Δ₁`)**: if no proof of length `≤ k` exists, exhaustive proof search refutes
`□⟨k⟩ φ` at a strictly larger cost `refuteCost k := 2 ^ (k + 3)`.

* `DiagDecProof`: Well-founded recursion on budget `n : ℕ` extending `DiagProof` with bounded
  refutation `¬ DiagDecProof k φ → DiagDecProof (refuteCost k) (□⟨k⟩ φ ⟶ ⊥)` (zero circularity
  since `k < refuteCost k`).
* `DiagDecProof.sound` & `DiagDecProof.consistent`: Full soundness and consistency in the
  reflective model `DiagForm.evalDec`.
* `diagDecProof_iff_diagProof_of_lt_eight`: Exact agreement with `DiagProof` for all `n < 8`,
  preserving all `< 5` lower bounds *and* showing `allBoxTrueWorld` still survives during the
  pre-refutation computational window `n < 8` before being eliminated on day `8`!
* **Complete LIA Settlement & Capability Inversion (`li_diagDec_capability_inversion`)**:
  Over `diagDecStream`, **every** Logical Inductor is forced to converge to:
  - `0` on `boundedFairBotA 4 4` (defection below threshold, refuted by day `134`),
  - `1` on `boundedFairBotA 40 50` (cooperation above threshold),
  - `1` on `boundedTake10 4` (`$10` escape below threshold, proved by day `134`),
  - `1` on `boundedTake5 150` (`$5` spurious proof above threshold).
* **Exponential Search Outpacing (`li_timely_bounded_consistency_outpaces_search`)**:
  Every Logical Inductor over `diagDecStream` timely prices `□⟨n⟩ ⊥ < ε` on day `n`, outpacing
  the exponential `2 ^ (n + 3)` exhaustive refutation cost!

## Part 2: Probabilistic Anti-Löb & Modal vs. LIA Self-Reference Contrast
Contrasts modal provability (`□`) directly with Logical Induction's threshold belief (`P_n ≥ p`):
* **Modal Self-Reference (`modal_self_reference_triptych`)**: In any `ProvabilityAlgebra` with
  `StandardModel`, Henkin (`x = □x`) is uniquely `⊤` (`True`), Gödel (`x = (□x)ᶜ`) is uniquely
  `(□⊥)ᶜ` (`True`), and `x = □(xᶜ)` is uniquely `□⊥` (`False`).
* **Probabilistic Anti-Löb (`probabilistic_anti_lob`)**: Replacing `□` with `P_n(·) ≥ p` breaks
  Löb's theorem—there is a market unexploitable against `Set.univ` assigning `P_n(refl) = 1`
  forever while assigning `P_n(phi) = 0` forever!
* **Probabilistic `FairBot` Split (`probabilistic_direct_fairBot_non_unique`,
  `probabilistic_cond_fairBot_non_unique`, `probabilistic_material_fairBot_no_defect_trap`)**:
  Whereas modal `GL` proves `□(c ⇨ b) = □b` and uniquely forces `(C, C)`, under LIA both
  **direct** (`C_A ↔ P_n(C_B) ≥ p`) and **conditional-probability** (`C_A ↔ P_n(C_B | C_A) ≥ p`)
  probabilistic `FairBot`s admit unexploitable `(D, D)` AND `(C, C)` markets against `Set.univ`,
  whereas **material-implication** `FairBot` (`C_A ↔ P_n(C_A → C_B) ≥ p`) rules out `(D, D)` via
  the exact same vacuous-implication explosion (`0 → 0 = 1`) that triggers naive 5-and-10!
-/

namespace Rati.Modal.DecidableBoundedBridge

open Rati.LogicalInduction
open Rati.Modal
open Rati.Modal.ProvabilityAlgebra
open Rati.Modal.Intensional
open Rati.Modal.LogicalInductionBridge
open scoped Provability

/-! ### Part 1: `Δ₁`-Decidable Bounded Provability (`DiagDecProof`) -/

/-- Cost of exhaustively searching all proofs up to budget `k` to refute `□⟨k⟩ φ`:
`refuteCost k = 2 ^ (k + 3)`. Always satisfies `k < refuteCost k` and `8 ≤ refuteCost k`. -/
def refuteCost (k : ℕ) : ℕ := 2 ^ (k + 3)

theorem lt_refuteCost (k : ℕ) : k < refuteCost k := by
  unfold refuteCost
  have h := Nat.lt_two_pow_self (n := k + 3)
  omega

theorem eight_le_refuteCost (k : ℕ) : 8 ≤ refuteCost k := by
  unfold refuteCost
  have h : 2 ^ 3 ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Concrete `Δ₁`-decidable resource-graded proof system extending `DiagProof` with bounded
exhaustive refutation (`¬ DiagDecProof k ψ → DiagDecProof (refuteCost k) (□⟨k⟩ ψ ⟶ ⊥)`).
Defined by well-founded recursion on the budget `n : ℕ`—zero negative self-reference because
every recursive call has strictly smaller budget `m < n`! -/
def DiagDecProof : ℕ → DiagForm → Prop
  | 0, _ => False
  | n + 1, φ =>
      DiagDecProof n φ ∨
      φ = .top ∨
      (∃ α β, φ = .imp α (.imp β α)) ∨
      (∃ α β γ, φ = .imp (.imp α (.imp β γ)) (.imp (.imp α β) (.imp α γ))) ∨
      (∃ (k₁ k₂ : ℕ) (_ : k₁ + k₂ = n) (ψ : DiagForm),
        DiagDecProof k₁ (.imp ψ φ) ∧ DiagDecProof k₂ ψ) ∨
      (∃ ψ, φ = .box n ψ ∧ DiagDecProof n ψ) ∨
      (∃ m₁ m₂ ψ, m₁ ≤ m₂ ∧ φ = .imp (.box m₁ ψ) (.box m₂ ψ)) ∨
      (∃ m₁ m₂ α β, φ = .imp (.box m₁ (.imp α β)) (.imp (.box m₂ α) (.box (m₁ + m₂ + 1) β))) ∨
      (∃ k ψ, φ = .imp (.box k ψ) (.box (k + 1) (.box k ψ))) ∨
      (∃ (m : ℕ) (sys : Fin m → GuardedTmpl m) (i : Fin m),
        φ = .imp (.fix sys i) (DiagForm.unfoldFix sys i)) ∨
      (∃ (m : ℕ) (sys : Fin m → GuardedTmpl m) (i : Fin m),
        φ = .imp (DiagForm.unfoldFix sys i) (.fix sys i)) ∨
      (∃ (k : ℕ) (_ : refuteCost k ≤ n + 1) (ψ : DiagForm),
        φ = .imp (.box k ψ) .bot ∧ ¬ DiagDecProof k ψ)
termination_by n _ => n
decreasing_by
  · exact Nat.lt_succ_self n
  · omega
  · omega
  · exact Nat.lt_succ_self n
  · have := lt_refuteCost k; omega

namespace DiagDecProof

theorem mono {k₁ k₂ : ℕ} {φ : DiagForm} (hle : k₁ ≤ k₂) (h : DiagDecProof k₁ φ) :
    DiagDecProof k₂ φ := by
  induction hle with
  | refl => exact h
  | @step m _ ih =>
    unfold DiagDecProof
    exact Or.inl ih

theorem topIntro : DiagDecProof 1 .top := by
  unfold DiagDecProof; exact Or.inr (Or.inl rfl)

theorem kAx (α β : DiagForm) : DiagDecProof 1 (.imp α (.imp β α)) := by
  unfold DiagDecProof; exact Or.inr (Or.inr (Or.inl ⟨α, β, rfl⟩))

theorem sAx (α β γ : DiagForm) :
    DiagDecProof 1 (.imp (.imp α (.imp β γ)) (.imp (.imp α β) (.imp α γ))) := by
  unfold DiagDecProof; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α, β, γ, rfl⟩)))

theorem mp {k₁ k₂ : ℕ} {φ ψ : DiagForm}
    (h1 : DiagDecProof k₁ (.imp φ ψ)) (h2 : DiagDecProof k₂ φ) :
    DiagDecProof (k₁ + k₂ + 1) ψ := by
  unfold DiagDecProof
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k₁, k₂, rfl, φ, h1, h2⟩))))

theorem nec {k : ℕ} {φ : DiagForm} (h : DiagDecProof k φ) :
    DiagDecProof (k + 1) (.box k φ) := by
  unfold DiagDecProof
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ, rfl, h⟩)))))

theorem boxMono {m₁ m₂ : ℕ} (ψ : DiagForm) (h : m₁ ≤ m₂) :
    DiagDecProof 1 (.imp (.box m₁ ψ) (.box m₂ ψ)) := by
  unfold DiagDecProof
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m₁, m₂, ψ, h, rfl⟩))))))

theorem boxMp (m₁ m₂ : ℕ) (α β : DiagForm) :
    DiagDecProof 1 (.imp (.box m₁ (.imp α β)) (.imp (.box m₂ α) (.box (m₁ + m₂ + 1) β))) := by
  unfold DiagDecProof
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m₁, m₂, α, β, rfl⟩)))))))

theorem boxFour (k : ℕ) (ψ : DiagForm) :
    DiagDecProof 1 (.imp (.box k ψ) (.box (k + 1) (.box k ψ))) := by
  unfold DiagDecProof
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, ψ, rfl⟩))))))))

theorem fixElim {m : ℕ} (sys : Fin m → GuardedTmpl m) (i : Fin m) :
    DiagDecProof 1 (.imp (.fix sys i) (DiagForm.unfoldFix sys i)) := by
  unfold DiagDecProof
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨m, sys, i, rfl⟩)))))))))

theorem fixIntro {m : ℕ} (sys : Fin m → GuardedTmpl m) (i : Fin m) :
    DiagDecProof 1 (.imp (DiagForm.unfoldFix sys i) (.fix sys i)) := by
  unfold DiagDecProof
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨m, sys, i, rfl⟩))))))))))

/-- **Bounded `Δ₁` Exhaustive Refutation Rule**:
If `φ` has no `DiagDecProof` within budget `k`, then `DiagDecProof` proves `□⟨k⟩ φ ⟶ ⊥` at
budget `refuteCost k = 2 ^ (k + 3)`! -/
theorem refute {k : ℕ} {φ : DiagForm} (hnot : ¬ DiagDecProof k φ) :
    DiagDecProof (refuteCost k) (.imp (.box k φ) .bot) := by
  have hpos : 0 < refuteCost k := lt_of_lt_of_le (by omega) (eight_le_refuteCost k)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hm]
  unfold DiagDecProof
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr ⟨k, hm.le, φ, rfl, hnot⟩))))))))))

/-- `DiagDecProof` extends `DiagProof` conservatively on all positive theorems. -/
theorem of_diagProof {k : ℕ} {φ : DiagForm} (h : DiagProof k φ) : DiagDecProof k φ := by
  induction h with
  | mono hle _ ih => exact mono hle ih
  | topIntro => exact topIntro
  | kAx α β => exact kAx α β
  | sAx α β γ => exact sAx α β γ
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | nec _ ih => exact nec ih
  | boxMono ψ hle => exact boxMono ψ hle
  | boxMp m₁ m₂ α β => exact boxMp m₁ m₂ α β
  | boxFour k ψ => exact boxFour k ψ
  | fixElim sys i => exact fixElim sys i
  | fixIntro sys i => exact fixIntro sys i

/-- **Exact Small-Budget Agreement (`n < 8`)**:
Because `refuteCost k ≥ 8` for all `k`, `DiagDecProof` and `DiagProof` prove the exact same
formulas at every budget `n < 8`! -/
theorem iff_diagProof_of_lt_eight :
    ∀ {n : ℕ}, n < 8 → ∀ {φ : DiagForm}, DiagDecProof n φ ↔ DiagProof n φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn φ
    refine ⟨?_, of_diagProof⟩
    intro h
    cases n with
    | zero =>
      unfold DiagDecProof at h
      exact False.elim h
    | succ m =>
      unfold DiagDecProof at h
      rcases h with hmono | rfl | ⟨α, β, rfl⟩ | ⟨α, β, γ, rfl⟩ |
        ⟨k₁, k₂, hsum, ψ, h1, h2⟩ | ⟨ψ, rfl, h1⟩ | ⟨m₁, m₂, ψ, hle, rfl⟩ |
        ⟨m₁, m₂, α, β, rfl⟩ | ⟨k, ψ, rfl⟩ | ⟨d, sys, i, rfl⟩ | ⟨d, sys, i, rfl⟩ |
        ⟨k, hrc, ψ, rfl, _⟩
      · exact DiagProof.mono (Nat.le_succ m) ((ih m (Nat.lt_succ_self m) (by omega)).mp hmono)
      · exact DiagProof.mono (by omega) DiagProof.topIntro
      · exact DiagProof.mono (by omega) (DiagProof.kAx α β)
      · exact DiagProof.mono (by omega) (DiagProof.sAx α β γ)
      · have p1 := (ih k₁ (by omega) (by omega)).mp h1
        have p2 := (ih k₂ (by omega) (by omega)).mp h2
        rw [← hsum]
        exact DiagProof.mp p1 p2
      · exact DiagProof.nec ((ih m (Nat.lt_succ_self m) (by omega)).mp h1)
      · exact DiagProof.mono (by omega) (DiagProof.boxMono ψ hle)
      · exact DiagProof.mono (by omega) (DiagProof.boxMp m₁ m₂ α β)
      · exact DiagProof.mono (by omega) (DiagProof.boxFour k ψ)
      · exact DiagProof.mono (by omega) (DiagProof.fixElim sys i)
      · exact DiagProof.mono (by omega) (DiagProof.fixIntro sys i)
      · have h8 := eight_le_refuteCost k
        omega

end DiagDecProof

/-! #### Reflective Semantics, Soundness, & Consistency of `DiagDecProof` -/

mutual
  /-- Standard reflective semantics of `DiagForm` for `DiagDecProof`. -/
  def evalDec (v : ℕ → Prop) : DiagForm → Prop
    | .atom k => v k
    | .top => True
    | .bot => False
    | .imp φ ψ => evalDec v φ → evalDec v ψ
    | .box k φ => DiagDecProof k φ
    | .fix sys i => evalDecGuarded v (DiagForm.fix sys) (sys i)

  /-- Evaluation of a `GuardedTmpl n` under `DiagDecProof` reflective semantics. -/
  def evalDecGuarded (v : ℕ → Prop) {n : ℕ} (env : Fin n → DiagForm) : GuardedTmpl n → Prop
    | .lit φ => evalDec v φ
    | .top => True
    | .bot => False
    | .imp t₁ t₂ => evalDecGuarded v env t₁ → evalDecGuarded v env t₂
    | .box k t => DiagDecProof k (t.inst env)
end

theorem evalDecGuarded_inst (v : ℕ → Prop) {n : ℕ} (env : Fin n → DiagForm) :
    ∀ (t : GuardedTmpl n), evalDec v (t.inst env) ↔ evalDecGuarded v env t
  | .lit _ => Iff.rfl
  | .top => Iff.rfl
  | .bot => Iff.rfl
  | .imp t₁ t₂ => imp_congr (evalDecGuarded_inst v env t₁) (evalDecGuarded_inst v env t₂)
  | .box _ _ => Iff.rfl

/-- **Soundness of `DiagDecProof`**: Every theorem provable in `DiagDecProof` (including all
bounded exhaustive refutations `□⟨k⟩ ψ ⟶ ⊥`!) is true in `evalDec v`! -/
theorem DiagDecProof.sound :
    ∀ {n : ℕ} {φ : DiagForm}, DiagDecProof n φ → ∀ (v : ℕ → Prop), evalDec v φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro φ h v
    cases n with
    | zero =>
      unfold DiagDecProof at h
      exact False.elim h
    | succ m =>
      unfold DiagDecProof at h
      rcases h with hmono | rfl | ⟨α, β, rfl⟩ | ⟨α, β, γ, rfl⟩ |
        ⟨k₁, k₂, hsum, ψ, h1, h2⟩ | ⟨ψ, rfl, h1⟩ | ⟨m₁, m₂, ψ, hle, rfl⟩ |
        ⟨m₁, m₂, α, β, rfl⟩ | ⟨k, ψ, rfl⟩ | ⟨d, sys, i, rfl⟩ | ⟨d, sys, i, rfl⟩ |
        ⟨k, _, ψ, rfl, hnot⟩
      · exact ih m (Nat.lt_succ_self m) hmono v
      · trivial
      · exact fun a _ => a
      · exact fun f g a => f a (g a)
      · exact (ih k₁ (by omega) h1 v) (ih k₂ (by omega) h2 v)
      · exact h1
      · exact fun hp => DiagDecProof.mono hle hp
      · exact fun hp₁ hp₂ => DiagDecProof.mp hp₁ hp₂
      · exact fun hp => DiagDecProof.nec hp
      · intro hfix
        exact (evalDecGuarded_inst v (DiagForm.fix sys) (sys i)).mpr hfix
      · intro hunf
        exact (evalDecGuarded_inst v (DiagForm.fix sys) (sys i)).mp hunf
      · exact fun hp => hnot hp

/-- **Consistency of `DiagDecProof`**: `.bot` is unprovable at every budget `n : ℕ`! -/
theorem DiagDecProof.consistent (n : ℕ) : ¬ DiagDecProof n .bot :=
  fun h => DiagDecProof.sound h (fun _ => True)

/-- Helper: composition `ψ ⟶ χ` and `φ ⟶ ψ` inside `DiagDecProof` costs `k₁ + k₂ + 6`. -/
theorem DiagDecProof.comp {k₁ k₂ : ℕ} {φ ψ χ : DiagForm}
    (h1 : DiagDecProof k₁ (.imp ψ χ)) (h2 : DiagDecProof k₂ (.imp φ ψ)) :
    DiagDecProof (k₁ + k₂ + 6) (.imp φ χ) := by
  have hk : DiagDecProof (1 + k₁ + 1) (.imp φ (.imp ψ χ)) :=
    DiagDecProof.mp (DiagDecProof.kAx (.imp ψ χ) φ) h1
  have hs : DiagDecProof (1 + (1 + k₁ + 1) + 1) (.imp (.imp φ ψ) (.imp φ χ)) :=
    DiagDecProof.mp (DiagDecProof.sAx φ ψ χ) hk
  have hmp : DiagDecProof ((1 + (1 + k₁ + 1) + 1) + k₂ + 1) (.imp φ χ) :=
    DiagDecProof.mp hs h2
  exact DiagDecProof.mono (by omega) hmp

/-! #### Explicit Bounded Refutations in `DiagDecProof` -/

/-- `DiagDecProof` refutes `boundedFairBotA 4 M` at cost `135` (for *every* opponent budget `M`)! -/
theorem diagDecProof_refutes_fairBotA_four (M : ℕ) :
    DiagDecProof 135 (.imp (DiagProof.boundedFairBotA 4 M) .bot) := by
  have hnot : ¬ DiagDecProof 4 (.imp (DiagProof.boundedFairBotA 4 M)
      (DiagProof.boundedFairBotB 4 M)) := by
    rw [DiagDecProof.iff_diagProof_of_lt_eight (by omega)]
    exact DiagProof.not_diagProof_fairBotA_imp_B_lt_five 4 M (by omega)
  have href : DiagDecProof 128
      (.imp (.box 4 (.imp (DiagProof.boundedFairBotA 4 M) (DiagProof.boundedFairBotB 4 M))) .bot) :=
    DiagDecProof.refute hnot
  have helim : DiagDecProof 1
      (.imp (DiagProof.boundedFairBotA 4 M)
        (.box 4 (.imp (DiagProof.boundedFairBotA 4 M) (DiagProof.boundedFairBotB 4 M)))) :=
    DiagDecProof.of_diagProof (DiagProof.boundedFairBotA_spec 4 M).1
  exact DiagDecProof.comp href helim

/-- `DiagDecProof` provably proves `boundedTake10 4` (`boundedTake5 4 ⟶ ⊥`) at cost `135`! -/
theorem diagDecProof_proves_boundedTake10_four :
    DiagDecProof 135 (boundedTake10 4) := by
  have hnot : ¬ DiagDecProof 4 (.imp (boundedTake10 4) .bot) := by
    rw [DiagDecProof.iff_diagProof_of_lt_eight (by omega)]
    exact not_diagProof_dne_lt_five (boundedTake5 4) (by omega)
  have href : DiagDecProof 128 (.imp (.box 4 (.imp (boundedTake10 4) .bot)) .bot) :=
    DiagDecProof.refute hnot
  have helim : DiagDecProof 1 (.imp (boundedTake5 4) (.box 4 (.imp (boundedTake10 4) .bot))) :=
    DiagDecProof.of_diagProof (boundedTake5_spec 4).1
  exact DiagDecProof.comp href helim

/-! #### The `Δ₁`-Decidable Deductive `WorldStream` (`diagDecStream`) & LIA Theorems -/

/-- Exact deductive `WorldStream` `PC(D_n)` of `DiagDecProof`. -/
def diagDecStream : WorldStream DiagPropWorld where
  atDay n := {w : DiagPropWorld | ∀ φ : DiagForm, DiagDecProof n φ → w.val φ = true}
  anti _ _ hmn _ hw φ hφ := hw φ (DiagDecProof.mono hmn hφ)

/-- True reflective world for `DiagDecProof`. -/
noncomputable def trueDiagDecWorld (v : ℕ → Prop) : DiagPropWorld where
  val φ := by classical exact if evalDec v φ then true else false
  val_top := by classical simp [evalDec]
  val_bot := by classical simp [evalDec]
  val_imp φ ψ := by
    classical
    simp only [evalDec]
    by_cases hφ : evalDec v φ <;> by_cases hψ : evalDec v ψ <;> simp [hφ, hψ]

theorem trueDiagDecWorld_mem_limit (v : ℕ → Prop) :
    trueDiagDecWorld v ∈ diagDecStream.limit := by
  simp only [WorldStream.limit, Set.mem_iInter, diagDecStream, Set.mem_ofPred_eq]
  intro n φ hp
  classical
  simp only [trueDiagDecWorld]
  exact ite_eq_left (DiagDecProof.sound hp v)

theorem diagDecStream_limit_nonempty : diagDecStream.limit.Nonempty :=
  ⟨trueDiagDecWorld (fun _ => True), trueDiagDecWorld_mem_limit _⟩

/-- **Pre-Refutation Survival vs. Day-8 Elimination of `allBoxTrueWorld`**:
In `diagDecStream`:
1. On every day `n < 8`, `allBoxTrueWorld ∈ diagDecStream.atDay n` STILL survives (so low-budget
   reflection remains computationally undecided before exhaustive search finishes!).
2. On day `8`, `DiagDecProof 8 (□⟨0⟩ ⊥ ⟶ ⊥)` eliminates `allBoxTrueWorld` permanently! -/
theorem allBoxTrueWorld_survives_before_eight_eliminated_at_eight :
    (∀ n < 8, allBoxTrueWorld ∈ diagDecStream.atDay n) ∧
    (allBoxTrueWorld ∉ diagDecStream.atDay 8) := by
  constructor
  · intro n hn φ hp
    have hp' := (DiagDecProof.iff_diagProof_of_lt_eight hn).mp hp
    exact allBoxTrueWorld_mem_limit |> fun h =>
      (diagDeductiveStream.limit_subset n h) φ hp'
  · intro hmem
    have href : DiagDecProof 8 (.imp (.box 0 .bot) .bot) :=
      DiagDecProof.refute (DiagDecProof.consistent 0)
    have hval := hmem _ href
    classical
    simp [allBoxTrueWorld, allBoxTrueEval] at hval

section DecidableLI

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- Any `DiagDecProof k φ` forces every Logical Inductor over `diagDecStream` to price `φ`
above `1 - ε`. -/
theorem li_diagDec_converges_of_proof
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDecStream (diagEval (R := R)) 𝒯 P)
    {k : ℕ} {φ : DiagForm} (hproof : DiagDecProof k φ)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader k
      (scaledTrader
        (fun n => ctsIndLt (ε / 2) ((Finsupp.single φ (1 : R)).sum (fun χ q => q * P n χ))
          (1 - ε / 2))
        (Finsupp.single φ (1 : R))) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - ε < P n φ := by
  have hworld : ∀ n ≥ k, ∀ w ∈ diagDecStream.atDay n,
      (1 : R) ≤ (Finsupp.single φ (1 : R)).sum (fun χ q => q * diagEval w χ) := by
    intro n hnk w hw
    have hwφ : w.val φ = true := hw φ (DiagDecProof.mono hnk hproof)
    simp [Finsupp.sum_single_index, diagEval, hwφ]
  obtain ⟨N, hN⟩ := eventually_linear_ge_cts diagDecStream_limit_nonempty hLI
    (Finsupp.single φ 1) 1 k hworld hε hmem
  exact ⟨N, fun n hn => by simpa [Finsupp.sum_single_index] using hN n hn⟩

/-- Any refutation `DiagDecProof k (φ ⟶ ⊥)` forces every Logical Inductor over `diagDecStream`
to price `φ < ε`! -/
theorem li_diagDec_disproof_of_refutation
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDecStream (diagEval (R := R)) 𝒯 P)
    {k : ℕ} {φ : DiagForm} (href : DiagDecProof k (.imp φ .bot))
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader k
      (scaledTrader
        (fun n => ctsIndGt (ε / 2) ((Finsupp.single φ (1 : R)).sum (fun χ q => q * P n χ))
          (0 + ε / 2))
        (-(Finsupp.single φ (1 : R)))) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n φ < ε := by
  have hworld : ∀ n ≥ k, ∀ w ∈ diagDecStream.atDay n,
      (Finsupp.single φ (1 : R)).sum (fun χ q => q * diagEval w χ) ≤ 0 := by
    intro n hnk w hw
    have hwimp : w.val (.imp φ .bot) = true := hw _ (DiagDecProof.mono hnk href)
    rw [w.val_imp, w.val_bot] at hwimp
    have hwφ : w.val φ = false := by
      cases h : w.val φ
      · rfl
      · simp [h] at hwimp
    simp [Finsupp.sum_single_index, diagEval, hwφ]
  obtain ⟨N, hN⟩ := eventually_linear_le_cts diagDecStream_limit_nonempty hLI
    (Finsupp.single φ 1) 0 k hworld hε hmem
  exact ⟨N, fun n hn => by simpa [Finsupp.sum_single_index] using hN n hn⟩

/-- **Complete LIA Settlement & Capability Inversion under `Δ₁` Bounded Decidability**:
Unlike `Σ₁`-only `diagDeductiveStream` (where `(4, 4)` stayed undetermined in `(0, 1)`), over
`diagDecStream` **every** Logical Inductor is uniquely forced on **both** sides of the threshold:
1. `boundedFairBotA 4 4` → **`0`** (defection below threshold),
2. `boundedFairBotA 40 50` → **`1`** (cooperation above threshold),
3. `boundedTake10 4` → **`1`** (`$10` escape below threshold),
4. `boundedTake5 150` → **`1`** (`$5` spurious proof above threshold)! -/
theorem li_diagDec_capability_inversion
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDecStream (diagEval (R := R)) 𝒯 P)
    {ε : R} (hε : 0 < ε)
    (hmem_fb_lo : shiftTrader 135
      (scaledTrader
        (fun n => ctsIndGt (ε / 2)
          ((Finsupp.single (DiagProof.boundedFairBotA 4 4) (1 : R)).sum (fun χ q => q * P n χ))
          (0 + ε / 2))
        (-(Finsupp.single (DiagProof.boundedFairBotA 4 4) (1 : R)))) ∈ 𝒯)
    (hmem_fb_hi : shiftTrader 92
      (scaledTrader
        (fun n => ctsIndLt (ε / 2)
          ((Finsupp.single (DiagProof.boundedFairBotA 40 50) (1 : R)).sum (fun χ q => q * P n χ))
          (1 - ε / 2))
        (Finsupp.single (DiagProof.boundedFairBotA 40 50) (1 : R))) ∈ 𝒯)
    (hmem_510_lo : shiftTrader 135
      (scaledTrader
        (fun n => ctsIndLt (ε / 2)
          ((Finsupp.single (boundedTake10 4) (1 : R)).sum (fun χ q => q * P n χ))
          (1 - ε / 2))
        (Finsupp.single (boundedTake10 4) (1 : R))) ∈ 𝒯)
    (hmem_510_hi : shiftTrader 164
      (scaledTrader
        (fun n => ctsIndLt (ε / 2)
          ((Finsupp.single (boundedTake5 150) (1 : R)).sum (fun χ q => q * P n χ))
          (1 - ε / 2))
        (Finsupp.single (boundedTake5 150) (1 : R))) ∈ 𝒯) :
    (∃ N₁, ∀ n ≥ N₁, P n (DiagProof.boundedFairBotA 4 4) < ε) ∧
    (∃ N₂, ∀ n ≥ N₂, 1 - ε < P n (DiagProof.boundedFairBotA 40 50)) ∧
    (∃ N₃, ∀ n ≥ N₃, 1 - ε < P n (boundedTake10 4)) ∧
    (∃ N₄, ∀ n ≥ N₄, 1 - ε < P n (boundedTake5 150)) := by
  have hfb_hi : DiagDecProof 92 (DiagProof.boundedFairBotA 40 50) :=
    DiagDecProof.mono (by omega)
      (DiagDecProof.of_diagProof
        (DiagProof.diagProof_boundedFairBot_coop (N := 40) (M := 50) (by omega) (by omega)).1)
  have h510_hi : DiagDecProof 164 (boundedTake5 150) :=
    DiagDecProof.of_diagProof (boundedTake5_falls_into_paradox (N := 150) (by omega))
  exact ⟨li_diagDec_disproof_of_refutation hLI (diagDecProof_refutes_fairBotA_four 4) hε hmem_fb_lo,
    li_diagDec_converges_of_proof hLI hfb_hi hε hmem_fb_hi,
    li_diagDec_converges_of_proof hLI diagDecProof_proves_boundedTake10_four hε hmem_510_lo,
    li_diagDec_converges_of_proof hLI h510_hi hε hmem_510_hi⟩

/-- **Exponential Search Outpacing (`li_timely_bounded_consistency_outpaces_search`)**:
Exhaustively refuting `□⟨n⟩ ⊥` in `DiagDecProof` requires exponential budget `2 ^ (n + 3)`.
Yet **every** Logical Inductor over `diagDecStream` timely prices `P n (□⟨n⟩ ⊥) < ε` on **day `n`**
—outpacing the exponential proof search by `2 ^ (n + 3) - n`! -/
theorem li_timely_bounded_consistency_outpaces_search
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDecStream (diagEval (R := R)) 𝒯 P)
    {ε : R} (hε : 0 < ε)
    (hmem : timelySellTrader P (fun k => DiagForm.box k .bot) refuteCost ε ∈ 𝒯) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, P n (.box n .bot) < ε := by
  refine timely_disproof_induction diagDecStream_limit_nonempty hLI
    (fun k => DiagForm.box k .bot) refuteCost
    (fun _ w _ => diagEval_le_one w _)
    (fun k w hw => ?_) hε hmem
  have href : DiagDecProof (refuteCost k) (.imp (.box k .bot) .bot) :=
    DiagDecProof.refute (DiagDecProof.consistent k)
  have hwimp := hw _ href
  rw [w.val_imp, w.val_bot] at hwimp
  have hwbox : w.val (.box k .bot) = false := by
    cases h : w.val (.box k .bot)
    · rfl
    · simp [h] at hwimp
  simp [diagEval, hwbox]

end DecidableLI

/-! ### Part 2: Probabilistic Anti-Löb & Modal vs. LIA Self-Reference Contrast -/

section ModalSelfReference

/-- **Modal Self-Reference Triptych (in any `ProvabilityAlgebra` with `StandardModel`)**:
1. **Henkin / Truth-Teller (`x = □x`)**: uniquely forced to `⊤` (`M.eval x` = `True`).
2. **Gödel sentence (`x = (□x)ᶜ`)**: uniquely forced to `(□⊥)ᶜ` (`M.eval x` = `True`!).
3. **Provable-negation Liar (`x = □(xᶜ)`)**: uniquely forced to `□⊥` (`¬ M.eval x` = `False`). -/
theorem modal_self_reference_triptych {α : Type*} [ProvabilityAlgebra α]
    (M : StandardModel α) :
    (∀ x : α, x = □x → x = ⊤ ∧ M.eval x) ∧
    (∀ x : α, x = (□x)ᶜ → x = (□⊥)ᶜ ∧ M.eval x) ∧
    (∀ x : α, x = □(xᶜ) → x = □⊥ ∧ ¬ M.eval x) := by
  have hnotbot : ¬ M.eval (□(⊥ : α)) := by
    rw [M.eval_box]
    intro h
    exact M.eval_bot (M.sound h)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have htop : x = ⊤ := lob_rule hx.symm.le
    exact ⟨htop, M.sound htop⟩
  · intro x hx
    have hbox : □x = □⊥ :=
      (congrArg ProvabilityAlgebra.box hx).trans (box_compl_box x)
    have hx' : x = (□⊥)ᶜ := by rw [hx, hbox]
    exact ⟨hx', by rw [hx', M.eval_compl]; exact hnotbot⟩
  · intro x hx
    have hbox : x = □⊥ :=
      (hx.trans (congrArg (fun z : α => □(zᶜ)) hx)).trans (box_compl_box (xᶜ))
    exact ⟨hbox, by rw [hbox]; exact hnotbot⟩

end ModalSelfReference

section ProbabilisticAntiLob

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Two claims for Probabilistic Anti-Löb: the target sentence `phi` and the probabilistic
reflection sentence `refl` (`"P_n(phi) ≥ p → phi"`). -/
inductive AntiLobClaim : Type
  | phi
  | refl
deriving DecidableEq, Repr

/-- **Probabilistic Anti-Löb Theorem**:
Replacing modal provability `□` with threshold market belief `P_n(·) ≥ p` (`p ∈ (0, 1)`)
**breaks Löb's theorem**!
Specifically, for the probabilistic Truth-Teller `eval(phi) = 1_{P_n(phi) ≥ p}` and reflection
claim `eval(refl) = 1_{P_n(phi) ≥ p → eval(phi) = 1}`:
1. There exists a market `P₀` unexploitable against **`Set.univ`** (every trader whatsoever!)
   where **`P₀ n refl = 1` forever** (full certainty in reflection!) **yet `P₀ n phi = 0` forever**!
2. Simultaneously, `P₁ ≡ 1` is **also** unexploitable against **`Set.univ`** with `P₁ n refl = 1`
   and `P₁ n phi = 1` forever! -/
theorem probabilistic_anti_lob {p : R} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let evalOf (P : Market AntiLobClaim R) : Unit → AntiLobClaim → R :=
      fun _ c => match c with
        | .phi => if p ≤ P 0 .phi then 1 else 0
        | .refl => if p ≤ P 0 .phi then (if p ≤ P 0 .phi then 1 else 0) else 1
    (∃ P₀ : Market AntiLobClaim R,
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit)) (evalOf P₀) Set.univ P₀ ∧
      (∀ n, P₀ n .refl = 1) ∧ (∀ n, P₀ n .phi = 0)) ∧
    (∃ P₁ : Market AntiLobClaim R,
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit)) (evalOf P₁) Set.univ P₁ ∧
      (∀ n, P₁ n .refl = 1) ∧ (∀ n, P₁ n .phi = 1)) := by
  intro evalOf
  constructor
  · let P₀ : Market AntiLobClaim R := fun _ c => match c with | .phi => 0 | .refl => 1
    refine ⟨P₀, ?_, fun _ => rfl, fun _ => rfl⟩
    intro T _ ⟨_, hhi⟩
    obtain ⟨N, w, _, hgt⟩ := hhi 0
    have hzero : worldProfit P₀ (evalOf P₀) T w N = 0 := by
      unfold worldProfit
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold dayProfit portfolioProfit Finsupp.sum
      refine Finset.sum_eq_zero fun c _ => ?_
      cases c with
      | phi =>
        have hnot : ¬ p ≤ (0 : R) := not_le.mpr hp0
        simp [P₀, evalOf, hnot]
      | refl =>
        have hnot : ¬ p ≤ (0 : R) := not_le.mpr hp0
        simp [P₀, evalOf, hnot]
    linarith
  · let P₁ : Market AntiLobClaim R := fun _ _ => 1
    refine ⟨P₁, ?_, fun _ => rfl, fun _ => rfl⟩
    intro T _ ⟨_, hhi⟩
    obtain ⟨N, w, _, hgt⟩ := hhi 0
    have hzero : worldProfit P₁ (evalOf P₁) T w N = 0 := by
      unfold worldProfit
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold dayProfit portfolioProfit Finsupp.sum
      refine Finset.sum_eq_zero fun c _ => ?_
      cases c <;> simp [P₁, evalOf, hp1]
    linarith

/-- Claims for 2-agent Probabilistic `FairBot` interaction (`coopA`, `coopB`, `impAB`, `impBA`). -/
inductive ProbFairClaim : Type
  | coopA
  | coopB
  | impAB
  | impBA
deriving DecidableEq, Repr

/-- **Direct Probabilistic `FairBot` Non-Uniqueness (`C_A ↔ P(C_B) ≥ p`, `C_B ↔ P(C_A) ≥ p`)**:
Unlike modal `GL` (where `c_A = □c_B, c_B = □c_A` uniquely forces `(C, C)`), under Logical
Induction **both** permanent mutual defection `(0, 0)` and permanent mutual cooperation `(1, 1)`
are 100% unexploitable Logical Inductors against **`Set.univ`**! -/
theorem probabilistic_direct_fairBot_non_unique {p : R} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let evalDirect (P : Market ProbFairClaim R) : Unit → ProbFairClaim → R :=
      fun _ c => match c with
        | .coopA => if p ≤ P 0 .coopB then 1 else 0
        | .coopB => if p ≤ P 0 .coopA then 1 else 0
        | .impAB => if p ≤ P 0 .coopB then (if p ≤ P 0 .coopA then 1 else 0) else 1
        | .impBA => if p ≤ P 0 .coopA then (if p ≤ P 0 .coopB then 1 else 0) else 1
    (∃ P_D : Market ProbFairClaim R,
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
        (evalDirect P_D) Set.univ P_D ∧
      (∀ n, P_D n .coopA = 0) ∧ (∀ n, P_D n .coopB = 0)) ∧
    (∃ P_C : Market ProbFairClaim R,
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
        (evalDirect P_C) Set.univ P_C ∧
      (∀ n, P_C n .coopA = 1) ∧ (∀ n, P_C n .coopB = 1)) := by
  intro evalDirect
  constructor
  · let P_D : Market ProbFairClaim R := fun _ c =>
      match c with | .coopA => 0 | .coopB => 0 | .impAB => 1 | .impBA => 1
    refine ⟨P_D, ?_, fun _ => rfl, fun _ => rfl⟩
    intro T _ ⟨_, hhi⟩
    obtain ⟨N, w, _, hgt⟩ := hhi 0
    have hzero : worldProfit P_D (evalDirect P_D) T w N = 0 := by
      unfold worldProfit
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold dayProfit portfolioProfit Finsupp.sum
      refine Finset.sum_eq_zero fun c _ => ?_
      have hnot : ¬ p ≤ (0 : R) := not_le.mpr hp0
      cases c <;> simp [P_D, evalDirect, hnot]
    linarith
  · let P_C : Market ProbFairClaim R := fun _ _ => 1
    refine ⟨P_C, ?_, fun _ => rfl, fun _ => rfl⟩
    intro T _ ⟨_, hhi⟩
    obtain ⟨N, w, _, hgt⟩ := hhi 0
    have hzero : worldProfit P_C (evalDirect P_C) T w N = 0 := by
      unfold worldProfit
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold dayProfit portfolioProfit Finsupp.sum
      refine Finset.sum_eq_zero fun c _ => ?_
      cases c <;> simp [P_C, evalDirect, hp1]
    linarith

/-- **Conditional-Probability `FairBot` Non-Uniqueness (`C_A ↔ P(C_A ∧ C_B) / P(C_A) ≥ p`,
fallback `0`)**:
Because conditional probability `P(C_B | C_A)` becomes `0 / 0 = 0` at `(D, D)` (Obstacle 1!),
conditional-probability LIA `FairBot`s ALSO admit **both** `(D, D)` and `(C, C)` as Logical
Inductors unexploitable against **`Set.univ`**! -/
theorem probabilistic_cond_fairBot_non_unique {p : R} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let condP (P : Market ProbFairClaim R) (a b : ProbFairClaim) : R :=
      if P 0 a = 0 then 0 else P 0 b / P 0 a
    let evalCond (P : Market ProbFairClaim R) : Unit → ProbFairClaim → R :=
      fun _ c => match c with
        | .coopA => if p ≤ condP P .coopA .impAB then 1 else 0
        | .coopB => if p ≤ condP P .coopB .impBA then 1 else 0
        | .impAB => (if p ≤ condP P .coopA .impAB then 1 else 0) *
            (if p ≤ condP P .coopB .impBA then 1 else 0)
        | .impBA => (if p ≤ condP P .coopB .impBA then 1 else 0) *
            (if p ≤ condP P .coopA .impAB then 1 else 0)
    (∃ P_D : Market ProbFairClaim R,
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
        (evalCond P_D) Set.univ P_D ∧
      (∀ n, P_D n .coopA = 0) ∧ (∀ n, P_D n .coopB = 0)) ∧
    (∃ P_C : Market ProbFairClaim R,
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
        (evalCond P_C) Set.univ P_C ∧
      (∀ n, P_C n .coopA = 1) ∧ (∀ n, P_C n .coopB = 1)) := by
  intro condP evalCond
  constructor
  · let P_D : Market ProbFairClaim R := fun _ _ => 0
    refine ⟨P_D, ?_, fun _ => rfl, fun _ => rfl⟩
    intro T _ ⟨_, hhi⟩
    obtain ⟨N, w, _, hgt⟩ := hhi 0
    have hzero : worldProfit P_D (evalCond P_D) T w N = 0 := by
      unfold worldProfit
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold dayProfit portfolioProfit Finsupp.sum
      refine Finset.sum_eq_zero fun c _ => ?_
      have hnot : ¬ p ≤ (0 : R) := not_le.mpr hp0
      cases c <;> simp [P_D, evalCond, condP, hnot]
    linarith
  · let P_C : Market ProbFairClaim R := fun _ _ => 1
    refine ⟨P_C, ?_, fun _ => rfl, fun _ => rfl⟩
    intro T _ ⟨_, hhi⟩
    obtain ⟨N, w, _, hgt⟩ := hhi 0
    have hzero : worldProfit P_C (evalCond P_C) T w N = 0 := by
      unfold worldProfit
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold dayProfit portfolioProfit Finsupp.sum
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : (1 : R) ≠ 0 := one_ne_zero
      cases c <;> simp [P_C, evalCond, condP, hne, hp1]
    linarith

/-- **Material-Implication Probabilistic `FairBot` Cannot Sit at `(D, D)`**:
By sharp contrast, if Alice cooperates iff `P_n(C_A → C_B) ≥ p` (material implication), then any
self-consistent `(0, 0)` profile is **impossible**: `C_A = 0` makes `C_A → C_B = 1` vacuously,
which forces `P_n(C_A → C_B) = 1 ≥ p` and contradicts `C_A = 0`!
(This is the exact same vacuous-explosion mechanism that breaks naive 5-and-10!) -/
theorem probabilistic_material_fairBot_no_defect_trap {p : R} (hp1 : p ≤ 1)
    (P : Market ProbFairClaim R)
    (hcal_A : P 0 .coopA = if p ≤ P 0 .impAB then 1 else 0)
    (hcal_imp : P 0 .impAB = if P 0 .coopA = 0 then 1 else P 0 .coopB) :
    ¬ (P 0 .coopA = 0 ∧ P 0 .coopB = 0) := by
  rintro ⟨hA, _⟩
  rw [hA] at hcal_imp
  simp only [↓reduceIte] at hcal_imp
  rw [hcal_imp, ite_eq_left hp1] at hcal_A
  rw [hA] at hcal_A
  exact zero_ne_one hcal_A

end ProbabilisticAntiLob

end Rati.Modal.DecidableBoundedBridge
