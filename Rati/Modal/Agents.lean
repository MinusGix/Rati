/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.FixedPoint

/-!
# Modal Agents & Open-Source Game Theory

This module formalizes modal agents playing symmetric 2-player binary games (such as the
open-source Prisoner's Dilemma of Barasz et al., *Robust Cooperation in the Prisoner's Dilemma:
Program Equilibrium via Provability Logic*) over an arbitrary `ProvabilityAlgebra`.

Rather than encoding Gödel numbering up front, an arena is simply a type of agents `Agent`
together with an outcome map `coop : Agent → Agent → α`, where `coop A B` is the proposition
in `α` that agent `A` cooperates when facing agent `B`.

## Main results

* `fairBot_eq_box_opp`: The counterfactual FairBot `coop A B = □(coop A B ⇨ coop B A)` is
  provably equivalent to `coop A B = □(coop B A)` (via `eq_box_top_of_eq_box_comp`).
* `fairBot_vs_fairBot` & `levelFairBot_vs_levelFairBot`: FairBots mutually cooperate — even
  across arbitrary theory extensions `□[k₁]` and `□[k₂]`.
* `prudentBot_vs_cooperateBot`, `prudentBot_vs_defectBot`, `prudentBot_vs_fairBot`,
  `prudentBot_vs_prudentBot`: PrudentBot exploits `CooperateBot`, defects against `DefectBot`,
  and mutually cooperates with both `FairBot` and `PrudentBot`.
* `trollBot_vs_fairBot`, `trollBot_vs_prudentBot`, `masochistBot_vs_fairBot`: Analysis of
  adversarial/pathological bots (`TrollBot`, `MasochistBot`).
* `CanonicalBot` & `canonicalCoop`: Explicit construction of a consistent 6-agent arena in
  *every* `ProvabilityAlgebra`, proving all specifications are jointly realizable.
-/

namespace Rati.Modal.Agents

open ProvabilityAlgebra
open scoped Provability

variable {α : Type*} [ProvabilityAlgebra α]
variable {Agent : Type*} (coop : Agent → Agent → α)

/-! ### Agent Specifications -/

/-- `CooperateBot`: unconditionally cooperates with every opponent. -/
def IsCooperateBot (A : Agent) : Prop :=
  ∀ B, coop A B = ⊤

/-- `DefectBot`: unconditionally defects against every opponent. -/
def IsDefectBot (A : Agent) : Prop :=
  ∀ B, coop A B = ⊥

/-- `FairBot`: cooperates iff it can prove that its own cooperation implies opponent
cooperation. -/
def IsFairBot (A : Agent) : Prop :=
  ∀ B, coop A B = □(coop A B ⇨ coop B A)

/-- Generalized `FairBot` parameterized by an arbitrary theory extension `k` (`□[k]`). -/
def IsLevelFairBot (k : α) (A : Agent) : Prop :=
  ∀ B, coop A B = □[k] (coop A B ⇨ coop B A)

/-- `PrudentBot`: cooperates iff it proves the opponent cooperates with it *and* proves
(in `T + Con(T)`) that the opponent defects against `DefectBot`. -/
def IsPrudentBot (DB A : Agent) : Prop :=
  ∀ B, coop A B = □(coop B A) ⊓ □₁(coop B DB)ᶜ

/-- `TrollBot`: cooperates iff it can prove the opponent cooperates with `DefectBot`. -/
def IsTrollBot (DB A : Agent) : Prop :=
  ∀ B, coop A B = □(coop B DB)

/-- `MasochistBot`: cooperates iff it can prove the opponent defects against it. -/
def IsMasochistBot (A : Agent) : Prop :=
  ∀ B, coop A B = □(coop B A)ᶜ

/-! ### FairBot Reductions & Mutual Cooperation -/

variable {coop}

/-- **FairBot Reduction**: In any Heyting provability algebra, the counterfactual FairBot equation
`c = □(c ⇨ b)` is equivalent to `c = □b`. -/
theorem fairBot_eq_box_opp {A : Agent} (hA : IsFairBot coop A) (B : Agent) :
    coop A B = □(coop B A) := by
  have h := eq_box_top_of_eq_box_comp (nonExpansive_himp_const (coop B A)) (hA B)
  simpa using h

/-- Generalized FairBot reduction for any relativized provability operator `□[k]`. -/
theorem levelFairBot_eq_relBox_opp {k : α} {A : Agent} (hA : IsLevelFairBot coop k A)
    (B : Agent) : coop A B = □[k] (coop B A) := by
  have h := @eq_box_top_of_eq_box_comp α (relativize k)
    (fun x => x ⇨ coop B A) (@nonExpansive_himp_const α (relativize k) (coop B A))
    (coop A B) (hA B)
  rw [top_himp] at h
  exact h

/-- **Generalized Löbian Cooperation**: Two `LevelFairBot`s at *any* theory extensions `k₁, k₂`
provably mutually cooperate. -/
theorem levelFairBot_vs_levelFairBot {k₁ k₂ : α} {A B : Agent}
    (hA : IsLevelFairBot coop k₁ A) (hB : IsLevelFairBot coop k₂ B) :
    coop A B = ⊤ ∧ coop B A = ⊤ := by
  have hAB : coop A B = □[k₁] (coop B A) := levelFairBot_eq_relBox_opp hA B
  have hBA : coop B A = □[k₂] (coop A B) := levelFairBot_eq_relBox_opp hB A
  have hlob : □(coop A B ⊓ coop B A) ≤ coop A B ⊓ coop B A := by
    rw [box_inf]
    refine le_inf ?_ ?_
    · exact inf_le_right.trans ((box_le_relBox k₁ _).trans hAB.symm.le)
    · exact inf_le_left.trans ((box_le_relBox k₂ _).trans hBA.symm.le)
  exact inf_eq_top_iff.mp (lob_rule hlob)

/-- Two `FairBot`s provably mutually cooperate. -/
theorem fairBot_vs_fairBot {A B : Agent}
    (hA : IsFairBot coop A) (hB : IsFairBot coop B) :
    coop A B = ⊤ ∧ coop B A = ⊤ := by
  have hAB : coop A B = □(coop B A) := fairBot_eq_box_opp hA B
  have hBA : coop B A = □(coop A B) := fairBot_eq_box_opp hB A
  have hlob : □(coop A B ⊓ coop B A) ≤ coop A B ⊓ coop B A := by
    rw [box_inf, ← hAB, ← hBA]
    exact (inf_comm _ _).le
  exact inf_eq_top_iff.mp (lob_rule hlob)

/-- `FairBot` cooperates with `CooperateBot`. -/
theorem fairBot_vs_cooperateBot {FB CB : Agent}
    (hFB : IsFairBot coop FB) (hCB : IsCooperateBot coop CB) :
    coop FB CB = ⊤ := by
  rw [fairBot_eq_box_opp hFB CB, hCB FB, box_top]

/-- `FairBot` against `DefectBot` reduces to `□⊥` (hence defects in any standard model). -/
theorem fairBot_vs_defectBot {FB DB : Agent}
    (hFB : IsFairBot coop FB) (hDB : IsDefectBot coop DB) :
    coop FB DB = □⊥ := by
  rw [fairBot_eq_box_opp hFB DB, hDB FB]

theorem fairBot_defects_vs_defectBot [Nontrivial α] (M : StandardModel α) {FB DB : Agent}
    (hFB : IsFairBot coop FB) (hDB : IsDefectBot coop DB) :
    ¬ M.eval (coop FB DB) := by
  rw [fairBot_vs_defectBot hFB hDB]
  exact M.not_eval_box_bot

/-! ### PrudentBot Combat Matrix -/

/-- `PrudentBot` against `CooperateBot` equals `□₁⊥` (exploits `CooperateBot` in any
standard model). -/
theorem prudentBot_vs_cooperateBot {PB CB DB : Agent}
    (hPB : IsPrudentBot coop DB PB) (hCB : IsCooperateBot coop CB) :
    coop PB CB = □₁⊥ := by
  rw [hPB CB, hCB PB, hCB DB, box_top, compl_top, top_inf_eq]

theorem prudentBot_exploits_cooperateBot [Nontrivial α] (M : StandardModel α) {PB CB DB : Agent}
    (hPB : IsPrudentBot coop DB PB) (hCB : IsCooperateBot coop CB) :
    ¬ M.eval (coop PB CB) ∧ M.eval (coop CB PB) := by
  rw [prudentBot_vs_cooperateBot hPB hCB, hCB PB]
  exact ⟨M.not_eval_boxCon_bot, M.eval_top⟩

/-- `PrudentBot` against `DefectBot` equals `□⊥` (defects in any standard model). -/
theorem prudentBot_vs_defectBot {PB DB : Agent}
    (hPB : IsPrudentBot coop DB PB) (hDB : IsDefectBot coop DB) :
    coop PB DB = □⊥ := by
  rw [hPB DB, hDB PB, hDB DB, compl_bot, boxCon_top, inf_top_eq]

theorem prudentBot_defects_vs_defectBot [Nontrivial α] (M : StandardModel α) {PB DB : Agent}
    (hPB : IsPrudentBot coop DB PB) (hDB : IsDefectBot coop DB) :
    ¬ M.eval (coop PB DB) := by
  rw [prudentBot_vs_defectBot hPB hDB]
  exact M.not_eval_box_bot

/-- `PrudentBot` and `FairBot` provably mutually cooperate. -/
theorem prudentBot_vs_fairBot {PB FB DB : Agent}
    (hPB : IsPrudentBot coop DB PB) (hFB : IsFairBot coop FB) (hDB : IsDefectBot coop DB) :
    coop PB FB = ⊤ ∧ coop FB PB = ⊤ := by
  have hPB_eq : coop PB FB = □(coop FB PB) := by
    rw [hPB FB, fairBot_vs_defectBot hFB hDB, boxCon_con, inf_top_eq]
  have hFB_eq : coop FB PB = □(coop PB FB) := fairBot_eq_box_opp hFB PB
  have hlob : □(coop PB FB ⊓ coop FB PB) ≤ coop PB FB ⊓ coop FB PB := by
    rw [box_inf, ← hPB_eq, ← hFB_eq]
    exact (inf_comm _ _).le
  exact inf_eq_top_iff.mp (lob_rule hlob)

/-- Two `PrudentBot`s provably mutually cooperate. -/
theorem prudentBot_vs_prudentBot {PB₁ PB₂ DB : Agent}
    (h₁ : IsPrudentBot coop DB PB₁) (h₂ : IsPrudentBot coop DB PB₂) (hDB : IsDefectBot coop DB) :
    coop PB₁ PB₂ = ⊤ ∧ coop PB₂ PB₁ = ⊤ := by
  have h12 : coop PB₁ PB₂ = □(coop PB₂ PB₁) := by
    rw [h₁ PB₂, prudentBot_vs_defectBot h₂ hDB, boxCon_con, inf_top_eq]
  have h21 : coop PB₂ PB₁ = □(coop PB₁ PB₂) := by
    rw [h₂ PB₁, prudentBot_vs_defectBot h₁ hDB, boxCon_con, inf_top_eq]
  have hlob : □(coop PB₁ PB₂ ⊓ coop PB₂ PB₁) ≤ coop PB₁ PB₂ ⊓ coop PB₂ PB₁ := by
    rw [box_inf, ← h12, ← h21]
    exact (inf_comm _ _).le
  exact inf_eq_top_iff.mp (lob_rule hlob)

/-! ### Adversarial & Pathological Bots: TrollBot & MasochistBot -/

/-- `TrollBot` cooperates with `CooperateBot`. -/
theorem trollBot_vs_cooperateBot {TB CB DB : Agent}
    (hTB : IsTrollBot coop DB TB) (hCB : IsCooperateBot coop CB) :
    coop TB CB = ⊤ := by
  rw [hTB CB, hCB DB, box_top]

/-- `TrollBot` vs `FairBot`: both defect in any standard model (`□(□⊥)` and `□(□(□⊥))`). -/
theorem trollBot_vs_fairBot {TB FB DB : Agent}
    (hTB : IsTrollBot coop DB TB) (hFB : IsFairBot coop FB) (hDB : IsDefectBot coop DB) :
    coop TB FB = □(□⊥) ∧ coop FB TB = □(□(□⊥)) := by
  have hTF : coop TB FB = □(□⊥) := by
    rw [hTB FB, fairBot_vs_defectBot hFB hDB]
  have hFT : coop FB TB = □(□(□⊥)) := by
    rw [fairBot_eq_box_opp hFB TB, hTF]
  exact ⟨hTF, hFT⟩

theorem trollBot_vs_fairBot_both_defect [Nontrivial α] (M : StandardModel α) {TB FB DB : Agent}
    (hTB : IsTrollBot coop DB TB) (hFB : IsFairBot coop FB) (hDB : IsDefectBot coop DB) :
    ¬ M.eval (coop TB FB) ∧ ¬ M.eval (coop FB TB) := by
  rcases trollBot_vs_fairBot hTB hFB hDB with ⟨h1, h2⟩
  rw [h1, h2]
  exact ⟨M.not_eval_box_iterate_bot 1, M.not_eval_box_iterate_bot 2⟩

/-- `TrollBot` vs `PrudentBot`: both defect in any standard model. -/
theorem trollBot_vs_prudentBot {TB PB DB : Agent}
    (hTB : IsTrollBot coop DB TB) (hPB : IsPrudentBot coop DB PB) (hDB : IsDefectBot coop DB) :
    coop TB PB = □(□⊥) ∧ coop PB TB = □(□(□⊥)) := by
  have hTP : coop TB PB = □(□⊥) := by
    rw [hTB PB, prudentBot_vs_defectBot hPB hDB]
  have hTD : coop TB DB = □⊥ := by
    rw [hTB DB, hDB DB]
  have hPT : coop PB TB = □(□(□⊥)) := by
    rw [hPB TB, hTP, hTD, boxCon_con, inf_top_eq]
  exact ⟨hTP, hPT⟩

/-- `MasochistBot` vs `FairBot`: `MB` reduces to `□⊥` and `FB` reduces to `□(□⊥)`. -/
theorem masochistBot_vs_fairBot {MB FB : Agent}
    (hMB : IsMasochistBot coop MB) (hFB : IsFairBot coop FB) :
    coop MB FB = □⊥ ∧ coop FB MB = □(□⊥) := by
  have hFB_eq : coop FB MB = □(coop MB FB) := fairBot_eq_box_opp hFB MB
  have hMB_eq : coop MB FB = □(□(coop MB FB))ᶜ :=
    (hMB FB).trans (by rw [hFB_eq])
  have hle_box : coop MB FB ≤ □(coop MB FB) := by
    calc
      coop MB FB = □(□(coop MB FB))ᶜ := hMB_eq
      _ ≤ □(□(coop MB FB) ⇨ coop MB FB) := by
        apply box_mono
        rw [← himp_bot]
        exact himp_le_himp_left bot_le
      _ ≤ □(coop MB FB) := box_lob _
  have hle_bot : coop MB FB ≤ □⊥ := by
    have h1 : coop MB FB ≤ □(coop MB FB)ᶜ := by
      calc
        coop MB FB = □(□(coop MB FB))ᶜ := hMB_eq
        _ ≤ □(coop MB FB)ᶜ := box_mono (compl_le_compl hle_box)
    calc
      coop MB FB ≤ □(coop MB FB) ⊓ □(coop MB FB)ᶜ := le_inf hle_box h1
      _ = □(coop MB FB ⊓ (coop MB FB)ᶜ) := (box_inf _ _).symm
      _ = □⊥ := by rw [inf_compl_eq_bot]
  have hMB_bot : coop MB FB = □⊥ :=
    le_antisymm hle_bot (hMB_eq.symm ▸ box_mono bot_le)
  exact ⟨hMB_bot, hFB_eq.trans (congrArg box hMB_bot)⟩

/-- `MasochistBot` vs itself reduces to `□⊥` (via Gödel's Second Incompleteness Theorem). -/
theorem masochistBot_vs_self {MB : Agent} (hMB : IsMasochistBot coop MB) :
    coop MB MB = □⊥ := by
  have h := eq_box_top_of_eq_box_comp nonExpansive_compl (hMB MB)
  simpa using h

/-! ### Canonical 6-Agent Realizability Witness -/

/-- A concrete finite roster of the six canonical modal bots. -/
inductive CanonicalBot
  | cooperate
  | defect
  | fair
  | prudent
  | troll
  | masochist
deriving DecidableEq, Repr

/-- Explicit closed-form cooperation matrix for `CanonicalBot` in any `ProvabilityAlgebra`. -/
def canonicalCoop : CanonicalBot → CanonicalBot → α
  | .cooperate, _ => ⊤
  | .defect, _ => ⊥
  | .fair, .cooperate => ⊤
  | .fair, .defect => □⊥
  | .fair, .fair => ⊤
  | .fair, .prudent => ⊤
  | .fair, .troll => □(□(□⊥))
  | .fair, .masochist => □(□⊥)
  | .prudent, .cooperate => □₁⊥
  | .prudent, .defect => □⊥
  | .prudent, .fair => ⊤
  | .prudent, .prudent => ⊤
  | .prudent, .troll => □(□(□⊥))
  | .prudent, .masochist => □(□⊥)
  | .troll, .cooperate => ⊤
  | .troll, .defect => □⊥
  | .troll, .fair => □(□⊥)
  | .troll, .prudent => □(□⊥)
  | .troll, .troll => □(□⊥)
  | .troll, .masochist => ⊤
  | .masochist, .cooperate => □⊥
  | .masochist, .defect => ⊤
  | .masochist, .fair => □⊥
  | .masochist, .prudent => □⊥
  | .masochist, .troll => □⊥
  | .masochist, .masochist => □⊥

theorem canonical_cooperate : IsCooperateBot (canonicalCoop (α := α)) .cooperate :=
  fun _ => rfl

theorem canonical_defect : IsDefectBot (canonicalCoop (α := α)) .defect :=
  fun _ => rfl

theorem canonical_fair : IsFairBot (canonicalCoop (α := α)) .fair := by
  intro B
  cases B <;> simp only [canonicalCoop]
  · simp [box_top]
  · exact (box_lob_eq ⊥).symm
  · simp [box_top]
  · simp [box_top]
  · exact (box_lob_eq (□(□⊥))).symm
  · exact (box_lob_eq (□⊥)).symm

theorem canonical_prudent : IsPrudentBot (canonicalCoop (α := α)) .defect .prudent := by
  intro B
  cases B <;> simp only [canonicalCoop]
  · simp [box_top]
  · simp [boxCon_top]
  · simp [box_top, boxCon_con]
  · simp [box_top, boxCon_con]
  · simp [boxCon_con]
  · simp [inf_eq_left.mpr box_box_bot_le_boxCon_bot]

theorem canonical_troll : IsTrollBot (canonicalCoop (α := α)) .defect .troll := by
  intro B
  cases B <;> simp [canonicalCoop, box_top]

theorem canonical_masochist : IsMasochistBot (canonicalCoop (α := α)) .masochist := by
  intro B
  cases B <;> simp only [canonicalCoop]
  · simp
  · simp [box_top]
  · exact box_compl_box_box_bot.symm
  · exact box_compl_box_box_bot.symm
  · simp
  · exact godel_second_incompleteness.symm

end Rati.Modal.Agents
