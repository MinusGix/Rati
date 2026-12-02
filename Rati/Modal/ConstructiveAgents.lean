/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.BoolosNormalForm
import Rati.Modal.MultiAgents
import Rati.Modal.Partition

/-!
# Constructive (`iGL`) vs. Classical (`GL`) Modal Combat

Every theorem in `Rati.Modal.Agents`, `Rati.Modal.FixedPoint`, and `Rati.Modal.MultiFixedPoint`
is proved over an arbitrary Heyting `ProvabilityAlgebra` (`iGL`), without assuming the Law of
Excluded Middle. Using the concrete non-Boolean model `NatSeq Sierp` (`Rati.Modal.Semantics`),
this module proves that constructive `iGL` modal combat genuinely diverges from classical `GL`:

## Main results

1. **`DoubleNegFairBot` vs. `FairBot` (`IsDoubleNegFairBot`)**:
   * **Classical Collapse (`doubleNegFairBot_iff_fairBot_of_boolean`)**: In every Boolean
     `ProvabilityAlgebra` (`GL`), `DoubleNegFairBot` (`coop A B = (□(coop A B ⇨ coop B A))ᶜᶜ`)
     is **identical** to `FairBot` (`coop A B = □(coop A B ⇨ coop B A)`).
   * **Intuitionistic Mutual Cooperation (`doubleNegFairBot_vs_fairBot`)**: Even in arbitrary
     `iGL`, `DoubleNegFairBot` and `FairBot` still provably mutually cooperate (`⊤, ⊤`).
   * **Constructive Combat Separation (`constructiveArena_separation`)**: In a concrete 6-agent
     arena over `NatSeq Sierp` containing a non-Boolean intuitionistic agent `MidBot` (`midSeq`):
     - `DoubleNegFairBot` **constructively cooperates** with `MidBot` (`coop DNFB Mid = ⊤`),
     - `FairBot` **strictly fails to constructively cooperate** with `MidBot`
       (`coop FB Mid = □midSeq ≠ ⊤`), even though `(coop FB Mid)ᶜᶜ = ⊤` and
       `□(coop DNFB Mid) = ⊤ ≠ □(coop FB Mid)`!
     - `MasochistBot` against `MidBot` collapses to `□⊥` (`coop MB Mid = □⊥`) despite
       `MidBot ≠ ⊤`.
2. **Parametric Guarded Fixed-Point Separation (`igl_vs_gl_fixedPoint_separation`)**:
   * The guarded equations `x = □((□a)ᶜᶜ ⊓ x)` and `y = □(□a ⊓ y)` have identical unique fixed
     points in every Boolean `ProvabilityAlgebra` (`GL`), yet strictly different unique fixed
     points (`⊤ ≠ □(□midSeq)`) in `NatSeq Sierp` (`iGL`).
3. **Partition Booleanity Contrast (`sierpSeq_partition_no_mid`)**:
   * Every `Partition (NatSeq Sierp) ι` is forced to avoid `Sierp.mid` at every coordinate `n`—
     formally explaining why finite-partition decision problems (`Rati.Modal.Decision`) always
     live inside the Boolean skeleton of any `ProvabilityAlgebra`.
-/

namespace Rati.Modal.ConstructiveAgents

open Rati.Modal
open Rati.Modal.ProvabilityAlgebra
open Rati.Modal.Agents
open Rati.Modal.Semantics
open Rati.Modal.Boolos
open scoped Provability

/-! ### 1. `DoubleNegFairBot`: Classical Equivalence & Intuitionistic Cooperation -/

/-- Classical-negation variant of `FairBot`: cooperates iff it is not refutable that it can
prove its cooperation implies opponent cooperation (`coop A B = (□(coop A B ⇨ coop B A))ᶜᶜ`). -/
def IsDoubleNegFairBot {α : Type*} [ProvabilityAlgebra α] {Agent : Type*}
    (coop : Agent → Agent → α) (A : Agent) : Prop :=
  ∀ B, coop A B = (□(coop A B ⇨ coop B A))ᶜᶜ

/-- **Classical Collapse (`GL`)**: In any Boolean `ProvabilityAlgebra`, `IsDoubleNegFairBot` and
`IsFairBot` are literally identical specifications! -/
theorem doubleNegFairBot_iff_fairBot_of_boolean {α : Type*} [ProvabilityAlgebra α]
    (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤) {Agent : Type*} (coop : Agent → Agent → α) (A : Agent) :
    IsDoubleNegFairBot coop A ↔ IsFairBot coop A := by
  unfold IsDoubleNegFairBot IsFairBot
  constructor <;> intro h B
  · exact (h B).trans (compl_compl_eq hcompl _)
  · exact (h B).trans (compl_compl_eq hcompl _).symm

/-- **Intuitionistic Mutual Cooperation (`iGL`)**: Even without Excluded Middle,
`DoubleNegFairBot` and `FairBot` provably mutually cooperate in every `ProvabilityAlgebra`! -/
theorem doubleNegFairBot_vs_fairBot {α : Type*} [ProvabilityAlgebra α] {Agent : Type*}
    {coop : Agent → Agent → α} {A B : Agent}
    (hA : IsDoubleNegFairBot coop A) (hB : IsFairBot coop B) :
    coop A B = ⊤ ∧ coop B A = ⊤ := by
  have hBA : coop B A = □(coop A B) := fairBot_eq_box_opp hB A
  have hAB_ge : □(coop B A) ≤ coop A B := by
    calc □(coop B A)
        ≤ □(coop A B ⇨ coop B A) := box_mono (le_himp_iff.mpr inf_le_left)
      _ ≤ (□(coop A B ⇨ coop B A))ᶜᶜ := le_compl_compl
      _ = coop A B := (hA B).symm
  have hlob : □(coop A B ⊓ coop B A) ≤ coop A B ⊓ coop B A := by
    rw [box_inf]
    exact le_inf (inf_le_right.trans hAB_ge) (inf_le_left.trans hBA.symm.le)
  exact inf_eq_top_iff.mp (lob_rule hlob)

/-- Two `DoubleNegFairBot`s also provably mutually cooperate in every `ProvabilityAlgebra`. -/
theorem doubleNegFairBot_vs_doubleNegFairBot {α : Type*} [ProvabilityAlgebra α] {Agent : Type*}
    {coop : Agent → Agent → α} {A B : Agent}
    (hA : IsDoubleNegFairBot coop A) (hB : IsDoubleNegFairBot coop B) :
    coop A B = ⊤ ∧ coop B A = ⊤ := by
  have hAB : □(coop B A) ≤ coop A B :=
    (box_mono (le_himp_iff.mpr inf_le_left)).trans (le_compl_compl.trans (hA B).symm.le)
  have hBA : □(coop A B) ≤ coop B A :=
    (box_mono (le_himp_iff.mpr inf_le_left)).trans (le_compl_compl.trans (hB A).symm.le)
  have hlob : □(coop A B ⊓ coop B A) ≤ coop A B ⊓ coop B A := by
    rw [box_inf]
    exact le_inf (inf_le_right.trans hAB) (inf_le_left.trans hBA)
  exact inf_eq_top_iff.mp (lob_rule hlob)

/-! ### 2. Concrete Non-Boolean Arena in `NatSeq Sierp` (`MidBot` Separation) -/

/-- The constant intuitionistic middle proposition in `NatSeq Sierp`. -/
def midSeq : NatSeq Sierp := ⟨fun _ => .mid⟩

theorem box_midSeq_val (n : ℕ) :
    (□midSeq).val n = if n = 0 then .top else .mid := by
  cases n with
  | zero => rfl
  | succ n =>
    change (Finset.range (n + 1)).inf (fun _ => Sierp.mid) = Sierp.mid
    refine le_antisymm ?_ ?_
    · exact Finset.inf_le (Finset.mem_range.mpr (Nat.succ_pos n))
    · rw [Finset.le_inf_iff]; intro _ _; exact le_rfl

theorem box_midSeq_ne_top : □midSeq ≠ ⊤ := by
  intro h
  have h1 := congrArg (fun s : NatSeq Sierp => s.val 1) h
  rw [box_midSeq_val 1] at h1
  change Sierp.mid = Sierp.top at h1
  cases h1

theorem box_midSeq_dne_eq_top : (□midSeq)ᶜᶜ = ⊤ := by
  ext n
  change (((□midSeq).val n)ᶜ)ᶜ = Sierp.top
  rw [box_midSeq_val n]
  split_ifs <;> decide

theorem box_box_midSeq_ne_top : □(□midSeq) ≠ ⊤ := by
  intro h
  have h2 := congrArg (fun s : NatSeq Sierp => s.val 2) h
  have hle : (□(□midSeq)).val 2 ≤ (□midSeq).val 1 :=
    Finset.inf_le (f := (□midSeq).val) (Finset.mem_range.mpr (by decide : 1 < 2))
  rw [h2, box_midSeq_val 1] at hle
  change Sierp.top ≤ Sierp.mid at hle
  exact absurd hle (by decide)

theorem midSeq_compl_eq_bot : midSeqᶜ = ⊥ := by
  ext n
  change Sierp.midᶜ = Sierp.bot
  rfl

theorem box_bot_sierp_val (n : ℕ) :
    (□(⊥ : NatSeq Sierp)).val n = if n = 0 then .top else .bot := by
  cases n with
  | zero => rfl
  | succ n =>
    change (Finset.range (n + 1)).inf (fun _ => Sierp.bot) = Sierp.bot
    refine le_antisymm ?_ bot_le
    exact Finset.inf_le (Finset.mem_range.mpr (Nat.succ_pos n))

theorem box_bot_sierp_dne : (□(⊥ : NatSeq Sierp))ᶜᶜ = □⊥ := by
  ext n
  change (((□(⊥ : NatSeq Sierp)).val n)ᶜ)ᶜ = (□(⊥ : NatSeq Sierp)).val n
  rw [box_bot_sierp_val n]
  split_ifs <;> decide

theorem box_box_bot_sierp_val (n : ℕ) :
    (□(□(⊥ : NatSeq Sierp))).val n = if n ≤ 1 then .top else .bot := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      change (Finset.range 1).inf (fun m => (□(⊥ : NatSeq Sierp)).val m) = Sierp.top
      rw [Finset.range_one, Finset.inf_singleton, box_bot_sierp_val 0]
      rfl
    | succ n =>
      change (Finset.range (n + 2)).inf (fun m => (□(⊥ : NatSeq Sierp)).val m) = Sierp.bot
      refine le_antisymm ?_ bot_le
      have hle : (Finset.range (n + 2)).inf (fun m => (□(⊥ : NatSeq Sierp)).val m) ≤
          (□(⊥ : NatSeq Sierp)).val 1 :=
        Finset.inf_le (Finset.mem_range.mpr (by omega))
      rw [box_bot_sierp_val 1] at hle
      exact hle

theorem box_box_bot_sierp_dne : (□(□(⊥ : NatSeq Sierp)))ᶜᶜ = □(□⊥) := by
  ext n
  change (((□(□(⊥ : NatSeq Sierp))).val n)ᶜ)ᶜ = (□(□(⊥ : NatSeq Sierp))).val n
  rw [box_box_bot_sierp_val n]
  split_ifs <;> decide

/-- Six agents in our constructive `iGL` combat arena over `NatSeq Sierp`. -/
inductive ConstructiveBot : Type
  | CB    -- CooperateBot
  | DB    -- DefectBot
  | FB    -- FairBot
  | DNFB  -- DoubleNegFairBot (classically identical to FairBot!)
  | MB    -- MasochistBot
  | Mid   -- Non-Boolean intuitionistic MidBot
deriving DecidableEq, Repr

/-- Explicit cooperation matrix in `NatSeq Sierp` realizing all 6 `ConstructiveBot`s. -/
def constructiveCoop : ConstructiveBot → ConstructiveBot → NatSeq Sierp
  | .CB,   _     => ⊤
  | .DB,   _     => ⊥
  | .Mid,  _     => midSeq
  | .FB,   .CB   => ⊤
  | .FB,   .DB   => □⊥
  | .FB,   .FB   => ⊤
  | .FB,   .DNFB => ⊤
  | .FB,   .MB   => □(□⊥)
  | .FB,   .Mid  => □midSeq
  | .DNFB, .CB   => ⊤
  | .DNFB, .DB   => □⊥
  | .DNFB, .FB   => ⊤
  | .DNFB, .DNFB => ⊤
  | .DNFB, .MB   => □(□⊥)
  | .DNFB, .Mid  => ⊤
  | .MB,   .CB   => □⊥
  | .MB,   .DB   => ⊤
  | .MB,   .FB   => □⊥
  | .MB,   .DNFB => □⊥
  | .MB,   .MB   => □⊥
  | .MB,   .Mid  => □⊥

theorem constructiveCoop_isCB : IsCooperateBot constructiveCoop .CB := fun _ => rfl

theorem constructiveCoop_isDB : IsDefectBot constructiveCoop .DB := fun _ => rfl

theorem constructiveCoop_isFB : IsFairBot constructiveCoop .FB := by
  intro B
  cases B with
  | CB => simp [constructiveCoop, box_top]
  | DB =>
    change □⊥ = □(□⊥ ⇨ ⊥)
    rw [himp_bot, godel_second_incompleteness]
  | FB => simp [constructiveCoop, box_top]
  | DNFB => simp [constructiveCoop, box_top]
  | MB =>
    change □(□⊥) = □(□(□⊥) ⇨ □⊥)
    exact (box_lob_eq (□⊥)).symm
  | Mid =>
    change □midSeq = □(□midSeq ⇨ midSeq)
    exact (box_lob_eq midSeq).symm

theorem constructiveCoop_isDNFB : IsDoubleNegFairBot constructiveCoop .DNFB := by
  intro B
  cases B with
  | CB => simp [constructiveCoop, box_top]
  | DB =>
    change □⊥ = (□(□⊥ ⇨ ⊥))ᶜᶜ
    rw [himp_bot, godel_second_incompleteness, box_bot_sierp_dne]
  | FB => simp [constructiveCoop, box_top]
  | DNFB => simp [constructiveCoop, box_top]
  | MB =>
    change □(□⊥) = (□(□(□⊥) ⇨ □⊥))ᶜᶜ
    rw [box_lob_eq (□⊥), box_box_bot_sierp_dne]
  | Mid =>
    change ⊤ = (□(⊤ ⇨ midSeq))ᶜᶜ
    rw [top_himp, box_midSeq_dne_eq_top]

theorem constructiveCoop_isMB : IsMasochistBot constructiveCoop .MB := by
  intro B
  cases B with
  | CB =>
    change □⊥ = □(⊤ᶜ)
    rw [compl_top]
  | DB =>
    change ⊤ = □(⊥ᶜ)
    rw [compl_bot, box_top]
  | FB =>
    change □⊥ = □(□(□⊥))ᶜ
    exact box_compl_box_box_bot.symm
  | DNFB =>
    change □⊥ = □(□(□⊥))ᶜ
    exact box_compl_box_box_bot.symm
  | MB =>
    change □⊥ = □(□⊥)ᶜ
    exact godel_second_incompleteness.symm
  | Mid =>
    change □⊥ = □(midSeqᶜ)
    rw [midSeq_compl_eq_bot]

/-- **Constructive (`iGL`) vs. Classical (`GL`) Modal Combat Separation**:
In the consistent 6-agent `NatSeq Sierp` arena where `FB` (`FairBot`) and `DNFB`
(`DoubleNegFairBot`) have classically identical specs (`doubleNegFairBot_iff_fairBot_of_boolean`)
and still mutually cooperate with each other:

1. Against `MidBot`, `DNFB` **constructively cooperates** (`coop DNFB Mid = ⊤`),
2. Against `MidBot`, `FB` **strictly fails to constructively cooperate** (`coop FB Mid ≠ ⊤`),
   even though `(coop FB Mid)ᶜᶜ = ⊤` (classically cannot fail to cooperate),
3. Downstream provability separates them (`□(coop DNFB Mid) = ⊤ ≠ □(coop FB Mid)`),
4. `MasochistBot` against `MidBot` collapses to `□⊥` even though `MidBot ≠ ⊤`! -/
theorem constructiveArena_separation :
    IsFairBot constructiveCoop .FB ∧
    IsDoubleNegFairBot constructiveCoop .DNFB ∧
    IsMasochistBot constructiveCoop .MB ∧
    constructiveCoop .DNFB .Mid = ⊤ ∧
    constructiveCoop .FB .Mid ≠ ⊤ ∧
    (constructiveCoop .FB .Mid)ᶜᶜ = ⊤ ∧
    □(constructiveCoop .DNFB .Mid) ≠ □(constructiveCoop .FB .Mid) ∧
    constructiveCoop .MB .Mid = □⊥ := by
  refine ⟨constructiveCoop_isFB, constructiveCoop_isDNFB, constructiveCoop_isMB,
    rfl, box_midSeq_ne_top, box_midSeq_dne_eq_top, ?_, rfl⟩
  intro h
  change □(⊤ : NatSeq Sierp) = □(□midSeq) at h
  rw [box_top] at h
  exact box_box_midSeq_ne_top h.symm

/-! ### 3. Parametric Guarded Fixed-Point Separation (`iGL ≠ GL`) -/

/-- For any `c : α`, `x = □c` is the **unique** fixed point of the guarded equation
`x = □(c ⊓ x)` in every `ProvabilityAlgebra α`! -/
theorem box_inf_self_unique_fix {α : Type*} [ProvabilityAlgebra α] (c x : α)
    (hx : x = □(c ⊓ x)) : x = □c := by
  refine le_antisymm ?_ ?_
  · rw [hx, box_inf]
    exact inf_le_left
  · have h1 : □c ≤ □(c ⊓ □c) := by
      rw [box_inf]
      exact le_inf le_rfl (box_box c)
    have h2 : □(□c ⇨ x) ≤ □c ⇨ x := by
      rw [le_himp_iff]
      calc □(□c ⇨ x) ⊓ □c
          = □c ⊓ □(□c ⇨ x) := inf_comm _ _
        _ ≤ □(c ⊓ □c) ⊓ □(□c ⇨ x) := inf_le_inf_right _ h1
        _ = □(c ⊓ □c ⊓ (□c ⇨ x)) := (box_inf _ _).symm
        _ ≤ □(c ⊓ x) := by
            apply box_mono
            rw [inf_assoc]
            exact inf_le_inf_left c (by rw [inf_comm]; exact himp_inf_le)
        _ = x := hx.symm
    exact himp_eq_top_iff.mp (lob_rule h2)

/-- **Parametric Guarded Fixed-Point Separation (`iGL ≠ GL`)**:
Consider the two 1-variable guarded fixed-point equations `x = □((□a)ᶜᶜ ⊓ x)` and
`y = □(□a ⊓ y)`:
1. In **every Boolean `ProvabilityAlgebra` (`GL`)**, their unique fixed points are **equal**
   (`x = y`) for every `a`.
2. In **`NatSeq Sierp` (`iGL`)**, at `a = midSeq`, their unique fixed points are **strictly
   distinct** (`x = ⊤ ≠ □(□midSeq) = y`)! -/
theorem igl_vs_gl_fixedPoint_separation :
    (∀ (α : Type) [ProvabilityAlgebra α], (∀ z : α, z ⊔ zᶜ = ⊤) →
      ∀ (a x y : α), x = □((□a)ᶜᶜ ⊓ x) → y = □(□a ⊓ y) → x = y) ∧
    (∃ (a x y : NatSeq Sierp), x = □((□a)ᶜᶜ ⊓ x) ∧ y = □(□a ⊓ y) ∧ x ≠ y) := by
  constructor
  · intro α _ hcompl a x y hx hy
    rw [box_inf_self_unique_fix _ x hx, box_inf_self_unique_fix _ y hy, compl_compl_eq hcompl]
  · refine ⟨midSeq, ⊤, □(□midSeq), ?_, ?_, ?_⟩
    · rw [box_midSeq_dne_eq_top, inf_top_eq, box_top]
    · rw [box_inf]
      exact (inf_eq_left.mpr (box_box (□midSeq))).symm
    · exact fun h => box_box_midSeq_ne_top h.symm

/-! ### 4. Partition Booleanity Contrast (`Rati.Modal.Partition` vs. `NatSeq Sierp`) -/

/-- **Partition Booleanity Contrast**:
In `NatSeq Sierp`, **no** member of any finite `Partition (NatSeq Sierp) ι` can ever take the
non-Boolean value `Sierp.mid` at any coordinate `n`!
This formally explains why finite-partition decision problems (`Rati.Modal.Decision`) always
live inside the Boolean skeleton, whereas open-ended agent arenas (`Rati.Modal.Agents`) genuinely
witness non-Boolean `iGL` phenomena. -/
theorem sierpSeq_partition_no_mid {ι : Type*} [Fintype ι]
    (P : Partition (NatSeq Sierp) ι) (i : ι) (n : ℕ) :
    (P i).val n ≠ .mid := by
  have hcomp := P.sup_compl_eq_top i
  have hn := congrArg (fun s : NatSeq Sierp => s.val n) hcomp
  intro hmid
  change (P i).val n ⊔ ((P i).val n)ᶜ = Sierp.top at hn
  rw [hmid] at hn
  exact absurd hn (by decide)

end Rati.Modal.ConstructiveAgents
