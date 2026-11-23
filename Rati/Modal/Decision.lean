/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.FixedPoint
import Rati.Modal.Partition

/-!
# Modal Decision Theory & Finite-Action Program Equilibrium

This module formalizes classic modal decision-theory problems and generalizes modal combat
from binary Prisoner's Dilemma to arbitrary finite 2-player normal-form games over any
`ProvabilityAlgebra`.

## Main results

1. **5-and-10 & The Spurious Proof Paradox:**
   * `spurious_proof_takes_five`: A naive counterfactual proof-based agent
     (`act .take5 = □(act .take10 ⇨ util .u0)`) *provably* takes `$5` via a self-fulfilling
     spurious proof (`act .take5 = ⊤`).
   * `guarded_five_ten_takes_ten`: Checking `□(act .take5 ⇨ util .u10)` instead collapses
     to `□⊥`, so in any `StandardModel` the agent takes `$10`.
2. **Modal Newcomb & Transparent Newcomb:**
   * `newcomb_cdt_gets_thousand`: Modal CDT leaves Box B empty (`□⊥`) and gets `$1,000`.
   * `newcomb_udt_gets_million`: Modal UDT provably one-boxes and gets `$1,000,000`.
   * `transparent_newcomb_udt_gets_million`: Even an observation-conditioned UDT agent
     (`act .oneBox = omega true ⊓ □(act .oneBox ⇨ omega true)`) still provably gets `$1,000,000`.
3. **Modal Parfit's Hitchhiker:**
   * `hitchhiker_cdt_stranded` vs. `hitchhiker_udt_rescued` and
     `hitchhiker_obs_udt_rescued`.
4. **General Finite-Action Normal-Form Games & Modal Folk Theorem:**
   * `IsTargetBot`: Finite-action generalization of `FairBot` targeting any profile `(a*, b*)`
     with fallback/punishment action `a₀`.
   * `targetBot_vs_targetBot`: Any target profile `(a*, b*)` in any finite 2-player game is
     provably achieved by two `TargetBot`s.
   * `targetBot_punishes_deviator`: Against any static opponent playing `b ≠ b*`, `TargetBot`
     reduces to `□⊥` on `a*` and executes its punishment action `a₀` in any `StandardModel`.
-/

namespace Rati.Modal.Decision

open ProvabilityAlgebra
open scoped Provability

variable {α : Type*} [ProvabilityAlgebra α]

/-! ### 1. The 5-and-10 Problem & Spurious Proofs -/

/-- Actions in the 5-and-10 problem. -/
inductive Action510
  | take5
  | take10
deriving DecidableEq, Repr

instance : Fintype Action510 where
  elems := {.take5, .take10}
  complete a := by cases a <;> simp

/-- Possible utility outcomes in the 5-and-10 problem (including the impossible `$0` outcome). -/
inductive Util510
  | u0
  | u5
  | u10
deriving DecidableEq, Repr

instance : Fintype Util510 where
  elems := {.u0, .u5, .u10}
  complete u := by cases u <;> simp

/-- True payoff function of the 5-and-10 environment. -/
def payoff510 : Action510 → Util510
  | .take5 => .u5
  | .take10 => .u10

/-- **5-and-10 Spurious Proof Paradox**: If an agent takes `$5` whenever it can prove that taking
`$10` yields `$0`, then Löb's theorem forces a self-fulfilling spurious proof: the agent provably
takes `$5` (`act .take5 = ⊤`, `act .take10 = ⊥`). -/
theorem spurious_proof_takes_five (act : Partition α Action510)
    (hagent : act .take5 = □(act .take10 ⇨ (act.map payoff510) .u0)) :
    act .take5 = ⊤ ∧ act .take10 = ⊥ := by
  have hcompl : (act .take10)ᶜ = act .take5 :=
    act.compl_eq_of_two (by decide) (fun a => by cases a <;> simp)
  have hdisj : act .take10 ⊓ (act.map payoff510) .u0 = ⊥ :=
    act.inf_map_eq_bot_of_ne payoff510 (by decide)
  have hhimp : act .take10 ⇨ (act.map payoff510) .u0 = act .take5 := by
    refine le_antisymm ?_ ?_
    · rw [← hcompl, ← himp_bot, le_himp_iff]
      calc
        (act .take10 ⇨ (act.map payoff510) .u0) ⊓ act .take10
            ≤ (act.map payoff510) .u0 ⊓ act .take10 :=
              le_inf himp_inf_le inf_le_right
        _ = act .take10 ⊓ (act.map payoff510) .u0 := inf_comm _ _
        _ = ⊥ := hdisj
    · rw [le_himp_iff, act.disjoint (by decide)]
      exact bot_le
  have h5 : act .take5 = ⊤ := by
    apply lob_rule
    rw [hhimp] at hagent
    exact hagent.symm.le
  exact ⟨h5, act.eq_bot_of_eq_top h5 (by decide)⟩

/-- **Guarded 5-and-10**: By contrast, an agent that takes `$5` iff it proves taking `$5` yields
`$10` reduces to `act .take5 = □⊥`, so in any nontrivial `StandardModel` it takes `$10`. -/
theorem guarded_five_ten_box_bot (act : Partition α Action510)
    (hagent : act .take5 = □(act .take5 ⇨ (act.map payoff510) .u10)) :
    act .take5 = □⊥ := by
  have hdisj : act .take5 ⊓ (act.map payoff510) .u10 = ⊥ :=
    act.inf_map_eq_bot_of_ne payoff510 (by decide)
  have hhimp : act .take5 ⇨ (act.map payoff510) .u10 = (act .take5)ᶜ := by
    refine le_antisymm ?_ ?_
    · rw [← himp_bot, le_himp_iff]
      calc
        (act .take5 ⇨ (act.map payoff510) .u10) ⊓ act .take5
            ≤ (act.map payoff510) .u10 ⊓ act .take5 := le_inf himp_inf_le inf_le_right
        _ = act .take5 ⊓ (act.map payoff510) .u10 := inf_comm _ _
        _ = ⊥ := hdisj
    · rw [le_himp_iff, compl_inf_eq_bot]
      exact bot_le
  have hfix : act .take5 = □(act .take5)ᶜ := by
    rw [hhimp] at hagent
    exact hagent
  have h := eq_box_top_of_eq_box_comp nonExpansive_compl hfix
  simpa using h

theorem guarded_five_ten_takes_ten [Nontrivial α] (M : StandardModel α)
    (act : Partition α Action510)
    (hagent : act .take5 = □(act .take5 ⇨ (act.map payoff510) .u10)) :
    M.eval (act .take10) ∧ M.eval ((act.map payoff510) .u10) := by
  have h5 : ¬ M.eval (act .take5) := by
    rw [guarded_five_ten_box_bot act hagent]
    exact M.not_eval_box_bot
  have h10 : M.eval (act .take10) := by
    have hcompl : (act .take5)ᶜ = act .take10 :=
      act.compl_eq_of_two (by decide) (fun a => by cases a <;> simp)
    rw [← hcompl]
    exact (M.eval_compl _).mpr h5
  exact ⟨h10, M.eval_map_of_eval payoff510 h10⟩

/-! ### 2. Modal Newcomb & Transparent Newcomb -/

/-- Actions in Newcomb's problem. -/
inductive NewcombAction
  | oneBox
  | twoBox
deriving DecidableEq, Repr

instance : Fintype NewcombAction where
  elems := {.oneBox, .twoBox}
  complete a := by cases a <;> simp

/-- Payoff outcomes in Newcomb's problem. -/
inductive NewcombOutcome
  | u0
  | u1000
  | u1000000
  | u1001000
deriving DecidableEq, Repr

instance : Fintype NewcombOutcome where
  elems := {.u0, .u1000, .u1000000, .u1001000}
  complete u := by cases u <;> simp

/-- Newcomb payoff table given agent action and whether Box B is full (`true`). -/
def newcombPayoff : NewcombAction → Bool → NewcombOutcome
  | .oneBox, true => .u1000000
  | .oneBox, false => .u0
  | .twoBox, true => .u1001000
  | .twoBox, false => .u1000

/-- Outcome partition of Newcomb's problem from action and Omega prediction partitions. -/
def newcombUtil (act : Partition α NewcombAction) (omega : Partition α Bool) :
    Partition α NewcombOutcome :=
  (act.prod omega).map (Function.uncurry newcombPayoff)

/-- **Modal CDT on Newcomb**: An agent that always two-boxes (`act .twoBox = ⊤`) causes Modal
Omega (`omega true = □(act .oneBox)`) to leave Box B empty (`□⊥`), yielding `$1,000` in any
standard model. -/
theorem newcomb_cdt_gets_thousand [Nontrivial α] (M : StandardModel α)
    (act : Partition α NewcombAction) (omega : Partition α Bool)
    (homega : omega true = □(act .oneBox)) (hcdt : act .twoBox = ⊤) :
    omega true = □⊥ ∧ M.eval (newcombUtil act omega .u1000) := by
  have hone : act .oneBox = ⊥ := act.eq_bot_of_eq_top hcdt (by decide)
  have hbox : omega true = □⊥ := by rw [homega, hone]
  have hfalse : M.eval (omega false) := by
    have hcompl : (omega true)ᶜ = omega false :=
      omega.compl_eq_of_two (by decide) (fun b => by cases b <;> simp)
    rw [← hcompl, hbox]
    exact (M.eval_compl _).mpr M.not_eval_box_bot
  have hprod : M.eval ((act.prod omega) (.twoBox, false)) :=
    M.eval_prod_of_eval (M.sound hcdt) hfalse
  exact ⟨hbox, M.eval_map_of_eval (Function.uncurry newcombPayoff) hprod⟩

/-- **Modal UDT on Newcomb**: An agent with `act .oneBox = □(act .oneBox ⇨ omega true)` facing
Modal Omega (`omega true = □(act .oneBox)`) provably one-boxes and receives `$1,000,000`. -/
theorem newcomb_udt_gets_million (act : Partition α NewcombAction) (omega : Partition α Bool)
    (homega : omega true = □(act .oneBox))
    (hudt : act .oneBox = □(act .oneBox ⇨ omega true)) :
    act .oneBox = ⊤ ∧ omega true = ⊤ ∧ newcombUtil act omega .u1000000 = ⊤ := by
  have hred : act .oneBox = □(omega true) := by
    have h := eq_box_top_of_eq_box_comp (nonExpansive_himp_const (omega true)) hudt
    simpa using h
  have hlob : □(act .oneBox ⊓ omega true) ≤ act .oneBox ⊓ omega true := by
    rw [box_inf, ← homega, ← hred]
    exact (inf_comm _ _).le
  have ⟨h1, h2⟩ := inf_eq_top_iff.mp (lob_rule hlob)
  have hout : newcombUtil act omega .u1000000 = ⊤ :=
    (act.prod omega).map_eq_top_of_eq_top (Function.uncurry newcombPayoff)
      (Partition.prod_eq_top h1 h2)
  exact ⟨h1, h2, hout⟩

/-- **Transparent Newcomb**: Even an agent that inspects Box B and only one-boxes if Box B is
full *and* provably caused by one-boxing (`act .oneBox = omega true ⊓ □(act .oneBox ⇨ omega true)`)
still provably one-boxes and gets `$1,000,000` against Modal Omega. -/
theorem transparent_newcomb_udt_gets_million (act : Partition α NewcombAction)
    (omega : Partition α Bool) (homega : omega true = □(act .oneBox))
    (htrans : act .oneBox = omega true ⊓ □(act .oneBox ⇨ omega true)) :
    act .oneBox = ⊤ ∧ omega true = ⊤ ∧ newcombUtil act omega .u1000000 = ⊤ := by
  have hle : □(act .oneBox) ≤ □(act .oneBox ⇨ omega true) := by
    rw [homega]
    calc
      □(act .oneBox) ≤ □(□(act .oneBox)) := box_box _
      _ ≤ □(act .oneBox ⇨ □(act .oneBox)) := box_mono (le_himp_iff.mpr inf_le_left)
  have hlob : □(act .oneBox) ≤ act .oneBox :=
    (le_inf homega.symm.le hle).trans htrans.symm.le
  have h1 : act .oneBox = ⊤ := lob_rule hlob
  have h2 : omega true = ⊤ := by rw [homega, h1, box_top]
  have hout : newcombUtil act omega .u1000000 = ⊤ :=
    (act.prod omega).map_eq_top_of_eq_top (Function.uncurry newcombPayoff)
      (Partition.prod_eq_top h1 h2)
  exact ⟨h1, h2, hout⟩

/-! ### 3. Modal Parfit's Hitchhiker -/

/-- Actions in Parfit's Hitchhiker. -/
inductive HitchhikerAction
  | pay
  | stiff
deriving DecidableEq, Repr

instance : Fintype HitchhikerAction where
  elems := {.pay, .stiff}
  complete a := by cases a <;> simp

/-- Outcomes in Parfit's Hitchhiker. -/
inductive HitchhikerOutcome
  | stranded0
  | rescuedPaid900
  | rescuedStiffed1000
deriving DecidableEq, Repr

instance : Fintype HitchhikerOutcome where
  elems := {.stranded0, .rescuedPaid900, .rescuedStiffed1000}
  complete u := by cases u <;> simp

/-- Payoff table for Parfit's Hitchhiker given action and whether the driver rescues (`true`). -/
def hitchhikerPayoff : HitchhikerAction → Bool → HitchhikerOutcome
  | .pay, true => .rescuedPaid900
  | .stiff, true => .rescuedStiffed1000
  | _, false => .stranded0

/-- Outcome partition for Parfit's Hitchhiker. -/
def hitchhikerUtil (act : Partition α HitchhikerAction) (driver : Partition α Bool) :
    Partition α HitchhikerOutcome :=
  (act.prod driver).map (Function.uncurry hitchhikerPayoff)

/-- **Modal CDT on Parfit's Hitchhiker**: Stiffing in town (`act .stiff = ⊤`) causes the Modal
Driver (`driver true = □(act .pay)`) to leave the agent stranded (`stranded0`). -/
theorem hitchhiker_cdt_stranded [Nontrivial α] (M : StandardModel α)
    (act : Partition α HitchhikerAction) (driver : Partition α Bool)
    (hdriver : driver true = □(act .pay)) (hcdt : act .stiff = ⊤) :
    driver true = □⊥ ∧ M.eval (hitchhikerUtil act driver .stranded0) := by
  have hpay : act .pay = ⊥ := act.eq_bot_of_eq_top hcdt (by decide)
  have hbox : driver true = □⊥ := by rw [hdriver, hpay]
  have hfalse : M.eval (driver false) := by
    have hcompl : (driver true)ᶜ = driver false :=
      driver.compl_eq_of_two (by decide) (fun b => by cases b <;> simp)
    rw [← hcompl, hbox]
    exact (M.eval_compl _).mpr M.not_eval_box_bot
  have hprod : M.eval ((act.prod driver) (.stiff, false)) :=
    M.eval_prod_of_eval (M.sound hcdt) hfalse
  exact ⟨hbox, M.eval_map_of_eval (Function.uncurry hitchhikerPayoff) hprod⟩

/-- **Modal UDT on Parfit's Hitchhiker**: An updateless modal agent provably gets rescued and
pays (`rescuedPaid900`). -/
theorem hitchhiker_udt_rescued (act : Partition α HitchhikerAction) (driver : Partition α Bool)
    (hdriver : driver true = □(act .pay))
    (hudt : act .pay = □(act .pay ⇨ driver true)) :
    act .pay = ⊤ ∧ driver true = ⊤ ∧ hitchhikerUtil act driver .rescuedPaid900 = ⊤ := by
  have hred : act .pay = □(driver true) := by
    have h := eq_box_top_of_eq_box_comp (nonExpansive_himp_const (driver true)) hudt
    simpa using h
  have hlob : □(act .pay ⊓ driver true) ≤ act .pay ⊓ driver true := by
    rw [box_inf, ← hdriver, ← hred]
    exact (inf_comm _ _).le
  have ⟨h1, h2⟩ := inf_eq_top_iff.mp (lob_rule hlob)
  have hout : hitchhikerUtil act driver .rescuedPaid900 = ⊤ :=
    (act.prod driver).map_eq_top_of_eq_top (Function.uncurry hitchhikerPayoff)
      (Partition.prod_eq_top h1 h2)
  exact ⟨h1, h2, hout⟩

/-! ### 4. Finite-Action Normal-Form Games & Modal Folk Theorem -/

/-- A 2-player finite normal-form game with arbitrary action and utility types. -/
structure NormalFormGame (Act₁ Act₂ U₁ U₂ : Type*) [Fintype Act₁] [Fintype Act₂]
    [Fintype U₁] [Fintype U₂] where
  /-- Player 1's payoff function. -/
  payoff₁ : Act₁ → Act₂ → U₁
  /-- Player 2's payoff function. -/
  payoff₂ : Act₁ → Act₂ → U₂

namespace NormalFormGame

variable {Act₁ Act₂ U₁ U₂ : Type*} [Fintype Act₁] [Fintype Act₂] [Fintype U₁] [Fintype U₂]

/-- Player 1's utility partition induced by action partitions `A₁` and `A₂`. -/
def outcome₁ [DecidableEq U₁] (G : NormalFormGame Act₁ Act₂ U₁ U₂)
    (A₁ : Partition α Act₁) (A₂ : Partition α Act₂) : Partition α U₁ :=
  (A₁.prod A₂).map (Function.uncurry G.payoff₁)

/-- Player 2's utility partition induced by action partitions `A₁` and `A₂`. -/
def outcome₂ [DecidableEq U₂] (G : NormalFormGame Act₁ Act₂ U₁ U₂)
    (A₁ : Partition α Act₁) (A₂ : Partition α Act₂) : Partition α U₂ :=
  (A₁.prod A₂).map (Function.uncurry G.payoff₂)

end NormalFormGame

/-- **Finite-Action TargetBot**: Generalization of `FairBot` to an arbitrary finite action space.
The agent plays target action `aStar` iff it proves that playing `aStar` implies the opponent
plays `bStar`; otherwise it plays fallback/punishment action `aFallback`. -/
structure IsTargetBot {Act₁ Act₂ : Type*} [Fintype Act₁] [Fintype Act₂]
    (A₁ : Partition α Act₁) (A₂ : Partition α Act₂)
    (aStar aFallback : Act₁) (bStar : Act₂) : Prop where
  ne_fallback : aStar ≠ aFallback
  target_eq : A₁ aStar = □(A₁ aStar ⇨ A₂ bStar)
  fallback_eq : A₁ aFallback = (A₁ aStar)ᶜ
  other_eq_bot : ∀ a, a ≠ aStar → a ≠ aFallback → A₁ a = ⊥

/-- Any `TargetBot`'s target proposition reduces to `□(A₂ bStar)`. -/
theorem targetBot_eq_box_opp {Act₁ Act₂ : Type*} [Fintype Act₁] [Fintype Act₂]
    {A₁ : Partition α Act₁} {A₂ : Partition α Act₂}
    {aStar aFallback : Act₁} {bStar : Act₂}
    (h : IsTargetBot A₁ A₂ aStar aFallback bStar) :
    A₁ aStar = □(A₂ bStar) := by
  have hred := eq_box_top_of_eq_box_comp (nonExpansive_himp_const (A₂ bStar)) h.target_eq
  simpa using hred

/-- **Modal Folk Theorem (Mutual Target Realization)**: In *any* finite 2-player normal-form
game, two `TargetBot`s aiming at any target profile `(aStar, bStar)` provably achieve
`(aStar, bStar)` and its corresponding payoffs. -/
theorem targetBot_vs_targetBot {Act₁ Act₂ U₁ U₂ : Type*}
    [Fintype Act₁] [Fintype Act₂] [Fintype U₁] [Fintype U₂]
    [DecidableEq U₁] [DecidableEq U₂]
    (G : NormalFormGame Act₁ Act₂ U₁ U₂)
    (A₁ : Partition α Act₁) (A₂ : Partition α Act₂)
    {aStar aFallback : Act₁} {bStar bFallback : Act₂}
    (h₁ : IsTargetBot A₁ A₂ aStar aFallback bStar)
    (h₂ : IsTargetBot A₂ A₁ bStar bFallback aStar) :
    A₁ aStar = ⊤ ∧ A₂ bStar = ⊤ ∧
      G.outcome₁ A₁ A₂ (G.payoff₁ aStar bStar) = ⊤ ∧
      G.outcome₂ A₁ A₂ (G.payoff₂ aStar bStar) = ⊤ := by
  have hA₁ : A₁ aStar = □(A₂ bStar) := targetBot_eq_box_opp h₁
  have hA₂ : A₂ bStar = □(A₁ aStar) := targetBot_eq_box_opp h₂
  have hlob : □(A₁ aStar ⊓ A₂ bStar) ≤ A₁ aStar ⊓ A₂ bStar := by
    rw [box_inf, ← hA₁, ← hA₂]
    exact (inf_comm _ _).le
  have ⟨h1, h2⟩ := inf_eq_top_iff.mp (lob_rule hlob)
  have hprod : (A₁.prod A₂) (aStar, bStar) = ⊤ := Partition.prod_eq_top h1 h2
  exact ⟨h1, h2,
    (A₁.prod A₂).map_eq_top_of_eq_top (Function.uncurry G.payoff₁) hprod,
    (A₁.prod A₂).map_eq_top_of_eq_top (Function.uncurry G.payoff₂) hprod⟩

/-- **Punishment of Static Deviations**: If Player 2 unconditionally plays any action `b ≠ bStar`,
then Player 1's `TargetBot` sets `A₁ aStar = □⊥` and executes its fallback/punishment action
`aFallback` in any nontrivial `StandardModel`. -/
theorem targetBot_punishes_deviator [Nontrivial α] (M : StandardModel α)
    {Act₁ Act₂ U₁ U₂ : Type*} [Fintype Act₁] [Fintype Act₂] [Fintype U₁] [Fintype U₂]
    [DecidableEq U₂]
    (G : NormalFormGame Act₁ Act₂ U₁ U₂)
    (A₁ : Partition α Act₁) (A₂ : Partition α Act₂)
    {aStar aFallback : Act₁} {bStar bDev : Act₂}
    (h₁ : IsTargetBot A₁ A₂ aStar aFallback bStar)
    (hdev : A₂ bDev = ⊤) (hne : bDev ≠ bStar) :
    A₁ aStar = □⊥ ∧ M.eval (A₁ aFallback) ∧
      M.eval (G.outcome₂ A₁ A₂ (G.payoff₂ aFallback bDev)) := by
  have hbStar : A₂ bStar = ⊥ := A₂.eq_bot_of_eq_top hdev hne.symm
  have haStar : A₁ aStar = □⊥ := by rw [targetBot_eq_box_opp h₁, hbStar]
  have hfall : M.eval (A₁ aFallback) := by
    rw [h₁.fallback_eq, haStar]
    exact (M.eval_compl _).mpr M.not_eval_box_bot
  have hprod : M.eval ((A₁.prod A₂) (aFallback, bDev)) :=
    M.eval_prod_of_eval hfall (M.sound hdev)
  exact ⟨haStar, hfall, M.eval_map_of_eval (Function.uncurry G.payoff₂) hprod⟩

end Rati.Modal.Decision
