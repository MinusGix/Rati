/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameView

/-!
# Access to current prices

All traders here are causal. Under the additional requirement
of locality, each day's order must be determined by finitely many
exact price observations at each history. The number can depend
on the observed prices.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

abbrev Strategy (Φ : Type*) := Market Φ ℚ → Trader Φ ℚ

variable {z u : Strategy Φ} {mode : View Φ} {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

def Local (z : Strategy Φ) :=
  ∀ n, Reads fun x : ℕ × Φ → ℚ => z (Function.curry x) n

/-- Finite reading controls dependence on the whole history.
The cash condition concerns only the response to today's row. -/
structure Legal (mode : View Φ) (z : Strategy Φ) : Prop where
  causal : IsCausal z
  reads : mode.finite → Local z
  control : Controlled mode z

def Delayed (n : ℕ) (z : Strategy Φ) := ∀ P i, i < n → z P i = 0

def Funded (W : WorldStream World) (eval : World → Φ → ℚ) (z : Strategy Φ) :=
  ∀ P n, ∀ w ∈ W.atDay n, -1 ≤ worldProfit P eval (z P) w n

def Defeats (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (z : Strategy Φ) :=
  ∀ P, Panel.Fits D P → UnboundedAboveStream W eval P (z P)

def Answers (mode : View Φ) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  ∀ z, Legal mode z → Funded W eval z →
    ∃ P, Panel.Fits D P ∧ ¬ ExploitsStream W eval P (z P)

theorem Answers.reject (ok : Answers mode W eval D)
    (legal : Legal mode z) (fund : Funded W eval z) (high : Defeats W eval D z) : False := by
  obtain ⟨P, fit, safe⟩ := ok z legal fund
  exact safe ⟨⟨1, fund P⟩, high P fit⟩

theorem Causal.answers (ok : Causal W eval D) : Answers mode W eval D := by
  intro z legal _
  obtain ⟨P, fit, safe⟩ := ok (fun _ => z) (fun _ => legal.causal)
  exact ⟨P, fit, protects_iff.mp safe 0⟩

theorem feature_reads (x : ExpressibleFeature Φ ℚ) :
    Reads fun p : ℕ × Φ → ℚ => x.eval (Function.curry p) := by
  induction x with
  | const c => exact Reads.const c
  | price d i => exact Reads.get (d, i)
  | add _ _ s t => exact (s.pair t).map fun z => z.1 + z.2
  | mul _ _ s t => exact (s.pair t).map fun z => z.1 * z.2
  | max _ _ s t => exact (s.pair t).map fun z => max z.1 z.2
  | safeInv _ s => exact s.map fun z => 1 / max 1 z

theorem day_reads (d : DayStrategy Φ ℚ) :
    Reads fun p : ℕ × Φ → ℚ => d.toPortfolio (Function.curry p) := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => exact Reads.const 0
  | cons x xs ih =>
    exact ((feature_reads x.2).pair ih).map fun z => Finsupp.single x.1 z.1 + z.2

theorem expression (s : ExprStrategy Φ ℚ) : Legal mode s.toTrader :=
  ⟨s.isCausal, fun _ n => day_reads (s.day n),
    fun n H _ _ lim => lim.2.order H n (s.day n)⟩

theorem Answers.individual (ok : Answers mode W eval D) : Panel.Individual W eval D :=
  fun s fund => ok _ (expression s) fund

theorem Legal.zero : Legal mode (fun _ _ => (0 : Portfolio Φ ℚ)) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => Reads.const _, fun _ _ _ _ _ => .zero⟩

theorem Legal.add (left : Legal mode z) (right : Legal mode u) :
    Legal mode (fun P n => z P n + u P n) :=
  ⟨fun P Q n eq => congrArg₂ (· + ·) (left.causal P Q n eq) (right.causal P Q n eq),
    fun h n => ((left.reads h n).pair (right.reads h n)).map fun t => t.1 + t.2,
    fun n H p v lim => (left.control n H p v lim).add (right.control n H p v lim)⟩

theorem Legal.mul (ok : Legal mode z) (d : ℚ) :
    Legal mode (fun P n => d • z P n) :=
  ⟨fun P Q n eq => congrArg (d • ·) (ok.causal P Q n eq),
    fun h n => (ok.reads h n).map (d • ·),
    fun n H p v lim => (ok.control n H p v lim).mul d⟩

/-- Follow a strategy picked from the current price. Every branch
remains idle before that date, even on histories outside the menu. -/
theorem branch {I : Type*} {pick : (Φ → ℚ) → I} {plan : I → Strategy Φ}
    (read : Chooses mode pick) (ok : ∀ k, Legal mode (plan k))
    (off : ∀ k, Delayed n (plan k)) :
    Legal mode (fun P => plan (pick (P n)) P) ∧
      Delayed n (fun P => plan (pick (P n)) P) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun P i hi => off _ P i hi⟩
  · intro P Q i agree
    rcases lt_or_ge i n with early | late
    · exact (off _ P i early).trans (off _ Q i early).symm
    dsimp only
    rw [agree n late]
    exact (ok _).causal P Q i agree
  · intro h i
    exact ((read.1 h).comp (u := fun x : ℕ × Φ → ℚ => Function.curry x n)
      (fun j => Reads.get (n, j))).bind (u := fun k x => plan k (Function.curry x) i)
      (fun k => (ok k).reads h i)
  intro i H p v lim
  apply CloseCost.select (pick := fun r => pick (Function.update H i r n))
    (plan := fun k r => plan k (Function.update H i r) i) _ (fun k => (ok k).control i H p v lim)
  by_cases eq : n = i
  · simpa only [eq, Function.update_self] using read.2 p v lim
  exact ⟨pick (H n), Filter.Eventually.of_forall fun r => by rw [Function.update_of_ne eq]⟩

end Game

end Rati.LogicalInduction.Compact
