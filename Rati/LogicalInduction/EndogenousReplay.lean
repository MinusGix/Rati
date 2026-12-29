/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveBounds

/-!
# Replaying the checked adaptive market on endogenous evidence

The projection tables available on date `n` may depend on prices strictly
before `n`. This is enough to determine the entire checked market uniquely
by finite recursion. Even the number of failed fallback attempts agrees with
the run on the completed evidence stream. The replay proof covers every
past projection used to check the budget of each active trader.
-/

namespace Rati.LogicalInduction.Endogenous

open Existence Adaptive

variable {Φ World : Type*} {eval : World → Φ → ℚ}

/-- Agreement on every finite table through and including a given date. -/
def SameTables {U V : WorldStream World} (u : FiniteProjectionStream U eval)
    (v : FiniteProjectionStream V eval) (n : ℕ) : Prop :=
  ∀ m ≤ n, ∀ S, u.proj m S = v.proj m S

namespace SameTables

open Proposer

variable [DecidableEq Φ] {U V : WorldStream World} {u : FiniteProjectionStream U eval}
  {v : FiniteProjectionStream V eval} {n : ℕ}

theorem damping_eq (same : SameTables u v n) (T : ExprStrategy Φ ℚ) (k : ℕ)
    (b : ℚ) (hist : Market Φ ℚ) (q : Φ → ℚ) :
    damping u T k b hist n q = damping v T k b hist n q := by
  let S := strategySupportUpTo T n
  have old : (∃ m < n, ∃ z ∈ u.proj m S, evalWorldProfit T k hist z m ≤ -b) ↔
      (∃ m < n, ∃ z ∈ v.proj m S, evalWorldProfit T k hist z m ≤ -b) := by
    refine exists_congr fun m => and_congr_right fun hm => ?_
    rw [same m hm.le]
  unfold S at old
  rw [Proposer.damping_eq, Proposer.damping_eq]
  simp only [budgeterScale, violatedBefore, old, same n le_rfl]
  congr 1

theorem passes_eq (same : SameTables u v n) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (q : Φ → ℚ) :
    passes u enum hist n q = passes v enum hist n q := by
  apply Bool.eq_iff_iff.mpr
  simp only [passes, decide_eq_true_eq, preparedProfit_eq, firmProfit, same.damping_eq,
    same n le_rfl]

variable [Encodable Φ]
  (hu : ∀ w ∈ U.atDay 0, ∀ x, 0 ≤ eval w x ∧ eval w x ≤ 1)
  (hv : ∀ w ∈ V.atDay 0, ∀ x, 0 ≤ eval w x ∧ eval w x ≤ 1)
  (enum : ℕ → ExprStrategy Φ ℚ) (hist : Market Φ ℚ)
  (hh : ∀ d x, 0 ≤ hist d x ∧ hist d x ≤ 1) (base : Φ → ℚ)

theorem attempts_eq (same : SameTables u v n) :
    attempts u hu enum hist hh n base = attempts v hv enum hist hh n base := by
  apply Nat.find_congr'
  intro i
  rw [same.passes_eq]

theorem select_eq (same : SameTables u v n) :
    select u hu enum hist hh n base = select v hv enum hist hh n base := by
  simp only [select, same.attempts_eq hu hv]

end SameTables

/-- The only feedback dependency of the market maker is the sequence of
exact finite tables. The proposer and policies may of course use past prices. -/
structure Feedback (eval : World → Φ → ℚ) where
  worlds : Market Φ ℚ → WorldStream World
  tables : ∀ P, FiniteProjectionStream (worlds P) eval
  unit : ∀ P, ∀ w ∈ (worlds P).atDay 0, ∀ x, 0 ≤ eval w x ∧ eval w x ≤ 1
  past : ∀ P Q n, (∀ d < n, P d = Q d) → ∀ S, (tables P).proj n S = (tables Q).proj n S

namespace Feedback

variable (D : Feedback eval) {P Q : Market Φ ℚ}

theorem replay {n : ℕ} (h : ∀ d < n, P d = Q d) :
    SameTables (D.tables P) (D.tables Q) n :=
  fun m hm => D.past P Q m (fun d hd => h d (hd.trans_le hm))

variable [DecidableEq Φ] [Encodable Φ] (enum : ℕ → Policy Φ)
  (propose : ℕ → Market Φ ℚ → Φ → ℚ)

/-- Construct each day's stream from the supplied history. The future
coordinates of an actual history are padded with zero. -/
def rule : Rule Φ := fun n h => checked (D.tables h.val) (D.unit h.val) enum propose n h

/-- Keep the selected trial index as data. A closure returning a quote can
otherwise rerun the entire search on every later lookup of a past price. -/
structure Row (Φ : Type*) where
  index : ℕ
  active : Finset Φ
  base : Φ → ℚ

@[noinline] def chooseRow (n : ℕ) (h : History Φ) : Row Φ :=
  let e := freeze enum h.val
  let v := propose n h.val
  ⟨Proposer.attempts (D.tables h.val) (D.unit h.val) e h.val h.property n v,
    tradingFirmClaims e n, v⟩

def Row.quote (r : Row Φ) : Proposer.Quote Φ :=
  let v := Proposer.trial r.base r.index
  ⟨fun x => if x ∈ r.active then v.val x else (Proposer.clip r.base).val x,
    fun x => by
      dsimp only
      split
      · exact v.property x
      · exact (Proposer.clip r.base).property x⟩

theorem quote_eq (n : ℕ) (h : History Φ) :
    (D.chooseRow enum propose n h).quote = D.rule enum propose n h := rfl

@[noinline] private def append (h : History Φ) (n : ℕ) (r : Row Φ) : History Φ :=
  ⟨fun i => if i = n then r.quote.val else h.val i, fun i x => by
    dsimp only
    split
    · exact r.quote.property x
    · exact h.property i x⟩

/-- One pass through the dates, retaining the earlier selected trials. -/
def archive : ℕ → History Φ
  | 0 => ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  | n+1 =>
    let h := archive n
    append h n (D.chooseRow enum propose n h)

theorem archive_eq (n : ℕ) :
    D.archive enum propose n = Rule.history (D.rule enum propose) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [archive, ih, Rule.history]; rfl

def run : Market Φ ℚ := fun n => (D.archive enum propose (n+1)).val n

theorem run_eq : D.run enum propose = Rule.market (D.rule enum propose) := by
  funext n
  rw [run, D.archive_eq]
  rfl

/-- The ordinary adaptive market computed on the evidence induced by `P`. -/
def response (P : Market Φ ℚ) : Market Φ ℚ :=
  market (D.tables P) (D.unit P) enum propose

/-- Recomputing every past table from the completed run gives the exact
tables used by the recursive implementation, including at the current date. -/
theorem tables_run (n : ℕ) :
    SameTables (D.tables (D.archive enum propose n).val)
      (D.tables (D.run enum propose)) n := by
  rw [D.archive_eq, D.run_eq]
  exact D.replay (Rule.past _ n)

theorem rule_eq (n : ℕ) (h : History Φ) (past : ∀ d < n, P d = Q d) :
    checked (D.tables P) (D.unit P) enum propose n h =
      checked (D.tables Q) (D.unit Q) enum propose n h :=
  (D.replay past).select_eq _ _ _ _ _ _

omit [DecidableEq Φ] [Encodable Φ] in
private theorem agreement (f g : Rule Φ)
    (h : ∀ n (u : History Φ), (∀ d < n, u.val d = Rule.market f d) → f n u = g n u) :
    Rule.market f = Rule.market g := by
  have same (n : ℕ) : Rule.history f n = Rule.history g n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      apply Subtype.ext
      simp only [Rule.history, ← ih, h n _ (Rule.past f n)]
  funext n
  unfold Rule.market
  rw [same (n+1)]

/-- The self-consistency equation has a unique solution for this checked
maker, proposer and policy enumeration. The market itself is computable
whenever the tables, codes, policies and proposal are. -/
theorem fixed_iff (P : Market Φ ℚ) :
    D.response enum propose P = P ↔ D.run enum propose = P := by
  rw [D.run_eq]
  let f := checked (D.tables P) (D.unit P) enum propose
  let g := D.rule enum propose
  change Rule.market f = P ↔ Rule.market g = P
  constructor
  · intro h
    have same : Rule.market f = Rule.market g := by
      apply agreement
      intro n u past
      rw [h] at past
      exact D.rule_eq enum propose n u (fun d hd => (past d hd).symm)
    exact same.symm.trans h
  · intro h
    have same : Rule.market g = Rule.market f := by
      apply agreement
      intro n u past
      rw [h] at past
      exact D.rule_eq enum propose n u past
    exact same.symm.trans h

theorem fixed : D.response enum propose (D.run enum propose) = D.run enum propose :=
  (D.fixed_iff enum propose _).mpr rfl

theorem prices (d : ℕ) (x : Φ) :
    0 ≤ D.run enum propose d x ∧ D.run enum propose d x ≤ 1 :=
  (D.archive enum propose (d+1)).property d x

/-- Every prefix passes the actual adaptive checks against the final stream. -/
theorem checked_run (N : ℕ) :
    CheckedThrough (D.tables (D.run enum propose)) enum (D.run enum propose) N := by
  have eq := D.fixed enum propose
  have h := market_checked (D.tables (D.run enum propose)) (D.unit _) enum propose N
  change CheckedThrough _ _ (D.response enum propose (D.run enum propose)) _ at h
  rwa [eq] at h

/-- All registered adaptive policies are protected on the induced stream. -/
theorem run_li :
    let P := D.run enum propose
    IsLogicalInductorStream (D.worlds P) eval (Set.range (fun k => (enum k).toTrader P)) P := by
  have h := market_li (D.tables (D.run enum propose)) (D.unit _) enum propose
  change IsLogicalInductorStream _ _
    (Set.range (fun k => (enum k).toTrader (D.response enum propose (D.run enum propose))))
    (D.response enum propose (D.run enum propose)) at h
  rwa [D.fixed enum propose] at h

end Feedback

end Rati.LogicalInduction.Endogenous
