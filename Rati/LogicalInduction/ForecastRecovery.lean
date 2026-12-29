/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastOdds

/-!
# Recover a globally valid forecast from pathwise solvency

A logical trader need only have a lower bound along the actual stream.
Normalize its funded child values at each node, clipping at zero and one
on other histories. On the visited nodes both branches are reproduced
exactly, including a possible bankruptcy.
-/

namespace Rati.LogicalInduction.Forecast

variable {p f q d : Rule} {x : Path}

/-- A funded account can be negative off the visited path. -/
def account (p q : Rule) (a : ℚ) : Rule := fun w => a + balance p q w

theorem account_snoc (p q : Rule) (a : ℚ) (w : Word) (b : Bool) :
    account p q a (w ++ [b]) = account p q a w + q w * edge (p w) b := by
  simp [account, balance_snoc, add_assoc]

/-- The weighted average of tomorrow's two balances equals today's balance. -/
def FairAt (p d : Rule) (w : Word) : Prop :=
  p w * d (w ++ [true]) + (1-p w) * d (w ++ [false]) = d w

theorem account_fair (p q : Rule) (a : ℚ) (w : Word) : FairAt p (account p q a) w := by
  rw [FairAt, account_snoc, account_snoc]
  simp [edge, bit]
  ring

def clip (z : ℚ) : ℚ := max 0 (min 1 z)

theorem clip_id {z : ℚ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : clip z = z := by
  rw [clip, min_eq_right h1, max_eq_right h0]

/-- A total rational function. If the account is zero the particular
forecast is immaterial. -/
def predict (p d : Rule) : Rule := fun w => clip (p w * d (w ++ [true]) / d w)

theorem predict_proper (p d : Rule) : Proper (predict p d) :=
  fun _ => ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem recover_step (hp : Interior p) {w : Word} (hf : FairAt p d w)
    (hl : ∀ b, 0 ≤ d (w ++ [b])) (b : Bool) :
    d w * (mass (predict p d w) b / mass (p w) b) = d (w ++ [b]) := by
  have ha := (hp w).1
  have hb := sub_pos.mpr (hp w).2
  have ht := mul_nonneg ha.le (hl true)
  have he := mul_nonneg hb.le (hl false)
  unfold FairAt at hf
  rcases lt_or_ge 0 (d w) with h|h
  · have hc : predict p d w = p w * d (w ++ [true]) / d w :=
      clip_id (div_nonneg ht h.le) ((div_le_one h).mpr (by linarith))
    rw [hc]
    cases b
    · simp only [mass, Bool.false_eq_true, ↓reduceIte]
      field_simp
      linarith
    · simp only [mass, ↓reduceIte]
      field_simp
  · have hw : d w = 0 := by linarith
    rw [hw, zero_mul]
    cases b
    · apply mul_left_cancel₀ hb.ne'
      rw [mul_zero]
      linarith
    · apply mul_left_cancel₀ ha.ne'
      rw [mul_zero]
      linarith

structure Backed (p d : Rule) (x : Path) : Prop where
  fair : ∀ n, FairAt p d (past x n)
  solvent : ∀ n b, 0 ≤ d (past x n ++ [b])

theorem Martingale.backed (h : Martingale p d) (x : Path) : Backed p d x :=
  ⟨fun _ => h.fair _, fun _ _ => h.nonneg _⟩

theorem Backed.recover (h : Backed p d x) (hp : Interior p) (n : ℕ) :
    d [] * capital p (predict p d) (past x n) = d (past x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [past_succ, capital_snoc, ← mul_assoc, ih, recover_step hp (h.fair n) (h.solvent n)]

theorem Backed.both (h : Backed p d x) (hp : Interior p) (n : ℕ) (b : Bool) :
    d [] * capital p (predict p d) (past x n ++ [b]) = d (past x n ++ [b]) := by
  rw [capital_snoc, ← mul_assoc, h.recover hp, recover_step hp (h.fair n) (h.solvent n)]

theorem Backed.nonneg (h : Backed p d x) (hp : Interior p) (n : ℕ) : 0 ≤ d (past x n) := by
  rw [← (show _ = d _ from h.fair n)]
  exact add_nonneg (mul_nonneg (hp _).1.le (h.solvent _ _))
    (mul_nonneg (sub_nonneg.mpr (hp _).2.le) (h.solvent _ _))

theorem recover_wager {P : Market ℕ ℚ} (hq : Quotes x P p) (hp : Interior p)
    (he : ExploitsStream (live x) payoff P (wager x q)) :
    ∃ a : ℚ, 0 < a ∧ Peaks (capital p (predict p (account p q a))) x := by
  obtain ⟨⟨B, low⟩, high⟩ := he
  let a := |B| + 1
  have ha : 0 < a := by unfold a; positivity
  have h : Backed p (account p q a) x := by
    refine ⟨fun _ => account_fair .., fun n b => ?_⟩
    obtain ⟨w, hw, e⟩ := possible x n b
    have l := low n w hw
    rw [wager_mark hq _ hw, e] at l
    unfold account a
    linarith [le_abs_self B]
  refine ⟨a, ha, fun M => ?_⟩
  obtain ⟨n, w, hw, hm⟩ := high (a*M-a)
  rw [wager_mark hq _ hw] at hm
  refine ⟨n, w n, lt_of_mul_lt_mul_left ?_ ha.le⟩
  have e := h.both hp n (w n)
  simp only [account, balance_nil, add_zero] at e
  rw [e]
  linarith

/-- Success on settled outcomes alone. -/
def Wins (d : Rule) (x : Path) : Prop := ∀ M : ℚ, ∃ n, M < d (past x n)

theorem Wins.peaks (h : Wins d x) : Peaks d x := by
  intro M
  obtain ⟨n, hn⟩ := h (max M (d []))
  rcases n with _|n
  · exact False.elim (not_lt.mpr (le_max_right _ _) hn)
  · rw [past_succ] at hn
    exact ⟨n, x n, lt_of_le_of_lt (le_max_left ..) hn⟩

theorem Martingale.peaks_iff (h : Martingale p d) {δ : ℚ} (hδ : 0 < δ)
    (gap : ∀ n b, δ ≤ mass (p (past x n)) b) :
    Peaks d x ↔ Wins d x := by
  refine ⟨fun hu M => ?_, Wins.peaks⟩
  obtain ⟨n, b, hm⟩ := hu (M/δ)
  refine ⟨n, lt_of_lt_of_le ((div_lt_iff₀ hδ).mp hm) ?_⟩
  rw [mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (gap n b) (h.nonneg _))
  have r (c : Bool) := mul_nonneg ((hδ.trans_le (gap n c)).le) (h.nonneg (past x n ++ [c]))
  rw [← h.fair (past x n)]
  cases b
  · exact le_add_of_nonneg_left (r true)
  · exact le_add_of_nonneg_right (r false)

theorem Martingale.wins_predict (h : Martingale p d) (hp : Interior p) (hu : Wins d x) :
    Wins (capital p (predict p d)) x := by
  intro M
  obtain ⟨n, hn⟩ := hu (d [] * M)
  refine ⟨n, lt_of_mul_lt_mul_left ?_ (h.nonneg [])⟩
  rwa [(h.backed x).recover hp]

theorem fair_invest_iff (hf : Proper f) :
    ExploitsStream (live x) payoff (fair x) (wager x (invest coin f)) ↔
      Wins (capital coin f) x := by
  rw [invest_iff (fair_quotes x) coin_interior hf]
  exact (capital_game coin_interior hf).peaks_iff (δ := 1/2) (by norm_num)
    (fun _ b => by cases b <;> norm_num [coin, mass])

end Rati.LogicalInduction.Forecast
