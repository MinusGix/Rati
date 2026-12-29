/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSignal
import Rati.LogicalInduction.EffectiveReaderFresh

/-!
# Exploitation when the signal has no dense interior answers

At every stage, failure of `Interior` gives a positive lower cutoff and
a missing interval for each possible answer above that cutoff. Each
answer selects a continuous order that transitions within its own gap.

Record the resulting sale decisions as Boolean tests for the purpose
of the wealth proof. The actual policy only computes those decisions on
past quotes. Today it reads the signal and uses the selected continuous
order. This construction works for arbitrary signal types.
-/

namespace Rati.LogicalInduction.Universal.Effective.Signal

open Adaptive Diagonal Diagonal.Game OpenFrontier

variable {σ α Φ World : Type*} {signal : ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}

/-- Maximum discount allowed on sale `k + 1`. -/
def limit (k : ℕ) : ℚ := (1 / 2 : ℚ) ^ (k + 1) / ((k : ℚ) + 1)

/-- The common positive floor applies across every signal answer.
The individual missing intervals may be disjoint. -/
structure Gap (signal : ℚ → σ) (k : ℕ) where
  floor : ℚ
  left : σ → ℚ
  right : σ → ℚ
  pos : 0 < floor
  lower : ∀ b, floor < left b
  width : ∀ b, left b < right b
  upper : ∀ b, right b < limit k
  gap : ∀ d, left (signal d) < d → right (signal d) ≤ d

namespace Gap

variable {k : ℕ}

theorem exists_of_not_interior (lack : ¬ Interior signal) (k : ℕ) :
    Nonempty (Gap signal k) := by
  have pos : 0 < limit k := by unfold limit; positivity
  have cap : limit k ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (k : ℚ) + 1)).mpr
    have bound : (1 / 2 : ℚ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [Nat.cast_nonneg (α := ℚ) k]
  unfold Interior DenseAnswer at lack
  push Not at lack
  obtain ⟨a, ap, _, holes⟩ := lack (limit k) pos cap
  choose l u h using holes
  refine ⟨⟨a, l, u, ap, fun b => (h b).1, fun b => (h b).2.1, fun b => (h b).2.2.1,
    fun d lower => ?_⟩⟩
  exact le_of_not_gt fun upper => (h _).2.2.2 d lower upper rfl

theorem left_lt_limit (gap : Gap signal k) (b : σ) : gap.left b < limit k :=
  (gap.width b).trans (gap.upper b)

variable (g : ∀ k, Gap signal k)

/-- The binary decision induced at stage `k` by the signal and discount. -/
def sell (k : ℕ) (d : ℚ) : Bool := decide (d ≤ (g k).left (signal d))

theorem mem_iff (k : ℕ) (d : ℚ) :
    k ∈ Reader.pattern (sell g) {k} d ↔ d ≤ (g k).left (signal d) := by
  simp [Reader.pattern, sell]

/-- A sale has discount below `limit k`, and a purchase has discount
above the common floor. These two bounds suffice to represent the
decision in the Boolean gate game. -/
def gate (k : ℕ) : Reader.Gate (sell g) k where
  ask := {k}
  left b := if k ∈ b then limit k else (g k).floor / 2
  right b := if k ∈ b then limit k + 1 else (g k).floor
  pos b := by
    have := (g k).pos
    split
    · unfold limit; positivity
    · positivity
  width b := by
    split <;> linarith [(g k).pos]
  cost b := by
    rw [mul_comm]
    apply (le_div_iff₀ (by positivity : 0 < (k : ℚ) + 1)).mp
    change _ ≤ limit k
    split
    · exact le_rfl
    have h := ((g k).lower (signal 0)).trans ((g k).left_lt_limit _)
    linarith [(g k).pos]
  gap d hd := by
    by_cases sale : d ≤ (g k).left (signal d)
    · rw [ite_eq_left ((mem_iff g k d).mpr sale)] at hd
      exact ((sale.trans_lt ((g k).left_lt_limit _)).not_ge hd.le).elim
    rw [ite_eq_right (mt (mem_iff g k d).mp sale)]
    exact ((g k).lower _).le.trans (le_of_not_ge sale)

theorem cutoff_iff (k : ℕ) (d : ℚ) :
    d ≤ (gate g k).cutoff d ↔ d ≤ (g k).left (signal d) := by
  simp only [Reader.Gate.cutoff, gate, mem_iff]
  split
  · next sale => exact iff_of_true (sale.trans ((g k).left_lt_limit _).le) sale
  · next buy =>
    have h := ((g k).lower _).trans (lt_of_not_ge buy)
    exact iff_of_false (by linarith [(g k).pos]) buy

/-- One continuous expression per answer. The transition has positive
width and uses only the current claim. -/
def feature (gap : Gap signal k) (b : σ) (n : ℕ) : ExpressibleFeature ℕ ℚ :=
  .add (.const (-((k : ℚ) + 1))) (.mul (.const ((k : ℚ) + 2))
    (.ctsIndGtFeature (gap.right b - gap.left b)
      (.sub (.const 1) (.price n n)) (.const (gap.left b))))

theorem feature_rank (gap : Gap signal k) (b : σ) (n : ℕ) : (gap.feature b n).rank ≤ n := by
  simp [feature, ExpressibleFeature.rank, ExpressibleFeature.rank_ctsIndGtFeature]

theorem feature_eval (k : ℕ) (P : Market ℕ ℚ) (n : ℕ) :
    ((g k).feature (signal (discount P n)) n).eval P =
      if discount P n ≤ (gate g k).cutoff (discount P n) then -((k : ℚ) + 1) else 1 := by
  let d := discount P n
  let b := signal d
  have pos := sub_pos.mpr ((g k).width b)
  simp only [feature, ExpressibleFeature.eval, ExpressibleFeature.eval_ctsIndGtFeature,
    ExpressibleFeature.eval_sub, cutoff_iff]
  change -((k : ℚ) + 1) + ((k : ℚ) + 2) *
      ctsIndGt ((g k).right b - (g k).left b) d ((g k).left b) =
    if d ≤ (g k).left b then -((k : ℚ) + 1) else 1
  split
  · next sale => rw [ctsIndGt_eq_zero_of_le pos sale, mul_zero, add_zero]
  · next buy =>
    have upper : (g k).right b ≤ d := (g k).gap d (lt_of_not_ge buy)
    rw [ctsIndGt_eq_one_of_ge pos (by linarith)]
    ring

/-- The policy uses the past to recover the number of sales and takes
the current signal as its only branch selector. -/
def policy (b : σ) : Policy ℕ where
  day n h := ⟨[(n, (g (Reader.Gate.stage (gate g) n h)).feature b n)]⟩
  causal n h := by
    simpa [DayStrategy.rank] using (g (Reader.Gate.stage (gate g) n h)).feature_rank b n

theorem execute_policy (P : Market ℕ ℚ) :
    execute signal id (policy g) P = Game.trade (Reader.Gate.rule (gate g)) P := by
  funext n
  simp only [execute, policy, Policy.toTrader, id_eq, DayStrategy.toPortfolio, List.foldr_cons,
    List.foldr_nil, add_zero]
  rw [Reader.Gate.stage_eq (gate g) P n]
  exact congrArg (Finsupp.single n) (feature_eval g (Reader.Gate.sales (gate g) (history P n)) P n)

end Gap

/-- One conditional policy implements a solvent game forcing all targets.
The choice of missing intervals can be noncomputable. -/
theorem forcing_of_not_interior (lack : ¬ Interior signal) :
    ∃ r : σ → Policy ℕ, ∃ f : Rule, Solvent 2 f ∧ (∀ H, ∃ N, Forces 2 f H N) ∧
      ∀ P, execute signal id r P = Game.trade f P := by
  let g : ∀ k, Gap signal k := fun k => Classical.choice (Gap.exists_of_not_interior lack k)
  exact ⟨Gap.policy g, Reader.Gate.rule (Gap.gate g), Reader.Gate.solvent _,
    Reader.Gate.grows _, Gap.execute_policy g⟩

theorem exploits_of_not_interior (lack : ¬ Interior signal) :
    ∃ r : σ → Policy ℕ, ∀ P : Market ℕ ℚ, (∀ n, 0 ≤ P n n ∧ P n n ≤ 1) →
      ExploitsStream bits bitPayoff P (execute signal id r P) := by
  obtain ⟨r, f, safe, grow, eq⟩ := forcing_of_not_interior lack
  refine ⟨r, fun P unit => ?_⟩
  rw [eq]
  exact Game.exploits safe grow unit

/-- Use the same conditional policy on a renamed family of claims. -/
def relabel (r : σ → Policy α) (φ : α → Φ) : σ → Policy Φ := fun b =>
  { day := fun n h => Reader.Relabel.day φ ((r b).day n (Reader.pull φ h))
    causal := fun n h => (Reader.Relabel.day_rank φ _).trans_le
      ((r b).causal n (Reader.pull φ h)) }

theorem relabel_profit (r : σ → Policy α) (φ : α → Φ) (pick : ℕ → α)
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (n : ℕ) :
    worldProfit P eval (execute signal (φ ∘ pick) (relabel r φ) P) w n =
      worldProfit (Reader.pull φ P) (Reader.pull φ eval)
        (execute signal pick r (Reader.pull φ P)) w n := by
  apply Finset.sum_congr rfl
  intro i _
  exact Reader.Relabel.day_profit φ P eval
    ((r (signal (1 - P i (φ (pick i))))).day i (fun j => Reader.pull φ P j.val)) w i

theorem relabel_exploits (r : σ → Policy α) (φ : α → Φ) (pick : ℕ → α)
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) :
    ExploitsStream W eval P (execute signal (φ ∘ pick) (relabel r φ) P) ↔
      ExploitsStream W (Reader.pull φ eval) (Reader.pull φ P)
        (execute signal pick r (Reader.pull φ P)) := by
  simp only [ExploitsStream, BoundedBelowStream, UnboundedAboveStream, relabel_profit]

/-- The same obstruction works on any stream of fresh claims. Unit
payoffs are needed only on each designated claim on the day it trades. -/
theorem fresh_exploits_on (fresh : Reader.Fresh W eval claim)
    (unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w (claim n) ∧ eval w (claim n) ≤ 1)
    (lack : ¬ Interior signal) :
    ∃ r : σ → Policy Φ, ∀ P : Market Φ ℚ, (∀ n, 0 ≤ P n (claim n) ∧ P n (claim n) ≤ 1) →
      ExploitsStream W eval P (execute signal claim r P) := by
  obtain ⟨r, f, safe, grow, eq⟩ := forcing_of_not_interior lack
  refine ⟨relabel r claim, fun P prices => ?_⟩
  apply (relabel_exploits r claim id P eval).mpr
  rw [eq]
  exact (fresh.diagonal_iff unit (Reader.pull claim P) (Game.quantity f _)).mpr
    (Game.exploits safe grow prices)

theorem fresh_exploits_of_not_interior (fresh : Reader.Fresh W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (lack : ¬ Interior signal) :
    ∃ r : σ → Policy Φ, ∀ P : Market Φ ℚ, (∀ n, 0 ≤ P n (claim n) ∧ P n (claim n) ≤ 1) →
      ExploitsStream W eval P (execute signal claim r P) :=
  fresh_exploits_on fresh (fun n w hw => unit w (W.anti (Nat.zero_le n) hw) (claim n)) lack

end Rati.LogicalInduction.Universal.Effective.Signal
