/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReader
import Rati.LogicalInduction.EffectiveTraderPlay
import Rati.LogicalInduction.EffectiveTraderReserve

/-!
# Trading through gaps in the observed discount patterns

If `Room` fails, each scale `0 < c ≤ 1` admits a finite family
of tests for which every answer pattern misses an open subinterval.
Use that gap to change continuously from selling to buying. No discount
giving that pattern can fall in the transition region.

After `k` previous sales, the next short sale has size `k + 1` and costs
at most `2^(-(k+1))`. Purchases earn a positive minimum at each stage.
This yields a uniform finite deadline for every target, with one reader
and two units of opening capital.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

open Diagonal Diagonal.Game OpenFrontier

variable {ι : Type*} {test : ι → ℚ → Bool}

/-- One finite set of questions with a missing interval per answer.
The left endpoint bounds the discount paid on sale `k + 1`. -/
structure Gate (test : ι → ℚ → Bool) (k : ℕ) where
  ask : Finset ι
  left : Finset ι → ℚ
  right : Finset ι → ℚ
  pos : ∀ b, 0 < left b
  width : ∀ b, left b < right b
  cost : ∀ b, ((k : ℚ) + 1) * left b ≤ (1 / 2 : ℚ) ^ (k + 1)
  gap : ∀ d, left (pattern test ask d) < d → right (pattern test ask d) ≤ d

namespace Gate

variable {k : ℕ}

/-- At every sale count the failure of `Room` supplies a suitable gate. -/
theorem exists_of_not_room (lack : ¬ Room test) (k : ℕ) : Nonempty (Gate test k) := by
  let c := (1 / 2 : ℚ) ^ (k + 1) / ((k : ℚ) + 1)
  have pos : 0 < (k : ℚ) + 1 := by positivity
  have cp : 0 < c := by unfold c; positivity
  have co : c ≤ 1 := (div_le_iff₀ pos).mpr <| by
    have bound : (1 / 2 : ℚ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [Nat.cast_nonneg (α := ℚ) k]
  have no : ¬ Thick test c := fun thick => lack ⟨c, cp, co, thick⟩
  unfold Thick at no
  push Not at no
  obtain ⟨S, holes⟩ := no
  choose l u h using holes
  refine ⟨⟨S, l, u, fun b => (h b).1, fun b => (h b).2.1, fun b => ?_, fun d lower => ?_⟩⟩
  · have le : l b ≤ c := ((h b).2.1.trans (h b).2.2.1).le
    rw [mul_comm]
    exact (le_div_iff₀ pos).mp le
  · exact le_of_not_gt fun upper => (h _).2.2.2 d lower upper rfl

/-- The realized threshold depends on this discount only through the answers. -/
def cutoff (g : Gate test k) (d : ℚ) : ℚ := g.left (pattern test g.ask d)

theorem lower (g : Gate test k) : ∃ δ : ℚ, 0 < δ ∧ ∀ d, δ ≤ g.cutoff d := by
  obtain ⟨b, _, least⟩ := Finset.exists_min_image g.ask.powerset g.left
    (Finset.powerset_nonempty _)
  exact ⟨_, g.pos b, fun d => least _ (Finset.mem_powerset.mpr (Finset.filter_subset ..))⟩

variable (g : ∀ k, Gate test k)

/-- Only a finite set of stages is visited before any fixed target. -/
theorem common (m : ℕ) : ∃ δ : ℚ, 0 < δ ∧ ∀ k ≤ m, ∀ d, δ ≤ (g k).cutoff d := by
  induction m with
  | zero =>
    obtain ⟨δ, dp, bound⟩ := (g 0).lower
    exact ⟨δ, dp, fun k h => by rw [Nat.eq_zero_of_le_zero h]; exact bound⟩
  | succ m ih =>
    obtain ⟨δ, dp, past⟩ := ih
    obtain ⟨ε, ep, last⟩ := (g (m + 1)).lower
    refine ⟨min δ ε, lt_min dp ep, fun k hk d => ?_⟩
    rcases hk.lt_or_eq with lt | rfl
    · exact (min_le_left _ _).trans (past _ (Nat.le_of_lt_succ lt) d)
    exact (min_le_right _ _).trans (last d)

/-- Count the short sales, reading the oldest discount first. -/
def sales : List ℚ → ℕ
  | [] => 0
  | d :: s =>
      let k := sales s
      if d ≤ (g k).cutoff d then k + 1 else k

/-- Each stage buys one share per day until it sells and advances. -/
def rule : Rule := fun s d =>
  let k := sales g s
  if d ≤ (g k).cutoff d then -((k : ℚ) + 1) else 1

/-- The reserve after `k` sales is one unit plus `2^(-k)`. In addition,
each purchase earns at least `δ` whenever `δ` bounds the visited cutoffs. -/
theorem progress (s : List ℚ) {δ : ℚ}
    (floor : ∀ k ≤ sales g s, ∀ d, δ ≤ (g k).cutoff d) :
    1 + (1 / 2 : ℚ) ^ sales g s + s.length * δ ≤
      capital 2 (rule g) s + sales g s * δ := by
  induction s with
  | nil => norm_num [sales, capital]
  | cons d s ih =>
    have fewer : sales g s ≤ sales g (d :: s) := by
      simp only [sales]
      split <;> omega
    have before := ih fun k hk => floor k (hk.trans fewer)
    by_cases sale : d ≤ (g (sales g s)).cutoff d
    · have cost := (mul_le_mul_of_nonneg_left sale
        (by positivity : 0 ≤ (sales g s : ℚ) + 1)).trans ((g (sales g s)).cost _)
      rw [pow_succ] at cost
      simp only [sales, capital, rule, ite_eq_left sale, List.length_cons, Nat.cast_succ,
        pow_succ]
      linarith only [before, cost]
    · have gain := (floor _ fewer d).trans (le_of_not_ge sale)
      simp only [sales, capital, rule, ite_eq_right sale, List.length_cons, Nat.cast_succ]
      linarith only [before, gain]

theorem reserve (s : List ℚ) : 1 ≤ capital 2 (rule g) s := by
  have h := progress g s (δ := 0) fun k _ d => ((g k).pos _).le
  simp only [mul_zero, add_zero] at h
  exact le_trans (le_add_of_nonneg_right (by positivity)) h

theorem solvent : Solvent 2 (rule g) := by
  refine ⟨by norm_num, fun s _ d _ _ => ?_⟩
  have keep := reserve g (d :: s)
  refine ⟨zero_le_one.trans keep, sub_nonneg.mpr (le_trans ?_ keep)⟩
  simp only [rule]
  split
  · linarith [Nat.cast_nonneg (α := ℚ) (sales g s)]
  exact le_rfl

/-- Sale `k` marks at least `k + 1` on the false branch. -/
theorem sales_below {s : List ℚ} {H : ℚ} (low : Below 2 (rule g) H s) :
    (sales g s : ℚ) + 1 < H := by
  induction s with
  | nil =>
    rw [Below] at low
    simp only [sales, Nat.cast_zero]
    linarith
  | cons d s ih =>
    rw [Below] at low
    by_cases sale : d ≤ (g (sales g s)).cutoff d
    · have last := low.2.2
      simp only [branch, rule, ite_eq_left sale] at last
      simp only [sales, ite_eq_left sale, Nat.cast_succ]
      linarith only [last, reserve g (d :: s)]
    · simpa only [sales, ite_eq_right sale] using ih low.1

/-- An explicit deadline from any common lower bound through stage `m`. -/
theorem deadline {H δ : ℚ} {m N : ℕ} (large : H ≤ (m : ℚ) + 1)
    (pos : 0 < δ) (floor : ∀ k ≤ m, ∀ d, δ ≤ (g k).cutoff d)
    (time : (H - 1) * (1 + δ) ≤ N * δ) : Forces 2 (rule g) H N := by
  intro s _ len low
  have bound := sales_below g low
  have small : sales g s ≤ m := by
    apply Nat.cast_le (α := ℚ) |>.mp
    linarith
  have progress' := progress g s fun k hk => floor k (hk.trans small)
  rw [len] at progress'
  have cash : capital 2 (rule g) s < H := by
    cases s with
    | nil => exact low
    | cons d s => rw [Below] at low; exact low.2.1
  have held := mul_lt_mul_of_pos_right bound pos
  have extra : 0 ≤ (1 / 2 : ℚ) ^ sales g s := by positivity
  linarith only [cash, held, extra, progress', time]

theorem grows (H : ℚ) : ∃ N, Forces 2 (rule g) H N := by
  obtain ⟨m, cap⟩ := exists_nat_gt H
  obtain ⟨δ, pos, floor⟩ := common g m
  obtain ⟨N, long⟩ := exists_nat_gt ((H - 1) * (1 + δ) / δ)
  exact ⟨N, deadline g (by linarith) pos floor ((div_lt_iff₀ pos).mp long).le⟩

/-- A fixed answer pattern selects a continuous feature. Its transition
region lies entirely in the missing interval for that pattern. -/
def feature (gate : Gate test k) (n : ℕ) (b : Finset ι) : ExpressibleFeature ℕ ℚ :=
  .add (.const (-((k : ℚ) + 1))) (.mul (.const ((k : ℚ) + 2))
    (.ctsIndGtFeature (gate.right b - gate.left b)
      (.sub (.const 1) (.price n n)) (.const (gate.left b))))

theorem feature_rank (gate : Gate test k) (n : ℕ) (b : Finset ι) :
    (gate.feature n b).rank ≤ n := by
  simp [feature, ExpressibleFeature.rank, ExpressibleFeature.rank_ctsIndGtFeature]

theorem feature_eval (gate : Gate test k) (P : Market ℕ ℚ) (n : ℕ) :
    (gate.feature n (pattern test gate.ask (discount P n))).eval P =
      if discount P n ≤ gate.cutoff (discount P n) then -((k : ℚ) + 1) else 1 := by
  let d := discount P n
  let b := pattern test gate.ask d
  have pos := sub_pos.mpr (gate.width b)
  simp only [feature, ExpressibleFeature.eval, ExpressibleFeature.eval_ctsIndGtFeature,
    ExpressibleFeature.eval_sub]
  change -((k : ℚ) + 1) + ((k : ℚ) + 2) *
      ctsIndGt (gate.right b - gate.left b) d (gate.left b) =
    if d ≤ gate.left b then -((k : ℚ) + 1) else 1
  split
  · next sale => rw [ctsIndGt_eq_zero_of_le pos sale, mul_zero, add_zero]
  · next buy =>
    have upper : gate.right b ≤ d := gate.gap d (lt_of_not_ge buy)
    rw [ctsIndGt_eq_one_of_ge pos (by linarith)]
    ring

/-- Recover the current sale count from the preceding price vectors. -/
def stage (n : ℕ) (h : Fin n → ℕ → ℚ) : ℕ :=
  sales g (history (fun i => if early : i < n then h ⟨i, early⟩ else 0) n)

theorem stage_eq (P : Market ℕ ℚ) (n : ℕ) :
    stage g n (fun i => P i.val) = sales g (history P n) := by
  apply congrArg (sales g)
  exact history_congr fun i hi => by simp [hi]

/-- Only the sale count determines the questions asked. Each answer
selects a single order on today's unresolved claim. -/
def reader : Reader ι ℕ where
  ask n h := (g (stage g n h)).ask
  orders n h b := ⟨[(n, (g (stage g n h)).feature n b)]⟩
  rank n h b := by
    simpa [DayStrategy.rank] using (g (stage g n h)).feature_rank n b

theorem reader_trade (P : Market ℕ ℚ) :
    (reader g).trade test id P = Game.trade (rule g) P := by
  funext n
  simp only [Reader.trade, Reader.choose, reader, id_eq, DayStrategy.toPortfolio,
    List.foldr_cons, List.foldr_nil, add_zero]
  rw [stage_eq g P n]
  exact congrArg (Finsupp.single n) ((g (sales g (history P n))).feature_eval P n)

end Gate

/-- A single two-unit game forces all targets and is implemented by a
reader on every price path. The gates can be chosen noncomputably. -/
theorem forcing_of_not_room (lack : ¬ Room test) :
    ∃ r : Reader ι ℕ, ∃ f : Rule, Solvent 2 f ∧ (∀ H, ∃ N, Forces 2 f H N) ∧
      ∀ P, r.trade test id P = Game.trade f P := by
  let gates : ∀ k, Gate test k := fun k => Classical.choice (Gate.exists_of_not_room lack k)
  exact ⟨Gate.reader gates, Gate.rule gates, Gate.solvent gates, Gate.grows gates,
    Gate.reader_trade gates⟩

/-- Without `Room` the same reader exploits every market whose diagonal
prices lie in the unit interval. -/
theorem exploits_of_not_room (lack : ¬ Room test) :
    ∃ r : Reader ι ℕ, ∀ P : Market ℕ ℚ, (∀ n, 0 ≤ P n n ∧ P n n ≤ 1) →
      ExploitsStream bits bitPayoff P (r.trade test id P) := by
  obtain ⟨r, f, safe, grow, eq⟩ := forcing_of_not_room lack
  refine ⟨r, fun P unit => ?_⟩
  rw [eq]
  exact Game.exploits safe grow unit

end Rati.LogicalInduction.Universal.Effective.Reader
