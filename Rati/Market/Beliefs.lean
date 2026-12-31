/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Rati.Market.Basic

/-!
# Where Bayes' Rule Comes From, and What Goes Beyond It

Every weighing by Bayes' rule is a market that clears (`Basic.weighing_clears`). How far does the
converse hold?

* **`belief_of_bet`**: every fair bet is a belief. It multiplies wealth by the chance that this
  belief gives to the outcome, relative to its price.
* **`best_bet`**: a trader who wants its wealth to grow by the largest factor, on geometric average,
  makes the bet of its own belief and no other.
* **`clearing_is_bayes`**: if all traders make fair bets and the market clears, then the prices are
  the average belief, and wealth changes by Bayes' rule.

So in a market that clears wealth always follows Bayes' rule. What a market can do beyond a Bayesian
lies in the beliefs: they may depend on the prices. The simplest case is a hypothesis that has
nothing to say about a round. It believes the prices, whatever they are.

* **`silent_belief`**, **`heard_unique`**: hypotheses may be partly or completely silent. There is
  one price that clears, the average belief of those who speak.
* **`area_loss_le`**: such a market predicts about as well as each hypothesis in all the rounds in
  which that hypothesis speaks, whatever happens in the others.
* **`mixture_sacrifices`**, **`silence_protects`**: a Bayesian who has to give every hypothesis a
  complete view of the world can sacrifice an area for ever. The same two hypotheses, each speaking
  only where it is good, do not.

`Thinking` is about changes of price that do not come from outcomes at all.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. Every fair bet is a belief -/

section Bets

variable {O : Type*} [Fintype O]

/-- Chances that are positive and add up to `1`. As prices, `p o` buys what pays `1` after the
outcome `o`. -/
structure IsChance (p : O → ℝ) : Prop where
  pos : ∀ o, 0 < p o
  sum_one : ∑ o, p o = 1

/-- A bet that multiplies wealth by `F o` after the outcome `o` is **fair** at the prices `p` if it
costs what it pays. -/
structure FairBet (p F : O → ℝ) : Prop where
  nonneg : ∀ o, 0 ≤ F o
  cost : ∑ o, p o * F o = 1

/-- **Every Fair Bet Is a Belief**: the numbers `p o * F o` are chances, and the bet multiplies
wealth by these chances relative to the prices. -/
theorem belief_of_bet {p F : O → ℝ} (hp : IsChance p) (hF : FairBet p F) :
    (∀ o, 0 ≤ p o * F o) ∧ ∑ o, p o * F o = 1 ∧ ∀ o, F o = p o * F o / p o :=
  ⟨fun o => mul_nonneg (hp.pos o).le (hF.nonneg o), hF.cost,
    fun o => (mul_div_cancel_left₀ _ (hp.pos o).ne').symm⟩

/-- **The Best Bet Is One's Own Belief**: at the prices `p`, among all bets that cost at most `1`,
the bet `q o / p o` gives a trader with the belief `q` the highest expected logarithm of wealth,
which is the highest geometric average. It is the only bet that does. -/
theorem best_bet {q p F : O → ℝ} (hq : IsChance q) (hp : IsChance p) (hF : ∀ o, 0 < F o)
    (hcost : ∑ o, p o * F o ≤ 1) :
    ∑ o, q o * Real.log (F o) ≤ ∑ o, q o * Real.log (q o / p o) ∧
      (∑ o, q o * Real.log (F o) = ∑ o, q o * Real.log (q o / p o) → ∀ o, F o = q o / p o) := by
  have hsplit : ∀ o, q o * Real.log (F o) =
      q o * Real.log (q o / p o) + q o * Real.log (p o * F o / q o) := fun o => by
    have h1 := (hq.pos o).ne'
    have h2 := (hp.pos o).ne'
    have h3 := (hF o).ne'
    rw [← mul_add, ← Real.log_mul (div_ne_zero h1 h2) (div_ne_zero (mul_ne_zero h2 h3) h1)]
    congr 2
    field_simp
  have hpos : ∀ o, 0 < p o * F o / q o := fun o =>
    div_pos (mul_pos (hp.pos o) (hF o)) (hq.pos o)
  have hle : ∀ o, q o * Real.log (p o * F o / q o) ≤ p o * F o - q o := fun o => by
    calc _ ≤ q o * (p o * F o / q o - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hpos o)) (hq.pos o).le
      _ = _ := by
          have := (hq.pos o).ne'
          field_simp
  have hsum : ∑ o, (p o * F o - q o) ≤ 0 := by
    rw [Finset.sum_sub_distrib, hq.sum_one]
    linarith
  simp only [hsplit, Finset.sum_add_distrib]
  refine ⟨by linarith [(Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => hle o).trans hsum],
    fun heq o => ?_⟩
  by_contra hne
  have h1 : p o * F o / q o ≠ 1 := fun h => hne (by
    rw [div_eq_one_iff_eq (hq.pos o).ne'] at h
    rw [eq_div_iff (hp.pos o).ne', mul_comm]
    exact h)
  have h2 : q o * Real.log (p o * F o / q o) < p o * F o - q o := by
    calc _ < q o * (p o * F o / q o - 1) :=
          mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hpos o) h1) (hq.pos o)
      _ = _ := by
          have := (hq.pos o).ne'
          field_simp
  have h3 := (Finset.sum_lt_sum (fun o _ => hle o) ⟨o, Finset.mem_univ o, h2⟩).trans_le hsum
  linarith

variable {I : Type*} [Fintype I]

/-- If everybody bets fairly and no outcome creates wealth, then no outcome destroys any. -/
theorem no_loss_of_clears {p : O → ℝ} (hp : IsChance p) {w : I → ℝ} {F : I → O → ℝ}
    (hF : ∀ i, FairBet p (F i)) (hclear : ∀ o, ∑ i, w i * F i o ≤ ∑ i, w i) (o : O) :
    ∑ i, w i * F i o = ∑ i, w i := by
  have h1 : ∑ o, p o * (∑ i, w i - ∑ i, w i * F i o) = 0 := by
    have h2 : ∑ o, p o * ∑ i, w i * F i o = ∑ i, w i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_left_comm (p _) (w i)]
      rw [← Finset.mul_sum, (hF i).cost, mul_one]
    simp only [mul_sub, Finset.sum_sub_distrib, h2]
    rw [← Finset.sum_mul, hp.sum_one, one_mul, sub_self]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun o _ =>
    mul_nonneg (hp.pos o).le (sub_nonneg.mpr (hclear o))).mp h1 o (Finset.mem_univ o)
  linarith [(mul_eq_zero.mp h3).resolve_left (hp.pos o).ne']

/-- **A Market That Clears Follows Bayes' Rule**: let all traders make fair bets, such that no
outcome creates wealth. With `p o * F i o` as the belief of trader `i`, the prices are the average
belief, weighted by wealth, and after an outcome the part of all wealth that a trader holds is given
by Bayes' rule. Nothing is assumed about how the bets were chosen. They may depend on the prices. -/
theorem clearing_is_bayes {p : O → ℝ} (hp : IsChance p) {w : I → ℝ} (hw : 0 < ∑ i, w i)
    {F : I → O → ℝ} (hF : ∀ i, FairBet p (F i)) (hclear : ∀ o, ∑ i, w i * F i o ≤ ∑ i, w i) :
    (∀ o, p o = (∑ i, w i * (p o * F i o)) / ∑ i, w i) ∧
      ∀ i o, w i * F i o / ∑ j, w j * F j o =
        w i * (p o * F i o) / ∑ j, w j * (p o * F j o) := by
  have h1 : ∀ o, ∑ i, w i * (p o * F i o) = p o * ∑ i, w i * F i o := fun o => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun o => ?_, fun i o => ?_⟩
  · rw [h1, no_loss_of_clears hp hF hclear, mul_div_cancel_right₀ _ hw.ne']
  · rw [h1, mul_left_comm, mul_div_mul_left _ _ (hp.pos o).ne']

/-- **Any Change Is a Case of Bayes' Rule**: for all earlier and later weights there are likelihoods
that lead from one to the other. So Bayes' rule alone does not exclude any change of mind. -/
theorem any_change_is_bayes {w w' : I → ℝ} (hw : ∀ i, 0 < w i) (hw' : IsChance w') :
    ∃ L : I → ℝ, (∀ i, 0 < L i) ∧ ∀ i, w' i = w i * L i / ∑ j, w j * L j := by
  refine ⟨fun i => w' i / w i, fun i => div_pos (hw'.pos i) (hw i), fun i => ?_⟩
  simp only [mul_div_cancel₀ _ (hw _).ne', hw'.sum_one, div_one]

end Bets

/-! ## §2. Hypotheses that do not speak about everything -/

section Silence

variable {O I : Type*} [Fintype I]

/-- The average of the beliefs `q i`, weighted by wealth and by how much a hypothesis has to say:
`c i` is `1` if it speaks and `0` if it is silent. -/
noncomputable def heard (w c : I → ℝ) (q : I → O → ℝ) (o : O) : ℝ :=
  (∑ i, w i * c i * q i o) / ∑ i, w i * c i

/-- The bet of a hypothesis that stakes the part `c` of its wealth on its belief `q`. -/
noncomputable def partialBet (c : ℝ) (q p : O → ℝ) (o : O) : ℝ := 1 - c + c * (q o / p o)

omit [Fintype I] in
/-- **Silence Is Agreement**: betting only the part `c` is the bet of somebody whose belief is mixed
from its own view and the prices. Whoever is silent believes the prices, whatever they are. -/
theorem silent_belief {p : O → ℝ} (hp : ∀ o, 0 < p o) (c : ℝ) (q : O → ℝ) (o : O) :
    p o * partialBet c q p o = (1 - c) * p o + c * q o := by
  have := (hp o).ne'
  rw [partialBet]
  field_simp

/-- At the average of those who speak, nobody wins at the expense of nobody. -/
theorem heard_clears {w c : I → ℝ} {q : I → O → ℝ} {o : O} (hpos : heard w c q o ≠ 0) :
    ∑ i, w i * partialBet (c i) (q i) (heard w c q) o = ∑ i, w i := by
  have hC : ∑ i, w i * c i ≠ 0 := fun h => hpos (by rw [heard, h, div_zero])
  have h1 : ∑ i, w i * c i * q i o ≠ 0 := fun h => hpos (by rw [heard, h, zero_div])
  have h2 : ∑ i, w i * partialBet (c i) (q i) (heard w c q) o =
      ∑ i, w i - ∑ i, w i * c i + (∑ i, w i * c i * q i o) / heard w c q o := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialBet]
    ring
  rw [h2, heard, div_div_cancel₀ h1]
  ring

/-- **The Price of Those Who Speak Is the Only One**: if prices clear when every hypothesis bets the
part `c i` on its belief `q i`, then they are the average belief of those who speak. -/
theorem heard_unique [Fintype O] {p : O → ℝ} (hp : IsChance p) {w c : I → ℝ} {q : I → O → ℝ}
    (hq : ∀ i, ∑ o, q i o = 1) (hC : 0 < ∑ i, w i * c i)
    (hclear : ∀ o, ∑ i, w i * partialBet (c i) (q i) p o ≤ ∑ i, w i) (o : O) :
    p o = heard w c q o := by
  have h1 : ∀ o, ∑ i, w i * c i * q i o ≤ p o * ∑ i, w i * c i := fun o => by
    have hpo := hp.pos o
    have h2 : ∑ i, w i * partialBet (c i) (q i) p o =
        ∑ i, w i - ∑ i, w i * c i + (∑ i, w i * c i * q i o) / p o := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialBet]
      ring
    have h3 := hclear o
    rw [h2] at h3
    have h4 : (∑ i, w i * c i * q i o) / p o ≤ ∑ i, w i * c i := by linarith
    rwa [div_le_iff₀ hpo, mul_comm] at h4
  have h2 : ∑ o, (p o * ∑ i, w i * c i - ∑ i, w i * c i * q i o) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_one, one_mul, Finset.sum_comm,
      sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hq, mul_one]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => sub_nonneg.mpr (h1 o)).mp h2 o
    (Finset.mem_univ o)
  rw [heard, eq_div_iff hC.ne']
  linarith

/-- Wealth of hypotheses that stake the part `c t h i` on the belief `q t h i` after the outcomes
`h`. -/
noncomputable def standing (share : I → ℝ) (c : (t : ℕ) → (Fin t → O) → I → ℝ)
    (q : (t : ℕ) → (Fin t → O) → I → O → ℝ) : (t : ℕ) → (Fin t → O) → I → ℝ
  | 0, _ => share
  | t + 1, h => fun i =>
    let w := standing share c q t (Fin.init h)
    let p := heard w (c t (Fin.init h)) (q t (Fin.init h))
    w i * partialBet (c t (Fin.init h) i) (q t (Fin.init h) i) p (h (Fin.last t))

/-- The forecast of all hypotheses together. -/
noncomputable def chorus (share : I → ℝ) (c : (t : ℕ) → (Fin t → O) → I → ℝ)
    (q : (t : ℕ) → (Fin t → O) → I → O → ℝ) (t : ℕ) (h : Fin t → O) : O → ℝ :=
  heard (standing share c q t h) (c t h) (q t h)

private theorem heard_pos {w c : I → ℝ} (hw : ∀ i, 0 < w i) (hc : ∀ i, c i = 0 ∨ c i = 1)
    (hsome : ∃ i, c i = 1) {q : I → O → ℝ} (hq : ∀ i o, 0 < q i o) (o : O) :
    0 < heard w c q o := by
  obtain ⟨j, hj⟩ := hsome
  have hc0 : ∀ i, 0 ≤ c i := fun i => by rcases hc i with h | h <;> simp [h]
  refine div_pos (Finset.sum_pos' (fun i _ => mul_nonneg (mul_nonneg (hw i).le (hc0 i)) (hq i o).le)
    ⟨j, Finset.mem_univ j, ?_⟩) (Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hc0 i))
      ⟨j, Finset.mem_univ j, ?_⟩)
  · rw [hj, mul_one]
    exact mul_pos (hw j) (hq j o)
  · rw [hj, mul_one]
    exact hw j

omit [Fintype I] in
private theorem partialBet_pos {c : ℝ} (hc : c = 0 ∨ c = 1) {q p : O → ℝ} {o : O} (hq : 0 < q o)
    (hp : 0 < p o) : 0 < partialBet c q p o := by
  rw [partialBet]
  rcases hc with h | h <;> rw [h]
  · simp
  · simpa using div_pos hq hp

private theorem standing_pos {share : I → ℝ} (hs : ∀ i, 0 < share i)
    {c : (t : ℕ) → (Fin t → O) → I → ℝ} (hc : ∀ t h i, c t h i = 0 ∨ c t h i = 1)
    (hsome : ∀ t h, ∃ i, c t h i = 1) {q : (t : ℕ) → (Fin t → O) → I → O → ℝ}
    (hq : ∀ t h i o, 0 < q t h i o) (t : ℕ) (h : Fin t → O) (i : I) :
    0 < standing share c q t h i := by
  induction t generalizing i with
  | zero => exact hs i
  | succ t ih =>
    exact mul_pos (ih _ i) (partialBet_pos (hc _ _ i) (hq _ _ i _)
      (heard_pos (ih _) (hc _ _) (hsome _ _) (hq _ _) _))

/-- **Followed Where It Speaks**: hypotheses speak or are silent in each round, and at least one
speaks. In the rounds in which hypothesis `i` speaks, the logarithmic loss of all together is at
most the loss of `i` plus `log (1 / share i)`. How good or bad `i` would be in other rounds, or
whether it has a view about them at all, does not matter. -/
theorem area_loss_le {share : I → ℝ} (hs : ∀ i, 0 < share i) (hs1 : ∑ i, share i ≤ 1)
    {c : (t : ℕ) → (Fin t → O) → I → ℝ} (hc : ∀ t h i, c t h i = 0 ∨ c t h i = 1)
    (hsome : ∀ t h, ∃ i, c t h i = 1) {q : (t : ℕ) → (Fin t → O) → I → O → ℝ}
    (hq : ∀ t h i o, 0 < q t h i o) (o : ℕ → O) (i : I) (n : ℕ) :
    ∑ t ∈ (Finset.range n).filter (fun t => c t (fun j => o j) i = 1),
        -Real.log (chorus share c q t (fun j => o j) (o t)) ≤
      ∑ t ∈ (Finset.range n).filter (fun t => c t (fun j => o j) i = 1),
        -Real.log (q t (fun j => o j) i (o t)) + Real.log (1 / share i) := by
  classical
  let past : (t : ℕ) → Fin t → O := fun t j => o j
  let M : Run I ℝ :=
    { share := share
      factor := fun t i => partialBet (c t (past t) i) (q t (past t) i)
        (chorus share c q t (past t)) (o t)
      tax := fun _ => 0 }
  have hw : ∀ t, M.wealth t = standing share c q t (past t) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i
      change (1 - (0 : ℝ)) * (M.wealth t i * M.factor t i) + 0 * share i = _
      rw [ih, sub_zero, one_mul, zero_mul, add_zero]
      rfl
  have hheard : ∀ t, 0 < chorus share c q t (past t) (o t) := fun t =>
    heard_pos (standing_pos hs hc hsome hq t _) (hc _ _) (hsome _ _) (hq _ _) _
  have hfactor : ∀ t i, 0 < M.factor t i := fun t i =>
    partialBet_pos (hc _ _ i) (hq _ _ i _) (hheard t)
  have hM : M.Clears := ⟨hs, fun t i => (hfactor t i).le,
    fun _ => ⟨le_rfl, zero_le_one⟩, fun t => by
      rw [hw t]
      exact (heard_clears (hheard t).ne').le⟩
  have hgrowth := (hM.growth_le (fun _ => rfl) i n).trans hs1
  have hlog : ∑ t ∈ Finset.range n, Real.log (M.factor t i) ≤ Real.log (1 / share i) := by
    rw [← Real.log_prod fun t _ => (hfactor t i).ne']
    refine Real.log_le_log (Finset.prod_pos fun t _ => hfactor t i) ?_
    rw [le_div_iff₀ (hs i), mul_comm]
    simpa [M, Run.growth] using hgrowth
  have hterm : ∀ t, Real.log (M.factor t i) = if c t (past t) i = 1 then
      Real.log (q t (past t) i (o t)) - Real.log (chorus share c q t (past t) (o t)) else 0 :=
    fun t => by
      simp only [M, partialBet]
      split_ifs with h
      · rw [h, sub_self, zero_add, one_mul,
          Real.log_div (hq _ _ _ _).ne' (hheard t).ne']
      · rw [(hc t (past t) i).resolve_right h]
        simp
  simp only [hterm] at hlog
  rw [← Finset.sum_filter, Finset.sum_sub_distrib] at hlog
  simp only [Finset.sum_neg_distrib]
  linarith

end Silence

/-! ## §3. What a complete view of the world can cost -/

section Sacrifice

/-- Two hypotheses about a run of answers that are all yes. The first gives a yes the chance
`3 / 4`, except in every third round, where it gives `1 / 4`. The second is right about these rounds
and wrong about all others. -/
noncomputable def twoViews (t : ℕ) (i : Bool) : ℝ :=
  if (t % 3 = 0) = (i = true) then 1 / 4 else 3 / 4

/-- **A Bayesian Can Sacrifice an Area for Ever**: a mixture of the two hypotheses that starts with
equal weights gives a yes in round `3 * m` the chance `1 / 4 + 1 / 2 / (3 ^ m + 1)`. So in every
third round it gets worse and worse, and approaches `1 / 4`, although one of its hypotheses is right
about these rounds and the answer has been yes every time. -/
theorem mixture_sacrifices (m : ℕ) :
    Run.average (fun _ => (1 / 2 : ℝ)) twoViews (3 * m) = 1 / 4 + 1 / 2 / (3 ^ m + 1) := by
  have hw : ∀ m, Run.weight (fun _ => (1 / 2 : ℝ)) twoViews (3 * m) true = 1 / 2 * (9 / 64) ^ m ∧
      Run.weight (fun _ => (1 / 2 : ℝ)) twoViews (3 * m) false = 1 / 2 * (3 / 64) ^ m :=
    fun m => by
      induction m with
      | zero => simp [Run.weight]
      | succ m ih =>
        have h0 : 3 * m % 3 = 0 := by omega
        have h1 : (3 * m + 1) % 3 ≠ 0 := by omega
        have h2 : (3 * m + 2) % 3 ≠ 0 := by omega
        simp only [Run.weight] at ih ⊢
        rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
        simp only [Finset.prod_range_succ, ← mul_assoc, ih.1, ih.2]
        simp only [twoViews, h0, h1, h2]
        norm_num
        constructor <;> ring
  obtain ⟨h1, h2⟩ := hw m
  have h0 : 3 * m % 3 = 0 := by omega
  have h3 : (9 / 64 : ℝ) ^ m = 3 ^ m * (3 / 64) ^ m := by
    rw [← mul_pow]
    norm_num
  have h4 : (0 : ℝ) < (3 / 64) ^ m := by positivity
  have h5 : (0 : ℝ) < 3 ^ m + 1 := by positivity
  rw [Run.average]
  simp only [Fintype.sum_bool, h1, h2, h3]
  simp only [twoViews, h0]
  norm_num
  field_simp
  ring

/-- **Silence Protects**: if each of the two hypotheses speaks only in the rounds it is right about,
then together they give a yes the chance `3 / 4` in every round. -/
theorem silence_protects (t : ℕ) (h : Fin t → Bool) :
    chorus (fun _ => (1 / 2 : ℝ)) (fun t _ i => if (t % 3 = 0) = (i = true) then 0 else 1)
      (fun t _ i a => if a then twoViews t i else 1 - twoViews t i) t h true = 3 / 4 := by
  have hpos := standing_pos (O := Bool) (share := fun _ : Bool => (1 / 2 : ℝ))
    (fun _ => one_half_pos)
    (c := fun t _ i => if (t % 3 = 0) = (i = true) then 0 else 1)
    (fun t _ i => by split_ifs <;> simp)
    (fun t _ => by
      by_cases h3 : t % 3 = 0
      · exact ⟨false, by simp [h3]⟩
      · exact ⟨true, by simp [h3]⟩)
    (q := fun t _ i a => if a then twoViews t i else 1 - twoViews t i)
    (fun t _ i a => by
      simp only [twoViews]
      split_ifs <;> norm_num) t h
  have key : ∀ w : Bool → ℝ, (∀ i, 0 < w i) →
      heard w (fun i => if (t % 3 = 0) = (i = true) then 0 else 1)
        (fun i a => if a then twoViews t i else 1 - twoViews t i) true = 3 / 4 := fun w hw => by
    have h1 := hw true
    have h2 := hw false
    simp only [heard, Fintype.sum_bool, twoViews]
    by_cases h3 : t % 3 = 0
    · simp only [h3]
      norm_num
      exact mul_div_cancel_left₀ _ h2.ne'
    · simp only [h3]
      norm_num
      exact mul_div_cancel_left₀ _ h1.ne'
  exact key _ hpos

end Sacrifice

end Rati.Market
