/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Features
import Rati.Market.ManyQuestions

/-!
# A logical inductor that is coherent on every day

`Existence` gives a market over `ℚ` that no trader of an efficiency class exploits. Its prices are
only asked to lie between `0` and `1`, each on its own, and how the prices of different claims fit
together is a matter for the limit. Here prices are real numbers, and those of day `n` are chosen
from `outlook eval (W.atDay n)`, the averages over the worlds that are plausible on day `n`.

* **`exists_coherent_inductor`**: for every efficiency class there is such a market that satisfies
  the logical induction criterion.
* **`coherentMarket_congr`**: its prices on day `n` depend only on the worlds that are plausible on
  the days up to `n`.

So a linear relation between claims that holds in all plausible worlds of day `n` holds for the
prices of day `n` (`Rati.Market.price_eq_of_worlds`), and not only in the limit. The claims may be
infinitely many, and nothing is assumed about the plausible worlds except that there are some.

A trader is watched on several budgets, as in `Construction`. The budget rule is a different one: it
is continuous without any assumption on the plausible worlds, because it looks at the compact set of
all averages. The market is not computed.
-/

namespace Rati.LogicalInduction.Coherent

open Set Rati.Market Construction
open scoped BigOperators

variable {Φ : Type*}

/-! ## §1. What a portfolio is worth -/

section Worth

/-- What a portfolio is worth at given prices. -/
noncomputable def worth : Portfolio Φ ℝ →ₗ[ℝ] (Φ → ℝ) →L[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun φ => ContinuousLinearMap.proj φ

theorem portfolioProfit_eq {World : Type*} (P : Market Φ ℝ) (eval : World → Φ → ℝ)
    (port : Portfolio Φ ℝ) (w : World) (n : ℕ) :
    portfolioProfit P eval port w n = worth port (eval w - P n) := by
  rw [portfolioProfit, worth, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    FunLike.coe_sum, Finset.sum_apply]
  rfl

theorem feature_continuous (f : ExpressibleFeature Φ ℝ) :
    Continuous fun P : Market Φ ℝ => f.eval P := by
  induction f with
  | const c => exact continuous_const
  | price d φ => exact continuous_apply_apply d φ
  | add f g hf hg => simp only [ExpressibleFeature.eval]; fun_prop
  | mul f g hf hg => simp only [ExpressibleFeature.eval]; fun_prop
  | max f g hf hg => simp only [ExpressibleFeature.eval]; fun_prop
  | safeInv f hf =>
    have h : ∀ P : Market Φ ℝ, max 1 (f.eval P) ≠ 0 := fun P =>
      (zero_lt_one.trans_le (le_max_left _ _)).ne'
    simp only [ExpressibleFeature.eval]
    fun_prop (disch := exact h _)

/-- A rule for trading that varies continuously with the prices, and does not foresee them. -/
structure Rule (T : Market Φ ℝ → Trader Φ ℝ) : Prop where
  causal : IsCausal T
  continuous : ∀ n, Continuous fun x : Market Φ ℝ × (Φ → ℝ) => worth (T x.1 n) (x.2 - x.1 n)

theorem rule_of_strategy (S : ExprStrategy Φ ℝ) (k : ℕ) :
    Rule fun P => shiftTrader k (S.toTrader P) where
  causal P Q n h := by
    simp only [shiftTrader]
    rw [show S.toTrader P n = S.toTrader Q n from S.isCausal P Q n h]
  continuous n := by
    by_cases hk : k ≤ n
    · simp only [shiftTrader, hk, ite_true, ExprStrategy.toTrader, DayStrategy.toPortfolio]
      induction (S.day n).orders with
      | nil => simpa using continuous_const
      | cons o os ih =>
        have h1 : Continuous fun x : Market Φ ℝ × (Φ → ℝ) =>
            o.2.eval x.1 * (x.2 o.1 - x.1 n o.1) :=
          ((feature_continuous o.2).comp continuous_fst).mul
            (((continuous_apply o.1).comp continuous_snd).sub
              ((continuous_apply_apply n o.1).comp continuous_fst))
        refine (h1.add ih).congr fun x => ?_
        rw [List.foldr_cons, map_add, add_apply, worth, Finsupp.linearCombination_single]
        rfl
    · simpa [shiftTrader, hk] using continuous_const

end Worth

/-! ## §2. Trading on a budget -/

section Budget

variable (K : ℕ → Set (Φ → ℝ)) (β : ℝ) (T : Market Φ ℝ → Trader Φ ℝ)

/-- What is left of the budget `β` at the start of day `n`, if the prices `v` turn out right. -/
noncomputable def room (P : Market Φ ℝ) (n : ℕ) (v : Φ → ℝ) : ℝ :=
  β + ∑ i ∈ Finset.range n, worth (T P i) (v - P i)

/-- The least that is left, over all possible prices. -/
noncomputable def slack (P : Market Φ ℝ) (n : ℕ) : ℝ := sInf (room β T P n '' K n)

/-- By how much the trade of day `n` may exceed the budget. -/
noncomputable def overdraft (P : Market Φ ℝ) (n : ℕ) : ℝ :=
  sSup ((fun v => max 0 (-(room β T P n v + worth (T P n) (v - P n)))) '' K n)

/-- The budget has not been used up before day `n`. -/
def Solvent (P : Market Φ ℝ) (n : ℕ) : Prop := ∀ m < n, ∀ v ∈ K m, 0 < room β T P (m + 1) v

open Classical in
/-- The trader with the budget `β`. It scales down a trade that may exceed the budget, and stops
once the original trader would have used up the budget. -/
noncomputable def budgeted (P : Market Φ ℝ) : Trader Φ ℝ := fun n =>
  if Solvent K β T P n then
    (slack K β T P n / (slack K β T P n + overdraft K β T P n)) • T P n else 0

variable {K β T}

theorem room_succ (P : Market Φ ℝ) (n : ℕ) (v : Φ → ℝ) :
    room β T P (n + 1) v = room β T P n v + worth (T P n) (v - P n) := by
  rw [room, room, Finset.sum_range_succ, add_assoc]

theorem room_congr (hT : IsCausal T) {P Q : Market Φ ℝ} {n : ℕ} (h : ∀ i < n, P i = Q i) :
    room β T P n = room β T Q n := by
  funext v
  simp only [room]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  have hin := Finset.mem_range.mp hi
  rw [hT P Q i fun j hj => h j (by omega), h i hin]

theorem solvent_congr (hT : IsCausal T) {P Q : Market Φ ℝ} {n : ℕ} (h : ∀ i < n, P i = Q i) :
    Solvent K β T P n ↔ Solvent K β T Q n := by
  refine forall₂_congr fun m hm => ?_
  rw [room_congr hT fun i hi => h i (by omega)]

/-- The budgeted trader does not foresee prices or what will be possible. -/
theorem budgeted_congr (hT : IsCausal T) {K' : ℕ → Set (Φ → ℝ)} {P Q : Market Φ ℝ} {n : ℕ}
    (h : ∀ i ≤ n, P i = Q i) (hK : ∀ i ≤ n, K i = K' i) :
    budgeted K β T P n = budgeted K' β T Q n := by
  have h1 : room β T P n = room β T Q n := room_congr hT fun i hi => h i hi.le
  have h2 : Solvent K β T P n ↔ Solvent K' β T Q n := by
    rw [solvent_congr hT fun i hi => h i hi.le]
    exact forall₂_congr fun m hm => by rw [hK m hm.le]
  have h3 : slack K β T P n = slack K' β T Q n := by rw [slack, slack, h1, hK n le_rfl]
  have h4 : overdraft K β T P n = overdraft K' β T Q n := by
    rw [overdraft, overdraft, h1, hK n le_rfl, hT P Q n h, h n le_rfl]
  unfold budgeted
  rw [propext h2, h3, h4, hT P Q n h]

theorem room_continuous (hT : Rule T) (n : ℕ) :
    Continuous fun x : Market Φ ℝ × (Φ → ℝ) => room β T x.1 n x.2 := by
  have h := hT.continuous
  simp only [room]
  fun_prop

theorem room_continuous_right (hT : Rule T) (P : Market Φ ℝ) (n : ℕ) :
    Continuous (room β T P n) := by
  simpa only [Function.comp_def] using
    (room_continuous (β := β) hT n).comp (Continuous.prodMk_right P)

/-- By how much today's trade may exceed the budget, if the prices `v` turn out right. -/
theorem excess_continuous (hT : Rule T) (n : ℕ) : Continuous fun x : Market Φ ℝ × (Φ → ℝ) =>
    max 0 (-(room β T x.1 n x.2 + worth (T x.1 n) (x.2 - x.1 n))) := by
  have h1 := room_continuous (β := β) hT n
  have h2 := hT.continuous n
  fun_prop

theorem slack_continuous (hT : Rule T) {n : ℕ} (hK : IsCompact (K n)) :
    Continuous fun P => slack K β T P n :=
  hK.continuous_sInf (f := fun P v => room β T P n v) (room_continuous hT n)

theorem overdraft_continuous (hT : Rule T) {n : ℕ} (hK : IsCompact (K n)) :
    Continuous fun P => overdraft K β T P n :=
  hK.continuous_sSup (f := fun P v => max 0 (-(room β T P n v + worth (T P n) (v - P n))))
    (excess_continuous hT n)

theorem slack_pos (hT : Rule T) (hβ : 0 < β) (hanti : Antitone K) {n : ℕ} (hK : IsCompact (K n))
    (hne : (K n).Nonempty) {P : Market Φ ℝ} (h : Solvent K β T P n) : 0 < slack K β T P n := by
  obtain ⟨v, hv, heq⟩ := (hK.image (room_continuous_right hT P n)).sInf_mem (hne.image _)
  rw [slack, ← heq]
  cases n with
  | zero => simpa [room] using hβ
  | succ m => exact h m m.lt_succ_self v (hanti m.le_succ hv)

theorem slack_le (hT : Rule T) {n : ℕ} (hK : IsCompact (K n)) (P : Market Φ ℝ) {v : Φ → ℝ}
    (hv : v ∈ K n) : slack K β T P n ≤ room β T P n v :=
  csInf_le (hK.image (room_continuous_right hT P n)).bddBelow (mem_image_of_mem _ hv)

theorem le_overdraft (hT : Rule T) {n : ℕ} (hK : IsCompact (K n)) (P : Market Φ ℝ) {v : Φ → ℝ}
    (hv : v ∈ K n) :
    max 0 (-(room β T P n v + worth (T P n) (v - P n))) ≤ overdraft K β T P n := by
  have hcont : Continuous fun v => max 0 (-(room β T P n v + worth (T P n) (v - P n))) := by
    simpa only [Function.comp_def] using
      (excess_continuous (β := β) hT n).comp (Continuous.prodMk_right P)
  exact le_csSup (hK.image hcont).bddAbove (mem_image_of_mem _ hv)

theorem budgeted_of_solvent (hT : Rule T) (hβ : 0 < β) (hanti : Antitone K)
    (hK : ∀ n, IsCompact (K n)) (hne : ∀ n, (K n).Nonempty) {P : Market Φ ℝ} {n : ℕ}
    (h : Solvent K β T P (n + 1)) : budgeted K β T P n = T P n := by
  have h1 : Solvent K β T P n := fun m hm => h m (by omega)
  have h2 : overdraft K β T P n = 0 := by
    have h3 : (fun v => max 0 (-(room β T P n v + worth (T P n) (v - P n)))) '' K n = {0} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        have h4 := h n n.lt_succ_self v hv
        rw [room_succ] at h4
        exact max_eq_left (by linarith)
      · rintro _ rfl
        obtain ⟨v, hv⟩ := hne n
        have h4 := h n n.lt_succ_self v hv
        rw [room_succ] at h4
        exact ⟨v, hv, max_eq_left (by linarith)⟩
    rw [overdraft, h3, csSup_singleton]
  rw [budgeted, ite_eq_left h1, h2, add_zero,
    div_self (slack_pos hT hβ hanti (hK n) (hne n) h1).ne', one_smul]

theorem budgeted_bounded (hT : Rule T) (hβ : 0 < β) (hanti : Antitone K)
    (hK : ∀ n, IsCompact (K n)) (hne : ∀ n, (K n).Nonempty) (P : Market Φ ℝ) (N : ℕ) :
    ∀ v ∈ K N, -β ≤ ∑ i ∈ Finset.range (N + 1), worth (budgeted K β T P i) (v - P i) := by
  -- While the original trader has budget left, the trades of both agree, and today's is scaled.
  have hopen : ∀ n, Solvent K β T P n → ∀ v ∈ K n,
      -β ≤ ∑ i ∈ Finset.range (n + 1), worth (budgeted K β T P i) (v - P i) := fun n h v hv => by
    have h1 : ∑ i ∈ Finset.range n, worth (budgeted K β T P i) (v - P i) =
        ∑ i ∈ Finset.range n, worth (T P i) (v - P i) := Finset.sum_congr rfl fun i hi => by
      rw [budgeted_of_solvent hT hβ hanti hK hne fun m hm =>
        h m (by have := Finset.mem_range.mp hi; omega)]
    have hm := slack_pos hT hβ hanti (hK n) (hne n) h
    have hA := slack_le (β := β) hT (hK n) P hv
    have hd := le_overdraft (β := β) hT (hK n) P hv
    have hd0 := (le_max_left _ _).trans hd
    have hd1 := (le_max_right _ _).trans hd
    rw [Finset.sum_range_succ, h1, budgeted, ite_eq_left h, map_smul, smul_apply, smul_eq_mul]
    have hroom : room β T P n v = β + ∑ i ∈ Finset.range n, worth (T P i) (v - P i) := rfl
    set m := slack K β T P n
    set d := overdraft K β T P n
    set A := room β T P n v
    set x := worth (T P n) (v - P n)
    have hmd : 0 < m + d := by linarith
    suffices h2 : 0 ≤ A + m / (m + d) * x by linarith
    have h3 : A + m / (m + d) * x = (A * (m + d) + m * x) / (m + d) := by
      field_simp
    rw [h3]
    refine div_nonneg ?_ hmd.le
    nlinarith [mul_nonneg hm.le (by linarith : 0 ≤ d + (A + x)), mul_nonneg hd0 (sub_nonneg.mpr hA)]
  induction N with
  | zero => exact hopen 0 fun m hm => absurd hm (Nat.not_lt_zero m)
  | succ N ih =>
    intro v hv
    by_cases h : Solvent K β T P (N + 1)
    · exact hopen _ h v hv
    · rw [Finset.sum_range_succ, budgeted, ite_eq_right h, map_zero, zero_apply, add_zero]
      exact ih v (hanti N.le_succ hv)

end Budget

/-! ## §3. The market -/

section Market

variable {K : ℕ → Set (Φ → ℝ)}

/-- The prices `h` of the days before `n`, continued with today's prices `p`. -/
def extend {n : ℕ} (h : Fin n → Φ → ℝ) (p : Φ → ℝ) : Market Φ ℝ := fun s =>
  if hs : s < n then h ⟨s, hs⟩ else p

theorem extend_of_lt {n : ℕ} (h : Fin n → Φ → ℝ) (p : Φ → ℝ) {s : ℕ} (hs : s < n) :
    extend h p s = h ⟨s, hs⟩ := dite_eq_left hs

theorem extend_self {n : ℕ} (h : Fin n → Φ → ℝ) (p : Φ → ℝ) : extend h p n = p :=
  dite_eq_right (lt_irrefl n)

theorem extend_continuous {n : ℕ} (h : Fin n → Φ → ℝ) : Continuous (extend h) :=
  continuous_pi fun s => by
    unfold extend
    split_ifs
    exacts [continuous_const, continuous_id]

theorem extend_prices (P : Market Φ ℝ) (n : ℕ) :
    ∀ i ≤ n, extend (fun s : Fin n => P s) (P n) i = P i := fun i hi => by
  rcases hi.lt_or_eq with h | rfl
  exacts [extend_of_lt _ _ h, extend_self _ _]

/-- Trader `k` on the list, which starts on day `k`. -/
noncomputable def late (enum : ℕ → ExprStrategy Φ ℝ) (k : ℕ) (P : Market Φ ℝ) : Trader Φ ℝ :=
  shiftTrader k ((enum k).toTrader P)

theorem late_rule (enum : ℕ → ExprStrategy Φ ℝ) (k : ℕ) : Rule (late enum k) :=
  rule_of_strategy (enum k) k

/-- All traders on the list together, each on every budget. -/
noncomputable def firm (K : ℕ → Set (Φ → ℝ)) (enum : ℕ → ExprStrategy Φ ℝ) (P : Market Φ ℝ) :
    Trader Φ ℝ :=
  tradingFirmTrader (fun k => late enum k P)
    (fun k b => budgeted K ((b + 1 : ℕ) : ℝ) (late enum k) P) (EfficiencyClass.l1Cutoff enum)

/-- Today's prices are such that all traders together gain nothing, whatever average over the
plausible worlds turns out right. -/
noncomputable def coherentMarket {World : Type*} (eval : World → Φ → ℝ) (W : ℕ → Set World)
    (enum : ℕ → ExprStrategy Φ ℝ) : Market Φ ℝ :=
  follow fun n h => unbeatable (outlook eval (W n)) fun p =>
    worth (firm (fun n => outlook eval (W n)) enum (extend h p) n)

theorem firm_congr {K' : ℕ → Set (Φ → ℝ)} (enum : ℕ → ExprStrategy Φ ℝ) {P Q : Market Φ ℝ} {n : ℕ}
    (h : ∀ i ≤ n, P i = Q i) (hK : ∀ i ≤ n, K i = K' i) : firm K enum P n = firm K' enum Q n := by
  simp only [firm, tradingFirmTrader]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : late enum k P n = late enum k Q n := (late_rule enum k).causal P Q n h
  rw [h1]
  refine congrArg (· + _) (Finset.sum_congr rfl fun b _ => ?_)
  rw [budgeted_congr (late_rule enum k).causal h hK]

/-- **Nobody Has to Know the Future**: the prices of day `n` depend only on the worlds that are
plausible on the days up to `n`. -/
theorem coherentMarket_congr {World : Type*} (eval : World → Φ → ℝ) {W W' : ℕ → Set World}
    (enum : ℕ → ExprStrategy Φ ℝ) {n : ℕ} (h : ∀ i ≤ n, W i = W' i) :
    coherentMarket eval W enum n = coherentMarket eval W' enum n :=
  follow_congr fun m hm => by
    funext q
    rw [h m hm]
    refine congrArg _ (funext fun p => ?_)
    rw [firm_congr enum (fun _ _ => rfl) fun i hi => by rw [h i (hi.trans hm)]]

theorem budgeted_continuous {β : ℝ} {T : Market Φ ℝ → Trader Φ ℝ} (hT : Rule T) (hβ : 0 < β)
    (hanti : Antitone K) {n : ℕ} (hK : IsCompact (K n)) (hne : (K n).Nonempty)
    (h : Fin n → Φ → ℝ) (v : Φ → ℝ) :
    Continuous fun p => worth (budgeted K β T (extend h p) n) (v - p) := by
  have hiff : ∀ p, Solvent K β T (extend h p) n ↔ Solvent K β T (extend h 0) n := fun p =>
    solvent_congr hT.causal fun i hi => by rw [extend_of_lt _ _ hi, extend_of_lt _ _ hi]
  by_cases hs : Solvent K β T (extend h 0) n
  · have h1 := (slack_continuous (β := β) hT hK).comp (extend_continuous h)
    have h2 := (overdraft_continuous (β := β) hT hK).comp (extend_continuous h)
    have h3 := (hT.continuous n).comp ((extend_continuous h).prodMk (continuous_const (y := v)))
    simp only [Function.comp_def, extend_self] at h1 h2 h3
    have h4 : ∀ p, slack K β T (extend h p) n + overdraft K β T (extend h p) n ≠ 0 := fun p => by
      obtain ⟨u, hu⟩ := hne
      have h5 := (le_max_left _ _).trans (le_overdraft (β := β) hT hK (extend h p) hu)
      have h6 := slack_pos hT hβ hanti hK ⟨u, hu⟩ ((hiff p).mpr hs)
      linarith
    refine (Continuous.fun_mul (h1.div₀ (h1.fun_add h2) h4) h3).congr fun p => ?_
    rw [budgeted, ite_eq_left ((hiff p).mpr hs), map_smul, smul_apply, smul_eq_mul]
  · refine continuous_const.congr (f := fun _ => 0) fun p => ?_
    rw [budgeted, ite_eq_right fun h' => hs ((hiff p).mp h'), map_zero, zero_apply]

theorem firm_continuous (hanti : Antitone K) (hK : ∀ n, IsCompact (K n))
    (hne : ∀ n, (K n).Nonempty) (enum : ℕ → ExprStrategy Φ ℝ) {n : ℕ} (h : Fin n → Φ → ℝ)
    (v : Φ → ℝ) : Continuous fun p => worth (firm K enum (extend h p) n) (v - p) := by
  have h1 : ∀ k, Continuous fun p => worth (late enum k (extend h p) n) (v - p) := fun k => by
    have h3 := ((late_rule enum k).continuous n).comp
      ((extend_continuous h).prodMk (continuous_const (y := v)))
    simpa only [Function.comp_def, extend_self] using h3
  have h2 : ∀ k b : ℕ, Continuous fun p =>
      worth (budgeted K ((b + 1 : ℕ) : ℝ) (late enum k) (extend h p) n) (v - p) := fun k b =>
    budgeted_continuous (late_rule enum k) (by positivity) hanti (hK n) (hne n) h v
  simp only [firm, tradingFirmTrader, map_sum, map_add, map_smul, FunLike.coe_sum,
    Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
  fun_prop

variable {World : Type*} {eval : World → Φ → ℝ} {W : ℕ → Set World}

/-- On every day the prices are averages over the plausible worlds, and all traders together gain
nothing. -/
theorem coherentMarket_spec (heval : ∀ w φ, eval w φ ∈ Icc (0 : ℝ) 1) (hanti : Antitone W)
    (hne : ∀ n, (W n).Nonempty) (enum : ℕ → ExprStrategy Φ ℝ) (n : ℕ) :
    coherentMarket eval W enum n ∈ outlook eval (W n) ∧ ∀ v ∈ outlook eval (W n),
      worth (firm (fun n => outlook eval (W n)) enum (coherentMarket eval W enum) n)
        (v - coherentMarket eval W enum n) ≤ 0 := by
  have hspec := unbeatable_spec (outlook_compact heval) outlook_convex (outlook_nonempty (hne n))
    fun v _ => (firm_continuous (fun _ _ h => outlook_mono eval (hanti h))
      (fun _ => outlook_compact heval) (fun n => outlook_nonempty (hne n)) enum
      (fun s : Fin n => coherentMarket eval W enum s) v).continuousOn
  have h1 : coherentMarket eval W enum n = unbeatable (outlook eval (W n)) fun p =>
      worth (firm (fun n => outlook eval (W n)) enum
        (extend (fun s : Fin n => coherentMarket eval W enum s) p) n) := by
    rw [coherentMarket, follow, tape_eq]
  rw [← h1] at hspec
  rwa [firm_congr enum (extend_prices _ n) fun _ _ => rfl] at hspec

end Market

/-! ## §4. The logical induction criterion -/

section Criterion

variable {World : Type*} {eval : World → Φ → ℝ}

/-- The averages over the plausible worlds, taken as worlds themselves. -/
def averages (eval : World → Φ → ℝ) (W : WorldStream World) : WorldStream (Φ → ℝ) where
  atDay n := outlook eval (W.atDay n)
  anti _ _ h := outlook_mono eval (W.anti h)

theorem worldProfit_eq (P : Market Φ ℝ) (eval : World → Φ → ℝ) (T : Trader Φ ℝ) (w : World)
    (N : ℕ) : worldProfit P eval T w N =
      ∑ i ∈ Finset.range (N + 1), worth (T i) (eval w - P i) :=
  Finset.sum_congr rfl fun i _ => portfolioProfit_eq P eval (T i) w i

/-- A trader that exploits a market in the plausible worlds does so in their averages. -/
theorem exploits_averages {W : WorldStream World} {P : Market Φ ℝ} {T : Trader Φ ℝ}
    (h : ExploitsStream W eval P T) : ExploitsStream (averages eval W) id P T := by
  obtain ⟨⟨B, hB⟩, hhi⟩ := h
  refine ⟨⟨B, fun N v hv => ?_⟩, fun M => ?_⟩
  · have h1 := price_le_of_worlds (c := -worth (∑ i ∈ Finset.range (N + 1), T i))
      (r := B - ∑ i ∈ Finset.range (N + 1), worth (T i) (P i)) (fun w hw => by
        have h2 := hB N w hw
        rw [worldProfit_eq] at h2
        simp only [map_sub, Finset.sum_sub_distrib] at h2
        rw [neg_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
        linarith) hv
    rw [neg_apply, map_sum, FunLike.coe_sum, Finset.sum_apply] at h1
    rw [worldProfit_eq]
    simp only [map_sub, Finset.sum_sub_distrib, id]
    linarith
  · obtain ⟨N, w, hw, hgt⟩ := hhi M
    exact ⟨N, eval w, subset_closedConvexHull (mem_image_of_mem _ hw), hgt⟩

/-- **A Logical Inductor That Is Coherent on Every Day**: for every efficiency class there are
prices that no trader of the class exploits, and that are averages over the plausible worlds on
every day. -/
theorem exists_coherent_inductor (heval : ∀ w φ, eval w φ ∈ Icc (0 : ℝ) 1) {W : WorldStream World}
    (hne : ∀ n, (W.atDay n).Nonempty) (E : EfficiencyClass Φ ℝ) :
    ∃ P : Market Φ ℝ, (∀ n, P n ∈ outlook eval (W.atDay n)) ∧
      IsLogicalInductorStream W eval (E.toTraderClass P) P := by
  obtain ⟨enum, hcover⟩ := E.countable_cover
  have hanti : Antitone W.atDay := fun _ _ h => W.anti h
  have hspec := coherentMarket_spec heval hanti hne enum
  set P := coherentMarket eval W.atDay enum with hP
  refine ⟨P, fun n => (hspec n).1, fun T hT hexp => ?_⟩
  have h01 : ∀ n, ∀ v ∈ outlook eval (W.atDay n), ∀ φ, 0 ≤ v φ ∧ v φ ≤ 1 := fun n v hv φ =>
    outlook_mem heval hv φ
  refine EfficiencyClass.lia_is_logical_inductor_of_efficiencyClass_clean E (P := P)
    (W := averages eval W) (eval := id) enum hcover (fun n φ => h01 n _ (hspec n).1 φ)
    (fun v hv φ => h01 0 v hv φ)
    (fun k b => budgeted (averages eval W).atDay ((b + 1 : ℕ) : ℝ) (late enum k) P)
    (fun k b => ⟨fun n h => ?_, fun N v hv => ?_⟩) (fun k b n hn => ?_) (fun n v hv => ?_)
    T hT (exploits_averages hexp)
  · refine budgeted_of_solvent (late_rule enum k) (by positivity)
      (fun _ _ h => (averages eval W).anti h) (fun _ => outlook_compact heval)
      (fun n => outlook_nonempty (hne n)) fun m hm v hv => ?_
    have h1 := h m (by omega) v hv
    rw [worldProfit_eq] at h1
    change _ < ∑ i ∈ Finset.range (m + 1), worth (late enum k P i) (v - P i) at h1
    rw [room]
    linarith
  · rw [worldProfit_eq]
    exact budgeted_bounded (late_rule enum k) (by positivity)
      (fun _ _ h => (averages eval W).anti h) (fun _ => outlook_compact heval)
      (fun n => outlook_nonempty (hne n)) P N v hv
  · have h1 : late enum k P n = 0 := ite_eq_right (not_le.mpr hn)
    simp only [budgeted, h1, smul_zero, ite_self]
  · have h1 := (hspec n).2 v hv
    rw [dayProfit, portfolioProfit_eq]
    exact h1.trans (by positivity)

end Criterion

end Rati.LogicalInduction.Coherent
