/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Thinking
import Rati.Math.Unbeatable
import Mathlib.Data.Rat.Denumerable

/-!
# Many Open Questions at Once

`Thinking` keeps a price on one open question. Here any number of questions are open at the same
time, and they may have to do with each other. The prices of a day are one point `p` in a space of
possible prices, and what is still possible on day `t` is a compact convex set `K t`. In the main
example, `outlook eval (W t)`, it consists of the averages over the worlds that have not been ruled
out. Something is learned when the set shrinks. It does not matter whether a world is ruled out by
an observation or by a proof.

* **`earned_le`**: there are prices in `K t` for every day `t` that no watched strategy can exploit,
  where a strategy may hold any portfolio of all claims together. They are chosen without knowing
  what will be learned (`openPrices_congr`).
* **`claim_movement_le`**: all squared changes of the price of a watched claim add up to at most a
  constant. This does not depend on the number of days, or on how many other questions are open.
* **`exists_final_prices`**: the prices of all claims converge together, and what they converge to
  is an average over the worlds that are never ruled out.
* **`price_eq_of_worlds`**, **`price_le_of_worlds`**: a linear relation between claims that holds in
  all worlds that are left holds for the prices, from the same day on.
* **`rebet_gain`**, **`bayes_on_average`**: evidence `B` for a claim `A` is itself a claim with a
  price. When `B` turns out true, Bayes' rule asks that the new price of `A` is the old price of
  `A ∧ B` over the old price of `B`. The prices need not follow it on a single day. But a watched
  signal finds no direction in which they keep departing from it. A departure counts in proportion
  to the old price of `B`, so little is said about evidence that comes as a surprise.

So Bayes' rule is not put in for the changes from one day to the next. It comes out on average, for
those departures that somebody on the list can foresee.

## What is not covered

The prices are shown to exist, and are not computed.
-/

namespace Rati.Market

open scoped BigOperators Topology
open Set Filter

/-! ## §1. Prices, portfolios and strategies -/

section Setting

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A strategy says which portfolio to hold until the next day, given the prices of all earlier days
and today's prices. A portfolio is given by its value at any prices. -/
abbrev Strategy (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :=
  (t : ℕ) → (Fin t → E) → E → E →L[ℝ] ℝ

/-- Within `K`, the strategy gains or loses at most `1` a day, and what it gains varies continuously
with today's prices. -/
structure Strategy.Smooth (K : Set E) (σ : Strategy E) : Prop where
  abs_le : ∀ t h, ∀ p ∈ K, ∀ v ∈ K, |σ t h p (v - p)| ≤ 1
  continuous : ∀ t h, ∀ v ∈ K, ContinuousOn (fun p => σ t h p (v - p)) K

/-- What the strategy gains from day `t` to the next day, at the prices `P`. -/
def gain (σ : Strategy E) (P : ℕ → E) (t : ℕ) : ℝ :=
  σ t (fun s => P s) (P t) (P (t + 1) - P t)

/-- What the strategy has gained before day `n`. -/
def earned (σ : Strategy E) (P : ℕ → E) (n : ℕ) : ℝ := ∑ t ∈ Finset.range n, gain σ P t

/-- The sum of its squared gains before day `n`. -/
def turnover (σ : Strategy E) (P : ℕ → E) (n : ℕ) : ℝ := ∑ t ∈ Finset.range n, gain σ P t ^ 2

/-- The prices of the days before `t`, if a rule sets the prices of each day. -/
def tape (f : (t : ℕ) → (Fin t → E) → E) : (t : ℕ) → Fin t → E
  | 0 => Fin.elim0
  | t + 1 => Fin.snoc (tape f t) (f t (tape f t))

/-- The prices of day `t`, if a rule sets the prices of each day. -/
def follow (f : (t : ℕ) → (Fin t → E) → E) (t : ℕ) : E := f t (tape f t)

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
theorem tape_eq (f : (t : ℕ) → (Fin t → E) → E) (t : ℕ) :
    tape f t = fun s : Fin t => follow f s := by
  induction t with
  | zero => exact funext fun s => s.elim0
  | succ t ih =>
    funext s
    rw [tape]
    refine Fin.lastCases ?_ (fun s => ?_) s
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc, ih]
      rfl

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
/-- The prices of day `t` depend only on the rules for the days up to `t`. -/
theorem follow_congr {f g : (t : ℕ) → (Fin t → E) → E} {t : ℕ} (h : ∀ s ≤ t, f s = g s) :
    follow f t = follow g t := by
  have htape : ∀ s ≤ t, tape f s = tape g s := fun s => by
    induction s with
    | zero => exact fun _ => rfl
    | succ s ih =>
      intro hs
      simp only [tape]
      rw [ih (by omega), h s (by omega)]
  rw [follow, follow, htape t le_rfl, h t le_rfl]

end Setting

/-! ## §2. Prices for all questions together -/

section Existence

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {I : Type*}

/-- Wealth of the traders at the start of day `t`, if today's prices are `p`. -/
def fortune (share η : I → ℝ) (σ : I → Strategy E) : (t : ℕ) → (Fin t → E) → E → I → ℝ
  | 0, _, _ => share
  | t + 1, h, p => fun i =>
    let q := h (Fin.last t)
    fortune share η σ t (Fin.init h) q i * (1 + η i * σ i t (Fin.init h) q (p - q))

/-- The portfolio of all traders together at the prices `p`. -/
def holdings (members : ℕ → Finset I) (share η : I → ℝ) (σ : I → Strategy E) (t : ℕ)
    (h : Fin t → E) (p : E) : E →L[ℝ] ℝ :=
  ∑ i ∈ members t, (fortune share η σ t h p i * η i) • σ i t h p

open Classical in
/-- Prices in `K` at which the demand gains nothing, whatever prices in `K` come next. -/
noncomputable def unbeatable (K : Set E) (D : E → E →L[ℝ] ℝ) : E :=
  if h : ∃ p ∈ K, ∀ v ∈ K, D p (v - p) ≤ 0 then h.choose else 0

/-- The prices of each day, chosen such that the traders gain nothing together whatever prices in
`K t` come next. -/
noncomputable def openPrices (K : ℕ → Set E) (members : ℕ → Finset I) (share η : I → ℝ)
    (σ : I → Strategy E) : ℕ → E :=
  follow fun t h => unbeatable (K t) (holdings members share η σ t h)

theorem fortune_congr {share η : I → ℝ} {σ σ' : I → Strategy E} {t : ℕ}
    (hσ : ∀ s < t, ∀ i, σ i s = σ' i s) (h : Fin t → E) :
    fortune share η σ t h = fortune share η σ' t h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p i
    simp only [fortune]
    rw [ih fun s hs => hσ s (by omega), hσ t t.lt_succ_self i]

/-- **Nobody Has to Know the Future**: the prices of day `t` depend only on what is possible on the
days up to `t`, and on what the strategies do up to then. So what is learned next, and what the
strategies do next, may be chosen after looking at the prices. -/
theorem openPrices_congr {K K' : ℕ → Set E} {members members' : ℕ → Finset I} {share η : I → ℝ}
    {σ σ' : I → Strategy E} {t : ℕ} (hK : ∀ s ≤ t, K s = K' s)
    (hm : ∀ s ≤ t, members s = members' s) (hσ : ∀ s ≤ t, ∀ i, σ i s = σ' i s) :
    openPrices K members share η σ t = openPrices K' members' share η σ' t :=
  follow_congr fun s hs => by
    have h1 : holdings members share η σ s = holdings members' share η σ' s := by
      funext h p
      simp only [holdings]
      rw [hm s hs, fortune_congr fun r hr => hσ r (by omega)]
      simp only [hσ s hs]
    rw [hK s hs, h1]

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

theorem unbeatable_spec {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {D : E → E →L[ℝ] ℝ} (hD : ∀ v ∈ K, ContinuousOn (fun p => D p (v - p)) K) :
    unbeatable K D ∈ K ∧ ∀ v ∈ K, D (unbeatable K D) (v - unbeatable K D) ≤ 0 := by
  have hex : ∃ p ∈ K, ∀ v ∈ K, D p (v - p) ≤ 0 :=
    Rati.Math.exists_unbeatable hK hconv hne (D := fun p => (D p : E →ₗ[ℝ] ℝ)) hD
  rw [unbeatable, dite_eq_left hex]
  exact hex.choose_spec

omit [ContinuousSMul ℝ E] [T2Space E] in
theorem fortune_continuous (share η : I → ℝ) (σ : I → Strategy E) (t : ℕ) (h : Fin t → E) (i : I) :
    Continuous fun p => fortune share η σ t h p i := by
  cases t with
  | zero => exact continuous_const
  | succ t =>
    simp only [fortune]
    fun_prop

/-- **No Watched Strategy Can Exploit the Prices of All Questions Together**: let `K t` be compact
convex sets that can only shrink, and consider traders with smooth strategies, positive shares that
add up to at most `1` at any time, and stakes `η i ≤ 1 / 2`. The prices `openPrices` lie in `K t` on
every day `t`, and trader `i` earns at most `log (1 / share i) / η i` plus `η i` times its squared
gains. Traders may join over time, and hold nothing before. -/
theorem earned_le {K : ℕ → Set E} (hanti : Antitone K) (hK : ∀ t, IsCompact (K t))
    (hconv : ∀ t, Convex ℝ (K t)) (hne : ∀ t, (K t).Nonempty)
    {members : ℕ → Finset I} (hmono : Monotone members) {share η : I → ℝ} {σ : I → Strategy E}
    (hs : ∀ i, 0 < share i) (hs1 : ∀ t, ∑ i ∈ members t, share i ≤ 1)
    (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / 2) (hσ : ∀ i, (σ i).Smooth (K 0))
    (hsilent : ∀ t, ∀ i ∉ members t, ∀ h p, σ i t h p = 0) :
    (∀ t, openPrices K members share η σ t ∈ K t) ∧
    ∀ i m, i ∈ members m → ∀ n,
      earned (σ i) (openPrices K members share η σ) n ≤ Real.log (1 / share i) / η i +
        η i * turnover (σ i) (openPrices K members share η σ) n := by
  have hsub : ∀ t, K t ⊆ K 0 := fun t => hanti (Nat.zero_le t)
  have hquote : ∀ t h, unbeatable (K t) (holdings members share η σ t h) ∈ K t ∧
      ∀ v ∈ K t, holdings members share η σ t h
        (unbeatable (K t) (holdings members share η σ t h))
        (v - unbeatable (K t) (holdings members share η σ t h)) ≤ 0 := fun t h => by
    refine unbeatable_spec (hK t) (hconv t) (hne t) fun v hv => ?_
    simp only [holdings, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    exact continuousOn_finsetSum _ fun i _ =>
      ((fortune_continuous share η σ t h i).continuousOn.mul continuousOn_const).mul
        (((hσ i).continuous t h v (hsub t hv)).mono (hsub t))
  set P := openPrices K members share η σ with hP
  have hPt : ∀ t, P t = unbeatable (K t) (holdings members share η σ t fun s => P s) := fun t => by
    rw [hP, openPrices, follow, tape_eq]
  have hmem : ∀ t, P t ∈ K t := fun t => by
    rw [hPt]
    exact (hquote t _).1
  refine ⟨hmem, fun i m hi n => ?_⟩
  have hw : ∀ t, fortune share η σ t (fun s => P s) (P t) =
      capital share η (fun t i => gain (σ i) P t) t := fun t => by
    induction t with
    | zero => funext i; simp [fortune, capital]
    | succ t ih =>
      funext i
      rw [capital, Finset.prod_range_succ, ← mul_assoc]
      exact congrArg (· * (1 + η i * gain (σ i) P t)) (congrFun ih i)
  refine gain_le hmono hs hs1 hη (x := fun t i => gain (σ i) P t)
    (fun t i => (hσ i).abs_le t _ _ (hsub t (hmem t)) _ (hsub _ (hmem (t + 1))))
    (fun t i hi => by simp only [gain, hsilent t i hi, zero_apply])
    (fun t => ?_) hi n
  have h1 := (hquote t fun s => P s).2 (P (t + 1)) (hanti t.le_succ (hmem (t + 1)))
  rw [← hPt] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [holdings, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul]
  rw [hw t]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

end Existence

/-! ## §3. One claim among many -/

section Claims

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {K : Set E}
  {c : E →L[ℝ] ℝ} {P : ℕ → E}

/-- A claim is anything with a value between `0` and `1` that is linear in the prices. -/
def IsClaim (K : Set E) (c : E →L[ℝ] ℝ) : Prop := ∀ v ∈ K, c v ∈ Icc (0 : ℝ) 1

/-- All squared changes of the price of a claim before day `n`. -/
def moved (c : E →L[ℝ] ℝ) (P : ℕ → E) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, (c (P (t + 1)) - c (P t)) ^ 2

/-- Do with the claim `c` what the plan does with its only question. -/
def on (c : E →L[ℝ] ℝ) (π : Plan) : Strategy E :=
  fun t h p => π t (fun s => (c (h s), none)) (c p) • c

/-- The prices of one claim, as the price of a question that is never answered. -/
private abbrev alone (c : E →L[ℝ] ℝ) (P : ℕ → E) : Pricer := fun t _ => c (P t)

theorem on_apply (c : E →L[ℝ] ℝ) (π : Plan) (t : ℕ) (h : Fin t → E) (p v : E) :
    on c π t h p v = π t (fun s => (c (h s), none)) (c p) * c v := rfl

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  have h := mul_le_mul ha hb (abs_nonneg _) zero_le_one
  rwa [mul_one, ← abs_mul] at h

theorem on_smooth (hc : IsClaim K c) {π : Plan} (hπ : π.Smooth) : (on c π).Smooth K where
  abs_le t h p hp v hv := by
    have h1 := hc p hp
    have h2 := hc v hv
    have h3 : |c (v - p)| ≤ 1 := by
      rw [map_sub]
      exact abs_le.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
    have h4 := hπ.abs_le t (fun s => (c (h s), none)) (c p) h1
    rw [on_apply]
    exact abs_mul_le_one h4 h3
  continuous t h v _ := by
    have h1 : ContinuousOn (fun p => π t (fun s => (c (h s), none)) (c p)) K :=
      (hπ.continuous t _).comp c.continuous.continuousOn hc
    have h2 : ContinuousOn (fun p => c v - c p) K :=
      continuousOn_const.sub c.continuous.continuousOn
    refine (h1.mul h2).congr fun p _ => ?_
    rw [on_apply, map_sub]
    rfl

private theorem diary_alone (t : ℕ) :
    diary (alone c P) (fun _ => none) t = fun s : Fin t => (c (P s), none) := by
  induction t with
  | zero => exact funext fun s => s.elim0
  | succ t ih =>
    funext s
    rw [diary]
    refine Fin.lastCases ?_ (fun s => ?_) s
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc, ih]
      rfl

private theorem gain_on (π : Plan) (t : ℕ) : gain (on c π) P t =
    holds π (alone c P) (fun _ => none) t * (c (P (t + 1)) - c (P t)) := by
  rw [holds, diary_alone, gain, on, smul_apply, smul_eq_mul, map_sub]
  rfl

private theorem earned_on (π : Plan) (n : ℕ) :
    earned (on c π) P n = earnings π (alone c P) (fun _ => none) n :=
  Finset.sum_congr rfl fun t _ => gain_on π t

theorem turnover_on_le (hP : ∀ t, c (P t) ∈ Icc (0 : ℝ) 1) {π : Plan} (hπ : π.Smooth) (n : ℕ) :
    turnover (on c π) P n ≤ moved c P n := by
  refine Finset.sum_le_sum fun t _ => ?_
  rw [gain_on, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    ((sq_le_one_iff_abs_le_one _).mpr (hπ.abs_le t _ _ (hP t)))

/-- **Each Claim Moves a Bounded Amount**: if leaning against the price of a claim earns at most
`L + turnover / 2`, all squared changes of its price add up to at most `2 * L + 1 / 2`. Neither the
number of days nor the number of other claims appears. -/
theorem claim_movement_le (hP : ∀ t, c (P t) ∈ Icc (0 : ℝ) 1) {n : ℕ} {L : ℝ}
    (hL : earned (on c lean) P n ≤ L + 1 / 2 * turnover (on c lean) P n) :
    moved c P n ≤ 2 * L + 1 / 2 := by
  have h1 := turnover_on_le hP lean_smooth n
  rw [earned_on] at hL
  have h2 := movement_le (f := alone c P) (news := fun _ => none) (n := n) (L := L)
    (fun t _ => hP t) (fun t b hb => absurd hb (by simp)) (by
      have h3 : movement (alone c P) (fun _ => none) n = moved c P n := rfl
      rw [h3]
      linarith)
  have h3 : answered (fun _ => none) n = 0 := by simp [answered]
  rw [h3, Nat.cast_zero, zero_add] at h2
  exact h2

/-- If buying low and selling high earns a bounded amount for all rational levels, then the price of
the claim converges. -/
theorem claim_converges (hP : ∀ t, c (P t) ∈ Icc (0 : ℝ) 1)
    (hbound : ∀ a b : ℚ, ∃ C, ∀ n, earned (on c (swing a b)) P n ≤ C) :
    ∃ r, Tendsto (fun t => c (P t)) atTop (𝓝 r) :=
  price_converges (f := alone c P) (news := fun _ => none) (N := 0) (fun t _ => hP t)
    (fun _ _ => rfl) fun a b _ _ _ => by
      obtain ⟨C, hC⟩ := hbound a b
      exact ⟨C, fun n => (earned_on _ n).symm.trans_le (hC n)⟩

end Claims

/-! ## §4. A list of claims and strategies without end -/

section List

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The strategy that does the same from day `k` on, and holds nothing before. -/
def Strategy.since (k : ℕ) (σ : Strategy E) : Strategy E :=
  fun t h p => if k ≤ t then σ t h p else 0

theorem Strategy.Smooth.since {K : Set E} {σ : Strategy E} (hσ : σ.Smooth K) (k : ℕ) :
    (σ.since k).Smooth K where
  abs_le t h p hp v hv := by
    rw [Strategy.since]
    split_ifs
    · exact hσ.abs_le t h p hp v hv
    · simp
  continuous t h v hv := by
    unfold Strategy.since
    split_ifs
    · exact hσ.continuous t h v hv
    · simp only [zero_apply]
      exact continuousOn_const

theorem gain_since (σ : Strategy E) (P : ℕ → E) (k t : ℕ) :
    gain (σ.since k) P t = if k ≤ t then gain σ P t else 0 := by
  rw [gain, Strategy.since]
  split_ifs
  exacts [rfl, zero_apply _]

theorem earned_le_since {K : Set E} {σ : Strategy E} (hσ : σ.Smooth K) {P : ℕ → E}
    (hP : ∀ t, P t ∈ K) (k n : ℕ) : earned σ P n ≤ k + earned (σ.since k) P n := by
  have h : ∀ t, gain σ P t ≤ (if t < k then 1 else 0) + gain (σ.since k) P t := fun t => by
    rw [gain_since]
    split_ifs with h1 h2 h2
    · omega
    · rw [add_zero]
      exact (le_abs_self _).trans (hσ.abs_le t _ _ (hP t) _ (hP (t + 1)))
    · rw [zero_add]
    · omega
  refine (Finset.sum_le_sum fun t _ => h t).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add_left ?_ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card fun t ht => Finset.mem_range.mpr
    (Finset.mem_filter.mp ht).2).trans (Finset.card_range k).le

theorem turnover_since_le (σ : Strategy E) (P : ℕ → E) (k n : ℕ) :
    turnover (σ.since k) P n ≤ turnover σ P n := by
  refine Finset.sum_le_sum fun t _ => ?_
  rw [gain_since]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Prices that are safe from all strategies on a list, at every scale. -/
noncomputable def listPrices (K : ℕ → Set E) (σ : ℕ → Strategy E) : ℕ → E :=
  openPrices K (watched fun t => Finset.range (t + 1)) (scaleShare listShare) scaleStake
    fun x : ℕ × ℕ => (σ x.1).since (max x.1 x.2)

theorem listPrices_congr {K K' : ℕ → Set E} {σ σ' : ℕ → Strategy E} {t : ℕ}
    (hK : ∀ s ≤ t, K s = K' s) (hσ : ∀ s ≤ t, ∀ j, σ j s = σ' j s) :
    listPrices K σ t = listPrices K' σ' t :=
  openPrices_congr hK (fun _ _ => rfl) fun s hs x => by
    funext h p
    simp only [Strategy.since]
    rw [hσ s hs]

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- **Safe from Every Strategy on a List**: strategy `j` earns little from the prices `listPrices`,
for every scale `k`. The prices lie in `K t` on every day `t`. -/
theorem listPrices_spec {K : ℕ → Set E} (hanti : Antitone K) (hK : ∀ t, IsCompact (K t))
    (hconv : ∀ t, Convex ℝ (K t)) (hne : ∀ t, (K t).Nonempty) {σ : ℕ → Strategy E}
    (hσ : ∀ j, (σ j).Smooth (K 0)) :
    (∀ t, listPrices K σ t ∈ K t) ∧
    ∀ j k n : ℕ, earned (σ j) (listPrices K σ) n ≤
      j + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((j + 1) * (j + 2))) +
        1 / 2 ^ (k + 1) * turnover (σ j) (listPrices K σ) n := by
  have hmono : Monotone fun t => Finset.range (t + 1) := fun _ _ hst =>
    Finset.range_mono (by omega)
  obtain ⟨hmem, h⟩ := earned_le hanti hK hconv hne (watched_mono hmono)
    (share := scaleShare listShare) (η := scaleStake)
    (σ := fun x : ℕ × ℕ => (σ x.1).since (max x.1 x.2)) (scaleShare_pos listShare_pos)
    (sum_scaleShare_le listShare_pos fun t => sum_reciprocal_le (t + 1)) scaleStake_mem
    (fun x => (hσ x.1).since _) fun t x hx h p => ite_eq_right fun hle => hx
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
  refine ⟨hmem, fun j k n => ?_⟩
  change ∀ t, listPrices K σ t ∈ K t at hmem
  have h1 := h (j, k) _ (mem_watched hmono (Finset.self_mem_range_succ j) k) n
  rw [scale_cost, listShare, div_div_eq_mul_div, div_one] at h1
  have h2 := earned_le_since (hσ j) (fun t => hanti (Nat.zero_le t) (hmem t)) (max j k) n
  have h3 := mul_le_mul_of_nonneg_left (turnover_since_le (σ j) (listPrices K σ) (max j k) n)
    (scaleStake_mem (j, k)).1.le
  have h4 : scaleStake (j, k) = 1 / 2 ^ (k + 1) := rfl
  have h5 : ((max j k : ℕ) : ℝ) ≤ j + k := by exact_mod_cast max_le (by omega) (by omega)
  change earned ((σ j).since (max j k)) (listPrices K σ) n ≤ _ + scaleStake (j, k) *
    turnover ((σ j).since (max j k)) (listPrices K σ) n at h1
  rw [h4] at h1 h3
  linarith

/-- One list for everything that is watched: the strategies `σ`, and for every claim leaning against
its price, and buying low and selling high at all rational levels. -/
noncomputable def agenda (c : ℕ → E →L[ℝ] ℝ) (σ : ℕ → Strategy E) (n : ℕ) : Strategy E :=
  if n % 3 = 0 then σ (n / 3) else if n % 3 = 1 then on (c (n / 3)) lean else
    let x := (Denumerable.eqv (ℕ × ℚ × ℚ)).symm (n / 3)
    on (c x.1) (swing x.2.1 x.2.2)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
theorem agenda_strategy (c : ℕ → E →L[ℝ] ℝ) (σ : ℕ → Strategy E) (j : ℕ) :
    agenda c σ (3 * j) = σ j := by
  rw [agenda, ite_eq_left (by omega), Nat.mul_div_cancel_left j three_pos]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
theorem agenda_lean (c : ℕ → E →L[ℝ] ℝ) (σ : ℕ → Strategy E) (i : ℕ) :
    agenda c σ (3 * i + 1) = on (c i) lean := by
  rw [agenda, ite_eq_right (by omega), ite_eq_left (by omega), show (3 * i + 1) / 3 = i by omega]

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
theorem agenda_swing (c : ℕ → E →L[ℝ] ℝ) (σ : ℕ → Strategy E) (i : ℕ) (a b : ℚ) :
    agenda c σ (3 * Denumerable.eqv _ (i, a, b) + 2) = on (c i) (swing a b) := by
  rw [agenda, ite_eq_right (by omega), ite_eq_right (by omega),
    show (3 * Denumerable.eqv _ (i, a, b) + 2) / 3 = Denumerable.eqv _ (i, a, b) by omega]
  simp only [Equiv.symm_apply_apply]

/-- **Any Number of Questions May Stay Open**: let claims and smooth strategies be given as lists
without end. For the prices `listPrices K (agenda c σ)`

* all squared changes of the price of claim `i` add up to at most a constant that depends only on
  its place on the list,
* the price of every claim converges,
* strategy `j` earns at most a constant plus `ε` times its squared gains, for every `ε`. The
  constant does not depend on what is learned. -/
theorem many_questions {K : ℕ → Set E} (hanti : Antitone K) (hK : ∀ t, IsCompact (K t))
    (hconv : ∀ t, Convex ℝ (K t)) (hne : ∀ t, (K t).Nonempty) {c : ℕ → E →L[ℝ] ℝ}
    (hc : ∀ i, IsClaim (K 0) (c i)) {σ : ℕ → Strategy E} (hσ : ∀ j, (σ j).Smooth (K 0)) :
    (∀ t, listPrices K (agenda c σ) t ∈ K t) ∧
    (∀ i n : ℕ, moved (c i) (listPrices K (agenda c σ)) n ≤
      6 * i + 5 / 2 + 4 * Real.log (2 * ((3 * i + 2) * (3 * i + 3)))) ∧
    (∀ i, ∃ r, Tendsto (fun t => c i (listPrices K (agenda c σ) t)) atTop (𝓝 r)) ∧
    ∀ j k n : ℕ, earned (σ j) (listPrices K (agenda c σ)) n ≤
      3 * j + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((3 * j + 1) * (3 * j + 2))) +
        1 / 2 ^ (k + 1) * turnover (σ j) (listPrices K (agenda c σ)) n := by
  have hsmooth : ∀ n, (agenda c σ n).Smooth (K 0) := fun n => by
    rw [agenda]
    split_ifs
    exacts [hσ _, on_smooth (hc _) lean_smooth, on_smooth (hc _) (swing_smooth _ _)]
  obtain ⟨hmem, h⟩ := listPrices_spec hanti hK hconv hne hsmooth
  set P := listPrices K (agenda c σ) with hP
  have hunit : ∀ i t, c i (P t) ∈ Icc (0 : ℝ) 1 := fun i t =>
    hc i _ (hanti (Nat.zero_le t) (hmem t))
  have hmoved : ∀ i n : ℕ, moved (c i) P n ≤
      6 * i + 5 / 2 + 4 * Real.log (2 * ((3 * i + 2) * (3 * i + 3))) := fun i n => by
    have h1 := h (3 * i + 1) 0 n
    rw [agenda_lean] at h1
    have h2 : earned (on (c i) lean) P n ≤
        (3 * i + 1 + 2 * Real.log (2 * ((3 * i + 2) * (3 * i + 3)))) +
          1 / 2 * turnover (on (c i) lean) P n := by
      refine h1.trans (le_of_eq ?_)
      push_cast
      ring_nf
    exact (claim_movement_le (hunit i) h2).trans (le_of_eq (by ring))
  refine ⟨hmem, hmoved, fun i => claim_converges (hunit i) fun a b => ?_, fun j k n => ?_⟩
  · have h1 := fun n => h (3 * Denumerable.eqv _ (i, a, b) + 2) 0 n
    rw [agenda_swing] at h1
    refine ⟨_, fun n => (h1 n).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      ((turnover_on_le (hunit i) (swing_smooth _ _) n).trans (hmoved i n)) (by positivity)) _)⟩
  · have h1 := h (3 * j) k n
    rw [agenda_strategy] at h1
    exact_mod_cast h1

end List

/-! ## §5. Prices as averages over the worlds that are left -/

section Worlds

variable {World Φ : Type*} {eval : World → Φ → ℝ} {W : Set World}

/-- The prices that are averages over the worlds in `W`, or limits of such averages. World `w` gives
the claim `φ` the value `eval w φ`. -/
def outlook (eval : World → Φ → ℝ) (W : Set World) : Set (Φ → ℝ) := closedConvexHull ℝ (eval '' W)

theorem outlook_mono (eval : World → Φ → ℝ) : Monotone (outlook eval) := fun _ _ h =>
  (closedConvexHull ℝ).monotone (image_mono h)

theorem outlook_nonempty (h : W.Nonempty) : (outlook eval W).Nonempty :=
  (h.image eval).mono subset_closedConvexHull

theorem outlook_convex : Convex ℝ (outlook eval W) := convex_closedConvexHull

/-- **What Holds in All Worlds Holds for the Prices**: if no world in `W` gives the combination `c`
of claims more than `r`, the prices do not either. -/
theorem price_le_of_worlds {c : (Φ → ℝ) →L[ℝ] ℝ} {r : ℝ} (h : ∀ w ∈ W, c (eval w) ≤ r) {v : Φ → ℝ}
    (hv : v ∈ outlook eval W) : c v ≤ r :=
  closedConvexHull_min (t := {v | c v ≤ r}) (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)
    (convex_halfSpace_le c.toLinearMap.isLinear r) (isClosed_le c.continuous continuous_const) hv

/-- If all worlds in `W` give the combination `c` of claims the value `r`, the prices do so too. -/
theorem price_eq_of_worlds {c : (Φ → ℝ) →L[ℝ] ℝ} {r : ℝ} (h : ∀ w ∈ W, c (eval w) = r) {v : Φ → ℝ}
    (hv : v ∈ outlook eval W) : c v = r := by
  refine le_antisymm (price_le_of_worlds (fun w hw => (h w hw).le) hv) ?_
  have h1 := price_le_of_worlds (c := -c) (r := -r) (fun w hw => by
    rw [neg_apply, h w hw]) hv
  rw [neg_apply] at h1
  linarith

theorem outlook_mem (heval : ∀ w φ, eval w φ ∈ Icc (0 : ℝ) 1) {v : Φ → ℝ}
    (hv : v ∈ outlook eval W) (φ : Φ) : v φ ∈ Icc (0 : ℝ) 1 := by
  have h1 := price_le_of_worlds (c := .proj φ) (r := 1) (fun w _ => (heval w φ).2) hv
  have h2 := price_le_of_worlds (c := -.proj φ) (r := 0) (fun w _ => by
    rw [neg_apply]
    exact neg_nonpos.mpr (heval w φ).1) hv
  rw [neg_apply] at h2
  exact ⟨neg_nonpos.mp h2, h1⟩

theorem outlook_compact (heval : ∀ w φ, eval w φ ∈ Icc (0 : ℝ) 1) : IsCompact (outlook eval W) :=
  (isCompact_univ_pi fun _ : Φ => isCompact_Icc).of_isClosed_subset isClosed_closedConvexHull
    fun _ hv φ _ => outlook_mem heval hv φ

theorem isClaim_proj (heval : ∀ w φ, eval w φ ∈ Icc (0 : ℝ) 1) (φ : Φ) :
    IsClaim (outlook eval W) (.proj φ) := fun _ hv => outlook_mem heval hv φ

/-- **All Prices Settle Together**: if the price of every claim converges, then all prices together
converge to prices `q` that are averages over the worlds left on day `t`, for every `t`. -/
theorem exists_final_prices {W : ℕ → Set World} (hanti : Antitone W) {P : ℕ → Φ → ℝ}
    (hP : ∀ t, P t ∈ outlook eval (W t)) (h : ∀ φ, ∃ r, Tendsto (fun t => P t φ) atTop (𝓝 r)) :
    ∃ q, (∀ t, q ∈ outlook eval (W t)) ∧ Tendsto P atTop (𝓝 q) := by
  choose q hq using h
  have hlim : Tendsto P atTop (𝓝 q) := tendsto_pi_nhds.mpr hq
  exact ⟨q, fun t => isClosed_closedConvexHull.mem_of_tendsto hlim
    (eventually_atTop.mpr ⟨t, fun s hs => outlook_mono eval (hanti hs) (hP s)⟩), hlim⟩

end Worlds

/-! ## §6. Evidence is a claim, too -/

section Evidence

variable {World Φ : Type*} {eval : World → Φ → ℝ}

/-- How much to bet, and in which direction, given the prices of all earlier days and today's. -/
abbrev Signal (Φ : Type*) := (t : ℕ) → (Fin t → Φ → ℝ) → (Φ → ℝ) → ℝ

structure Signal.Smooth (s : Signal Φ) : Prop where
  abs_le : ∀ t h p, |s t h p| ≤ 1
  continuous : ∀ t h, Continuous (s t h)

/-- What the signal says on day `t`. -/
def said (s : Signal Φ) (P : ℕ → Φ → ℝ) (t : ℕ) : ℝ := s t (fun r => P r) (P t)

/-- A bet on what the claim `A` will be worth once `B` has turned out true. On day `t` it holds
`p (B t)` units of `AB t`, the claim that both are true, and owes `p (AB t)` units of `B t`. At
today's prices this costs nothing. -/
def rebet (s : Signal Φ) (B AB : ℕ → Φ) : Strategy (Φ → ℝ) := fun t h p =>
  s t h p • (p (B t) • .proj (AB t) - p (AB t) • .proj (B t))

theorem rebet_apply (s : Signal Φ) (B AB : ℕ → Φ) (t : ℕ) (h : Fin t → Φ → ℝ) (p v : Φ → ℝ) :
    rebet s B AB t h p (v - p) = s t h p * (p (B t) * v (AB t) - p (AB t) * v (B t)) := by
  simp only [rebet, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.sub_apply]
  ring

theorem rebet_smooth {K : Set (Φ → ℝ)} (hK : ∀ v ∈ K, ∀ φ, v φ ∈ Icc (0 : ℝ) 1) {s : Signal Φ}
    (hs : s.Smooth) (B AB : ℕ → Φ) : (rebet s B AB).Smooth K where
  abs_le t h p hp v hv := by
    rw [rebet_apply]
    have h1 : |p (B t) * v (AB t) - p (AB t) * v (B t)| ≤ 1 := by
      obtain ⟨a0, a1⟩ := hK p hp (B t)
      obtain ⟨b0, b1⟩ := hK v hv (AB t)
      obtain ⟨c0, c1⟩ := hK p hp (AB t)
      obtain ⟨d0, d1⟩ := hK v hv (B t)
      have h2 : p (AB t) * v (B t) ≤ 1 := (mul_le_of_le_one_left d0 c1).trans d1
      have h3 : p (B t) * v (AB t) ≤ 1 := (mul_le_of_le_one_left b0 a1).trans b1
      exact abs_le.mpr ⟨by linarith [mul_nonneg a0 b0], by linarith [mul_nonneg c0 d0]⟩
    exact abs_mul_le_one (hs.abs_le t h p) h1
  continuous t h v _ := by
    simp only [rebet_apply]
    have := hs.continuous t h
    fun_prop

/-- What the bet gains from one day to the next, whether or not `B` has been settled. If the prices
of `B` are positive, this is the product of the two prices of `B` and the change of the conditional
price of `A` given `B`. -/
theorem rebet_gain (s : Signal Φ) (B AB : ℕ → Φ) (P : ℕ → Φ → ℝ) (t : ℕ) :
    gain (rebet s B AB) P t =
      said s P t * (P t (B t) * P (t + 1) (AB t) - P t (AB t) * P (t + 1) (B t)) :=
  rebet_apply s B AB t _ _ _

variable {W : ℕ → Set World} {A B AB : ℕ → Φ} {P : ℕ → Φ → ℝ}

/-- By how much the new price of `A` differs from what Bayes' rule asks for, times the old price of
`B`. If `B` had a positive price, this is zero just if
`P (t + 1) (A t) = P t (AB t) / P t (B t)`. -/
def departure (A B AB : ℕ → Φ) (P : ℕ → Φ → ℝ) (t : ℕ) : ℝ :=
  P t (B t) * P (t + 1) (A t) - P t (AB t)

/-- The days before `n` on which `B` turned out true. -/
noncomputable def arrivals (eval : World → Φ → ℝ) (W : ℕ → Set World) (B : ℕ → Φ) (n : ℕ) :
    Finset ℕ :=
  haveI := Classical.decPred fun t => ∀ w ∈ W (t + 1), eval w (B t) = 1
  (Finset.range n).filter fun t => ∀ w ∈ W (t + 1), eval w (B t) = 1

/-- `AB t` is the claim that both `A t` and `B t` are true. -/
def IsBoth (eval : World → Φ → ℝ) (A B AB : ℕ → Φ) : Prop :=
  ∀ t w, eval w (AB t) = eval w (A t) * eval w (B t)

/-- At the end of each day it is known whether `B t` is true. -/
def Settled (eval : World → Φ → ℝ) (W : ℕ → Set World) (B : ℕ → Φ) : Prop :=
  ∀ t, (∀ w ∈ W (t + 1), eval w (B t) = 1) ∨ ∀ w ∈ W (t + 1), eval w (B t) = 0

/-- If `B` turns out true, the bet gains the departure from Bayes' rule. If `B` turns out false, it
gains nothing. -/
theorem rebet_gain_of_settled (hboth : IsBoth eval A B AB) (hset : Settled eval W B)
    (hne : ∀ t, (W t).Nonempty) (hP : ∀ t, P t ∈ outlook eval (W t)) (s : Signal Φ) {t n : ℕ}
    (ht : t < n) : gain (rebet s B AB) P t =
      if t ∈ arrivals eval W B n then said s P t * departure A B AB P t else 0 := by
  rw [rebet_gain]
  have hv := hP (t + 1)
  rcases hset t with h | h
  · have h1 : P (t + 1) (B t) = 1 := price_eq_of_worlds (c := .proj (B t)) h hv
    have h2 : P (t + 1) (AB t) = P (t + 1) (A t) := by
      have h3 := price_eq_of_worlds (c := .proj (AB t) - .proj (A t)) (r := 0) (fun w hw => by
        change eval w (AB t) - eval w (A t) = 0
        rw [hboth, h w hw, mul_one, sub_self]) hv
      exact sub_eq_zero.mp h3
    rw [ite_eq_left (by simp only [arrivals, Finset.mem_filter, Finset.mem_range]; exact ⟨ht, h⟩),
      h1, h2, mul_one, departure]
  · have h1 : P (t + 1) (B t) = 0 := price_eq_of_worlds (c := .proj (B t)) h hv
    have h2 : P (t + 1) (AB t) = 0 := price_eq_of_worlds (c := .proj (AB t)) (fun w hw => by
      change eval w (AB t) = 0
      rw [hboth, h w hw, mul_zero]) hv
    rw [ite_eq_right (fun hmem => by
      simp only [arrivals, Finset.mem_filter, Finset.mem_range] at hmem
      obtain ⟨w, hw⟩ := hne (t + 1)
      exact zero_ne_one ((h w hw).symm.trans (hmem.2 w hw))), h1, h2]
    ring

theorem arrivals_subset (eval : World → Φ → ℝ) (W : ℕ → Set World) (B : ℕ → Φ) (n : ℕ) :
    arrivals eval W B n ⊆ Finset.range n := fun t ht => by
  simp only [arrivals, Finset.mem_filter] at ht
  exact ht.1

/-- What the bet has earned is the sum of all departures from Bayes' rule on the days on which
evidence has arrived. Its turnover is at most the number of these days. -/
theorem rebet_earned (heval : ∀ w φ, eval w φ ∈ Icc (0 : ℝ) 1) (hboth : IsBoth eval A B AB)
    (hset : Settled eval W B) (hanti : Antitone W) (hne : ∀ t, (W t).Nonempty)
    (hP : ∀ t, P t ∈ outlook eval (W t)) {s : Signal Φ} (hs : s.Smooth) (n : ℕ) :
    earned (rebet s B AB) P n = ∑ t ∈ arrivals eval W B n, said s P t * departure A B AB P t ∧
      turnover (rebet s B AB) P n ≤ (arrivals eval W B n).card := by
  have h : ∀ t ∈ Finset.range n, gain (rebet s B AB) P t =
      if t ∈ arrivals eval W B n then said s P t * departure A B AB P t else 0 := fun t ht =>
    rebet_gain_of_settled hboth hset hne hP s (Finset.mem_range.mp ht)
  constructor
  · rw [earned, Finset.sum_congr rfl h, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr (arrivals_subset eval W B n)]
  · have hmem : ∀ t, P t ∈ outlook eval (W 0) := fun t =>
      outlook_mono eval (hanti (Nat.zero_le t)) (hP t)
    have h1 : ∀ t ∈ Finset.range n, gain (rebet s B AB) P t ^ 2 ≤
        if t ∈ arrivals eval W B n then 1 else 0 := fun t ht => by
      split_ifs with hta
      · exact (sq_le_one_iff_abs_le_one _).mpr
          ((rebet_smooth (fun v hv => outlook_mem heval hv) hs B AB).abs_le t _ _ (hmem t) _
            (hmem (t + 1)))
      · rw [h t ht, ite_eq_right hta, zero_pow two_ne_zero]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (arrivals_subset eval W B n),
      Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Betting on departures from Bayes' rule in both directions, for a list of signals, each with its
own evidence for every day. -/
def bothBets (s : ℕ → Signal Φ) (B AB : ℕ → ℕ → Φ) (n : ℕ) : Strategy (Φ → ℝ) :=
  rebet (if n % 2 = 0 then s (n / 2) else fun t h p => -s (n / 2) t h p) (B (n / 2)) (AB (n / 2))

/-- Prices for a list of claims that contains all of them, and for a list of signals. -/
noncomputable def learningPrices (eval : World → Φ → ℝ) (W : ℕ → Set World) (name : ℕ → Φ)
    (s : ℕ → Signal Φ) (B AB : ℕ → ℕ → Φ) : ℕ → Φ → ℝ :=
  listPrices (fun t => outlook eval (W t))
    (agenda (fun i => .proj (name i)) (bothBets s B AB))

/-- The prices of day `t` depend only on the worlds that are left on the days up to `t`. -/
theorem learningPrices_congr {W' : ℕ → Set World} {name : ℕ → Φ} {s : ℕ → Signal Φ}
    {B AB : ℕ → ℕ → Φ} {t : ℕ} (h : ∀ r ≤ t, W r = W' r) :
    learningPrices eval W name s B AB t = learningPrices eval W' name s B AB t :=
  listPrices_congr (fun r hr => by rw [h r hr]) fun _ _ _ => rfl

/-- **Bayes' Rule on Average**: let the claims be listed, and let any signals be listed that foresee
departures from Bayes' rule, each for its own claims `A j t` and evidence `B j t` that is settled at
the end of day `t`. Whatever is learned, the prices `learningPrices` have these properties.

* On every day they are averages over the worlds that are left.
* They all converge together, to averages over the worlds that are left on any day.
* The departures from Bayes' rule in the direction of signal `j` add up to at most a constant plus
  `1 / 2 ^ (k + 1)` for each day on which evidence has arrived, for every `k`. -/
theorem bayes_on_average (heval : ∀ w φ, eval w φ ∈ Icc (0 : ℝ) 1) {name : ℕ → Φ}
    (hname : Function.Surjective name) {s : ℕ → Signal Φ} (hs : ∀ j, (s j).Smooth)
    {A B AB : ℕ → ℕ → Φ} (hanti : Antitone W) (hne : ∀ t, (W t).Nonempty) :
    (∀ t, learningPrices eval W name s B AB t ∈ outlook eval (W t)) ∧
    (∃ q, (∀ t, q ∈ outlook eval (W t)) ∧
      Tendsto (learningPrices eval W name s B AB) atTop (𝓝 q)) ∧
    ∀ j, IsBoth eval (A j) (B j) (AB j) → Settled eval W (B j) → ∀ k n : ℕ,
      |∑ t ∈ arrivals eval W (B j) n, said (s j) (learningPrices eval W name s B AB) t *
        departure (A j) (B j) (AB j) (learningPrices eval W name s B AB) t| ≤
      6 * j + 3 + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((6 * j + 4) * (6 * j + 5))) +
        1 / 2 ^ (k + 1) * (arrivals eval W (B j) n).card := by
  have hsmooth : ∀ n, (bothBets s B AB n).Smooth (outlook eval (W 0)) := fun n => by
    refine rebet_smooth (fun v hv => outlook_mem heval hv) ?_ _ _
    split_ifs
    · exact hs _
    · exact ⟨fun t h p => by rw [abs_neg]; exact (hs _).abs_le t h p,
        fun t h => ((hs _).continuous t h).neg⟩
  obtain ⟨hmem, -, hconv, hbet⟩ := many_questions
    (K := fun t => outlook eval (W t)) (fun _ _ h => outlook_mono eval (hanti h))
    (fun _ => outlook_compact heval) (fun _ => outlook_convex) (fun t => outlook_nonempty (hne t))
    (c := fun i => .proj (name i)) (fun i => isClaim_proj heval (name i)) hsmooth
  change (∀ t, learningPrices eval W name s B AB t ∈ outlook eval (W t)) at hmem
  set P := learningPrices eval W name s B AB with hPdef
  refine ⟨hmem, exists_final_prices hanti hmem fun φ => ?_, fun j hboth hset k n => ?_⟩
  · obtain ⟨i, rfl⟩ := hname φ
    exact hconv i
  have hcard : (0 : ℝ) ≤ 1 / 2 ^ (k + 1) := by positivity
  have hbound : ∀ m : ℕ, m ≤ 2 * j + 1 → ∀ s' : Signal Φ, s'.Smooth →
      bothBets s B AB m = rebet s' (B j) (AB j) →
      ∑ t ∈ arrivals eval W (B j) n, said s' P t * departure (A j) (B j) (AB j) P t ≤
      6 * j + 3 + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((6 * j + 4) * (6 * j + 5))) +
        1 / 2 ^ (k + 1) * (arrivals eval W (B j) n).card := fun m hm s' hs' heq => by
    obtain ⟨h1, h2⟩ := rebet_earned heval hboth hset hanti hne hmem hs' n
    have h3 := hbet m k n
    change earned (bothBets s B AB m) P n ≤ _ + _ * turnover (bothBets s B AB m) P n at h3
    rw [heq, h1] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hcard
    have h5 : (m : ℝ) ≤ 2 * j + 1 := by exact_mod_cast hm
    have h6 : Real.log ((k + 1) * (k + 2) * ((3 * m + 1) * (3 * m + 2))) ≤
        Real.log ((k + 1) * (k + 2) * ((6 * j + 4) * (6 * j + 5))) := by
      refine Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1))
    linarith
  refine abs_le.mpr ⟨?_, hbound (2 * j) (by omega) (s j) (hs j) ?_⟩
  · have h1 := hbound (2 * j + 1) le_rfl (fun t h p => -s j t h p)
      ⟨fun t h p => by rw [abs_neg]; exact (hs j).abs_le t h p,
        fun t h => ((hs j).continuous t h).neg⟩ (by
        rw [bothBets, ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega])
    have h2 : ∀ t, said (fun t h p => -s j t h p) P t = -said (s j) P t := fun _ => rfl
    simp only [h2, neg_mul, Finset.sum_neg_distrib] at h1
    linarith
  · rw [bothBets, ite_eq_left (by omega), Nat.mul_div_cancel_left j two_pos]

/-! An example that meets all conditions: coins are tossed, one is shown at the end of each day, and
the claims are that all coins in a finite set show heads. -/

/-- Whether all coins in `F` show heads. -/
def heads (w : ℕ → Bool) (F : Finset ℕ) : ℝ := if ∀ i ∈ F, w i = true then 1 else 0

/-- The worlds that agree with the coins shown before day `t`. -/
def shown (ω : ℕ → Bool) (t : ℕ) : Set (ℕ → Bool) := {w | ∀ i < t, w i = ω i}

theorem heads_mem (w : ℕ → Bool) (F : Finset ℕ) : heads w F ∈ Icc (0 : ℝ) 1 := by
  unfold heads
  split_ifs <;> simp

theorem heads_both (A B : ℕ → Finset ℕ) : IsBoth heads A B fun t => A t ∪ B t := fun t w => by
  simp only [heads, Finset.mem_union, or_imp, forall_and]
  split_ifs <;> simp_all

theorem heads_settled (ω : ℕ → Bool) : Settled heads (shown ω) fun t => {t} := fun t => by
  have h : ∀ w ∈ shown ω (t + 1), w t = ω t := fun w hw => hw t t.lt_succ_self
  cases hω : ω t with
  | true => exact .inl fun w hw => by simp [heads, h w hw, hω]
  | false => exact .inr fun w hw => by simp [heads, h w hw, hω]

/-- If each day shows a coin, then for any claims `A j t` about finitely many coins, the prices
learn from the coins by Bayes' rule on average, in the direction of every signal on the list. -/
theorem coins_bayes_on_average {s : ℕ → Signal (Finset ℕ)} (hs : ∀ j, (s j).Smooth)
    (A : ℕ → ℕ → Finset ℕ) (ω : ℕ → Bool) :
    ∃ P : ℕ → Finset ℕ → ℝ, (∀ t, P t ∈ outlook heads (shown ω t)) ∧
      ∀ j k n : ℕ, |∑ t ∈ arrivals heads (shown ω) (fun t => {t}) n, said (s j) P t *
        (P t {t} * P (t + 1) (A j t) - P t (A j t ∪ {t}))| ≤
      6 * j + 3 + k + 2 ^ (k + 1) * Real.log ((k + 1) * (k + 2) * ((6 * j + 4) * (6 * j + 5))) +
        1 / 2 ^ (k + 1) * (arrivals heads (shown ω) (fun t => {t}) n).card := by
  obtain ⟨name, hname⟩ := exists_surjective_nat (Finset ℕ)
  obtain ⟨hmem, -, h⟩ := bayes_on_average heads_mem hname hs (A := A) (B := fun _ t => {t})
    (AB := fun j t => A j t ∪ {t}) (W := shown ω) (fun _ _ hst w hw i hi => hw i (hi.trans_le hst))
    fun t => ⟨ω, fun _ _ => rfl⟩
  exact ⟨_, hmem, fun j k n => h j (heads_both _ _) (heads_settled ω) k n⟩

end Evidence

end Rati.Market
