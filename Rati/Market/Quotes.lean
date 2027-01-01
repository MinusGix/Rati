/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.ManyQuestions

/-!
# Prices under Conditions

`ManyQuestions` keeps a price for every claim. Here there is a price `x U A` for every claim `A`
given every other claim `U`, also if `U` itself has the price `0`. A buyer pays `x U A` for a unit
of `A`, and the deal is called off if `U` turns out false.

* **`fitting`**: quotes fit the worlds that are left if they are ratios of positive prices, or
  limits of such ratios.
* **`Joint.fitting_outlook`**, **`Joint.fitting_chain`**, **`Joint.fitting_bayes`**: prices given
  `U` are averages over the worlds in which `U` can be true, and conditional prices multiply as they
  should. This includes conditions with the price `0`.
* **`Joint.quotes_earned_le`**: some quotes that fit on every day leave no trader much to gain,
  where each trader bets on any claims under a condition of its own. What a trader owns is counted
  in units of its condition. So the bound holds as long as the condition has not been ruled out,
  however low its price is.

Conditional probabilities that are also defined given events of probability `0` are known as Popper
functions, or full conditional probabilities. `Surprises` uses these quotes to say what is learned
from evidence that nobody expected.

## What is not covered

The quotes are shown to exist, and are not computed.
-/

namespace Rati.Market

open scoped BigOperators Topology
open Set Filter

/-! ## §1. Quotes that fit what is still possible -/

section Fitting

variable {World Φ : Type*} {eval : World → Φ → ℝ} {both : Φ → Φ → Φ} {sure : Φ} {W : Set World}

/-- Claims that can be combined. Claims have values between `0` and `1`, `both A B` is the claim
that `A` and `B` are true, and `sure` is always true. -/
structure Joint (eval : World → Φ → ℝ) (both : Φ → Φ → Φ) (sure : Φ) : Prop where
  mem : ∀ w A, eval w A ∈ Icc (0 : ℝ) 1
  both : ∀ w A B, eval w (both A B) = eval w A * eval w B
  sure : ∀ w, eval w sure = 1

/-- Prices for all claims given all claims: `x U A` is the price of `A` given `U`. A buyer pays it
for a unit of `A`, and gets the money back if `U` turns out false. -/
abbrev Quotes (Φ : Type*) := Φ → Φ → ℝ

/-- The worlds in `W` in which `U` has a chance to be true. -/
def given (eval : World → Φ → ℝ) (W : Set World) (U : Φ) : Set World := {w ∈ W | 0 < eval w U}

theorem given_mono (eval : World → Φ → ℝ) {W' : Set World} (h : W' ⊆ W) (U : Φ) :
    given eval W' U ⊆ given eval W U := fun _ hw => ⟨h hw.1, hw.2⟩

/-- The quotes that follow from the prices `p`, where the condition has a positive price. -/
noncomputable def ratio (both : Φ → Φ → Φ) (p : Φ → ℝ) : Quotes Φ := fun U A => p (both A U) / p U

/-- Prices that take every claim for possible that is so. -/
def alive (eval : World → Φ → ℝ) (W : Set World) : Set (Φ → ℝ) :=
  {p | ∀ U, (given eval W U).Nonempty → 0 < p U}

/-- The quotes that fit the worlds that are left: ratios of positive prices, and all limits of such
ratios. So there is a price given `U` also if `U` itself has the price `0`. -/
noncomputable def fitting (eval : World → Φ → ℝ) (both : Φ → Φ → Φ) (W : Set World) :
    Set (Quotes Φ) :=
  closure (ratio both '' (outlook eval W ∩ alive eval W))

theorem price_congr {A B : Φ} (h : ∀ w ∈ W, eval w A = eval w B) {v : Φ → ℝ}
    (hv : v ∈ outlook eval W) : v A = v B :=
  sub_eq_zero.mp (price_eq_of_worlds (c := .proj A - .proj B) (r := 0)
    (fun w hw => sub_eq_zero.mpr (h w hw)) hv)

theorem price_mono {A B : Φ} (h : ∀ w ∈ W, eval w A ≤ eval w B) {v : Φ → ℝ}
    (hv : v ∈ outlook eval W) : v A ≤ v B :=
  sub_nonpos.mp (price_le_of_worlds (c := .proj A - .proj B) (r := 0)
    (fun w hw => sub_nonpos.mpr (h w hw)) hv)

theorem Joint.both_le (hJ : Joint eval both sure) (A : Φ) {U : Φ} {v : Φ → ℝ}
    (hv : v ∈ outlook eval W) : v (both A U) ≤ v U :=
  price_mono (fun w _ => by
    rw [hJ.both]
    exact mul_le_of_le_one_left (hJ.mem w U).1 (hJ.mem w A).2) hv

/-- What cannot be true has the price `0`. -/
theorem Joint.price_eq_zero (hJ : Joint eval both sure) {U : Φ} (hU : ¬(given eval W U).Nonempty)
    {v : Φ → ℝ} (hv : v ∈ outlook eval W) : v U = 0 :=
  price_eq_of_worlds (c := .proj U) (r := 0) (fun w hw => le_antisymm
    (not_lt.mp fun h => hU ⟨w, hw, h⟩) (hJ.mem w U).1) hv

theorem Joint.both_eq_zero (hJ : Joint eval both sure) (A : Φ) {U : Φ} {v : Φ → ℝ}
    (hv : v ∈ outlook eval W) (h : v U = 0) : v (both A U) = 0 :=
  le_antisymm ((hJ.both_le A hv).trans_eq h) (outlook_mem hJ.mem hv _).1

/-- A statement about quotes that holds for ratios of positive prices, and survives limits, holds
for all quotes that fit. -/
theorem fitting_subset {C : Set (Quotes Φ)} (hC : IsClosed C)
    (h : ∀ p ∈ outlook eval W, p ∈ alive eval W → ratio both p ∈ C) : fitting eval both W ⊆ C :=
  closure_minimal (image_subset_iff.mpr fun p hp => h p hp.1 hp.2) hC

theorem Joint.ratio_mem (hJ : Joint eval both sure) {p : Φ → ℝ} (hp : p ∈ outlook eval W)
    (U A : Φ) : ratio both p U A ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (outlook_mem hJ.mem hp _).1 (outlook_mem hJ.mem hp _).1,
    div_le_one_of_le₀ (hJ.both_le A hp) (outlook_mem hJ.mem hp _).1⟩

theorem Joint.fitting_mem (hJ : Joint eval both sure) {x : Quotes Φ}
    (hx : x ∈ fitting eval both W) (U A : Φ) : x U A ∈ Icc (0 : ℝ) 1 :=
  fitting_subset (C := {x | x U A ∈ Icc (0 : ℝ) 1})
    (isClosed_Icc.preimage (continuous_apply_apply U A)) (fun _ hp _ => hJ.ratio_mem hp U A) hx

/-- Given a claim that cannot be true, all quotes are `0` by convention. -/
theorem Joint.fitting_eq_zero (hJ : Joint eval both sure) {x : Quotes Φ}
    (hx : x ∈ fitting eval both W) {U : Φ} (hU : ¬(given eval W U).Nonempty) (A : Φ) : x U A = 0 :=
  fitting_subset (C := {x | x U A = 0}) (isClosed_eq (continuous_apply_apply U A) continuous_const)
    (fun p hp _ => by rw [mem_ofPred_eq, ratio, hJ.price_eq_zero hU hp, div_zero]) hx

/-- Prices given `U` are averages over the worlds in which `U` can be true. -/
theorem Joint.ratio_outlook (hJ : Joint eval both sure) {p : Φ → ℝ} (hp : p ∈ outlook eval W)
    {U : Φ} (hU : 0 < p U) : ratio both p U ∈ outlook eval (given eval W U) := by
  have hne : (given eval W U).Nonempty := by
    by_contra h
    exact hU.ne' (hJ.price_eq_zero h hp)
  obtain ⟨y₀, hy₀⟩ := outlook_nonempty (eval := eval) hne
  set C := outlook eval (given eval W U)
  -- All pairs of a price `r` of `U`, and `r` times an average over these worlds.
  let T : Set (ℝ × (Φ → ℝ)) := (fun x : ℝ × (Φ → ℝ) => (x.1, x.1 • x.2)) '' (Icc 0 1 ×ˢ C)
  have hclosed : IsClosed T :=
    ((isCompact_Icc.prod (outlook_compact hJ.mem)).image (by fun_prop)).isClosed
  have hconv : Convex ℝ T := by
    rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩ a b ha hb hab
    have hr' := mul_nonneg ha hr.1
    have hs' := mul_nonneg hb hs.1
    have hsum : a * r + b * s ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hr hs ha hb hab
    rcases hsum.1.eq_or_lt with h | h
    · refine ⟨(0, y), ⟨⟨le_rfl, zero_le_one⟩, hy⟩, ?_⟩
      have h1 : a * r = 0 := by linarith
      have h2 : b * s = 0 := by linarith
      simp only [Prod.smul_mk, smul_smul, h1, h2, Prod.mk_add_mk, smul_eq_mul, zero_smul, add_zero]
    · refine ⟨(a * r + b * s, (a * r / (a * r + b * s)) • y + (b * s / (a * r + b * s)) • z),
        ⟨hsum, outlook_convex hy hz (div_nonneg hr' h.le) (div_nonneg hs' h.le) (by
          rw [← add_div, div_self h.ne'])⟩, ?_⟩
      simp only [Prod.smul_mk, smul_smul, Prod.mk_add_mk, smul_eq_mul, smul_add,
        mul_div_cancel₀ _ h.ne']
  have hmem : (p U, fun A => p (both A U)) ∈ T := by
    let G : (Φ → ℝ) →L[ℝ] ℝ × (Φ → ℝ) :=
      (ContinuousLinearMap.proj U).prod (.pi fun A => .proj (both A U))
    refine closedConvexHull_min (t := G ⁻¹' T) ?_ (hconv.linear_preimage G.toLinearMap)
      (hclosed.preimage G.continuous) hp
    rintro _ ⟨w, hw, rfl⟩
    rcases (hJ.mem w U).1.eq_or_lt with h | h
    · refine ⟨(0, y₀), ⟨⟨le_rfl, zero_le_one⟩, hy₀⟩, Prod.ext h (funext fun A => ?_)⟩
      change (0 : ℝ) • y₀ A = eval w (both A U)
      rw [hJ.both, ← h, mul_zero, zero_smul]
    · refine ⟨(eval w U, eval w), ⟨hJ.mem w U, subset_closedConvexHull ⟨w, ⟨hw, h⟩, rfl⟩⟩,
        Prod.ext rfl (funext fun A => ?_)⟩
      change eval w U * eval w A = eval w (both A U)
      rw [hJ.both, mul_comm]
  obtain ⟨⟨r, y⟩, ⟨-, hy⟩, h⟩ := hmem
  have h1 : r = p U := congrArg Prod.fst h
  have h2 : ∀ A, r * y A = p (both A U) := fun A => congrFun (congrArg Prod.snd h) A
  have h3 : ratio both p U = y := funext fun A => by
    rw [ratio, ← h2, h1, mul_div_cancel_left₀ _ hU.ne']
  rw [h3]
  exact hy

theorem Joint.fitting_outlook (hJ : Joint eval both sure) {x : Quotes Φ}
    (hx : x ∈ fitting eval both W) {U : Φ} (hU : (given eval W U).Nonempty) :
    x U ∈ outlook eval (given eval W U) :=
  fitting_subset (C := {x | x U ∈ outlook eval (given eval W U)})
    (isClosed_closedConvexHull.preimage (continuous_apply U))
    (fun _ hp ha => hJ.ratio_outlook hp (ha U hU)) hx

/-- **Conditional Prices Multiply**, also if the conditions have the price `0`. -/
theorem Joint.fitting_chain (hJ : Joint eval both sure) {x : Quotes Φ}
    (hx : x ∈ fitting eval both W) (U A B : Φ) :
    x U (both A B) = x (both B U) A * x U B := by
  refine fitting_subset (C := {x | x U (both A B) = x (both B U) A * x U B})
    (isClosed_eq (continuous_apply_apply _ _)
      ((continuous_apply_apply (both B U) A).fun_mul (continuous_apply_apply U B)))
    (fun p hp _ => ?_) hx
  have h1 : p (both (both A B) U) = p (both A (both B U)) :=
    price_congr (fun w _ => by simp only [hJ.both, mul_assoc]) hp
  change p (both (both A B) U) / p U = p (both A (both B U)) / p (both B U) * (p (both B U) / p U)
  rw [h1]
  rcases eq_or_ne (p (both B U)) 0 with h | h
  · rw [hJ.both_eq_zero A hp h, h]
    simp
  · field_simp

/-- Conditions that say the same have the same prices. -/
theorem Joint.fitting_congr (hJ : Joint eval both sure) {x : Quotes Φ}
    (hx : x ∈ fitting eval both W) {U V : Φ} (h : ∀ w ∈ W, eval w U = eval w V) : x U = x V :=
  fitting_subset (C := {x | x U = x V}) (isClosed_eq (continuous_apply U) (continuous_apply V))
    (fun p hp _ => funext fun A => by
      rw [ratio, ratio, price_congr h hp, price_congr (A := both A U) (B := both A V)
        (fun w hw => by rw [hJ.both, hJ.both, h w hw]) hp]) hx

/-- **Bayes' Rule on One Day**: the price of `A` given `B`, times the price of `B`, is the price of
both. If `B` has the price `0`, this says nothing about `A` given `B`. -/
theorem Joint.fitting_bayes (hJ : Joint eval both sure) {x : Quotes Φ}
    (hx : x ∈ fitting eval both W) (A B : Φ) : x sure (both A B) = x B A * x sure B := by
  rw [hJ.fitting_chain hx, hJ.fitting_congr hx (U := both B sure) (V := B) fun w _ => by
    rw [hJ.both, hJ.sure, mul_one]]

end Fitting

/-! ## §2. Quotes for all bets together -/

section Rule

variable {World Φ I : Type*} {eval : World → Φ → ℝ} {both : Φ → Φ → Φ} {sure : Φ}

/-- A strategy for bets that may be called off. It says which portfolio to hold until the next day,
given all quotes up to now. Each trader makes all its bets under one condition `U`, buys at the
prices given `U`, and gets its money back if `U` turns out false. -/
abbrev Bet (Φ : Type*) := (t : ℕ) → (Fin t → Quotes Φ) → Quotes Φ → (Φ → ℝ) →L[ℝ] ℝ

/-- All quotes between `0` and `1`. -/
def box : Set (Quotes Φ) := {x | ∀ U A, x U A ∈ Icc (0 : ℝ) 1}

/-- If `U` is true, the strategy gains or loses at most `1` a day. Its portfolio varies continuously
with today's quotes. -/
structure Bet.Smooth (eval : World → Φ → ℝ) (both : Φ → Φ → Φ) (W : ℕ → Set World) (U : Φ)
    (σ : Bet Φ) : Prop where
  abs_le : ∀ t h, ∀ x ∈ fitting eval both (W t), (given eval (W t) U).Nonempty →
    ∀ v ∈ outlook eval (given eval (W t) U), |σ t h x (v - x U)| ≤ 1
  worth : ∀ t h v, ContinuousOn (fun x => σ t h x v) box
  cost : ∀ t h, ContinuousOn (fun x => σ t h x (x U)) box

/-- What the strategy gains from day `t` to the next day if `U` is true. -/
def Bet.gain (U : Φ) (σ : Bet Φ) (x : ℕ → Quotes Φ) (t : ℕ) : ℝ :=
  σ t (fun s => x s) (x t) (x (t + 1) U - x t U)

/-- What it has gained before day `n`. -/
def Bet.earned (U : Φ) (σ : Bet Φ) (x : ℕ → Quotes Φ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, σ.gain U x t

/-- The sum of its squared gains before day `n`. -/
def Bet.turnover (U : Φ) (σ : Bet Φ) (x : ℕ → Quotes Φ) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, σ.gain U x t ^ 2

/-- The portfolio `d` bought at the quotes `x` under the condition `U`, by its value at any prices.
-/
def calledOff (both : Φ → Φ → Φ) (U : Φ) (d : (Φ → ℝ) →L[ℝ] ℝ) (x : Quotes Φ) :
    (Φ → ℝ) →L[ℝ] ℝ :=
  d.comp (.pi fun A => .proj (both A U)) - d (x U) • .proj U

theorem calledOff_apply (U : Φ) (d : (Φ → ℝ) →L[ℝ] ℝ) (x : Quotes Φ) (v : Φ → ℝ) :
    calledOff both U d x v = d (fun A => v (both A U)) - d (x U) * v U := rfl

/-- What the traders own at the start of day `t`, if today's quotes are `x`. It is counted in units
of the condition under which the trader bets, so the price of the condition does not matter. -/
def units (share η : I → ℝ) (U : I → Φ) (σ : I → Bet Φ) :
    (t : ℕ) → (Fin t → Quotes Φ) → Quotes Φ → I → ℝ
  | 0, _, _ => share
  | t + 1, h, x => fun i =>
    let y := h (Fin.last t)
    units share η U σ t (Fin.init h) y i * (1 + η i * σ i t (Fin.init h) y (x (U i) - y (U i)))

/-- The bets made on day `t` at the quotes `x`, with the money that they cost at the quotes `z`. -/
def bets (both : Φ → Φ → Φ) (members : ℕ → Finset I) (share η : I → ℝ) (U : I → Φ)
    (σ : I → Bet Φ) (t : ℕ) (h : Fin t → Quotes Φ) (x z : Quotes Φ) : (Φ → ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ members t, (units share η U σ t h x i * η i) • calledOff both (U i) (σ i t h x) z

/-- What the traders buy on day `t` at the quotes `x`: they make their new bets, and undo the bets
of the day before. -/
def orders (both : Φ → Φ → Φ) (members : ℕ → Finset I) (share η : I → ℝ) (U : I → Φ)
    (σ : I → Bet Φ) : (t : ℕ) → (Fin t → Quotes Φ) → Quotes Φ → (Φ → ℝ) →L[ℝ] ℝ
  | 0, h, x => bets both members share η U σ 0 h x x
  | t + 1, h, x => bets both members share η U σ (t + 1) h x x -
      bets both members share η U σ t (Fin.init h) (h (Fin.last t)) x

open Classical in
/-- Quotes that fit `W` and at which the demand gains nothing, whatever prices come next. -/
noncomputable def settle (eval : World → Φ → ℝ) (both : Φ → Φ → Φ) (W : Set World)
    (D : Quotes Φ → (Φ → ℝ) →L[ℝ] ℝ) : Quotes Φ :=
  if h : ∃ x ∈ fitting eval both W, ∀ v ∈ outlook eval W, D x v ≤ 0 then h.choose else 0

/-- The quotes of each day, chosen such that the traders gain nothing together from what they buy.
-/
noncomputable def openQuotes (eval : World → Φ → ℝ) (both : Φ → Φ → Φ) (W : ℕ → Set World)
    (members : ℕ → Finset I) (share η : I → ℝ) (U : I → Φ) (σ : I → Bet Φ) : ℕ → Quotes Φ :=
  follow fun t h => settle eval both (W t) (orders both members share η U σ t h)

/-- The quotes of day `t` depend only on the worlds that are left on the days up to `t`. -/
theorem openQuotes_congr {W W' : ℕ → Set World} {members : ℕ → Finset I} {share η : I → ℝ}
    {U : I → Φ} {σ : I → Bet Φ} {t : ℕ} (hW : ∀ s ≤ t, W s = W' s) :
    openQuotes eval both W members share η U σ t = openQuotes eval both W' members share η U σ t :=
  follow_congr fun s hs => by rw [hW s hs]

/-- For countably many claims there are prices that take everything for possible that is so. -/
theorem exists_alive [Countable Φ] (hmem : ∀ w A, eval w A ∈ Icc (0 : ℝ) 1) {W : Set World}
    (hne : W.Nonempty) : ∃ u ∈ outlook eval W, u ∈ alive eval W := by
  classical
  obtain ⟨w₀, hw₀⟩ := hne
  have hwit : ∀ U, ∃ w ∈ W, (given eval W U).Nonempty → 0 < eval w U := fun U => by
    by_cases h : (given eval W U).Nonempty
    · obtain ⟨w, hw, hpos⟩ := h
      exact ⟨w, hw, fun _ => hpos⟩
    · exact ⟨w₀, hw₀, fun h' => absurd h' h⟩
  choose w hw hpos using hwit
  obtain ⟨ε, hε, hsum⟩ := (countable_univ (α := Φ)).exists_pos_forall_sum_le one_pos
  obtain ⟨u, hu, hge⟩ := (outlook_compact (eval := eval) (W := W) hmem).inter_iInter_nonempty
    (fun U => {v : Φ → ℝ | ε U * eval (w U) U ≤ v U})
    (fun U => isClosed_le continuous_const (continuous_apply U)) fun s => by
      have hs := hsum s (subset_univ _)
      have hin : ∀ w' ∈ W, eval w' ∈ outlook eval W := fun w' h =>
        subset_closedConvexHull ⟨w', h, rfl⟩
      refine ⟨∑ a ∈ s.insertNone, (a.elim (1 - ∑ U ∈ s, ε U) ε) •
        (a.elim (eval w₀) fun U => eval (w U)), outlook_convex.sum_mem ?_ ?_ ?_, ?_⟩
      · rintro (_ | U) _
        exacts [sub_nonneg.mpr hs, (hε U).le]
      · rw [Finset.sum_insertNone]
        exact sub_add_cancel _ _
      · rintro (_ | U) _
        exacts [hin _ hw₀, hin _ (hw U)]
      · refine mem_iInter₂.mpr fun U hU => ?_
        rw [mem_ofPred_eq, Finset.sum_insertNone, Pi.add_apply, Finset.sum_apply]
        have h1 : ε U * eval (w U) U ≤ ∑ V ∈ s, (ε V • eval (w V)) U :=
          Finset.single_le_sum (f := fun V => (ε V • eval (w V)) U)
            (fun V _ => mul_nonneg (hε V).le (hmem _ _).1) hU
        exact h1.trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hs) (hmem _ _).1))
  exact ⟨u, hu, fun U hU => (mul_pos (hε U) (hpos U hU)).trans_le (mem_iInter.mp hge U)⟩

theorem isCompact_box : IsCompact (box : Set (Quotes Φ)) := by
  have h : (box : Set (Quotes Φ)) = univ.pi fun _ => univ.pi fun _ => Icc 0 1 := by
    ext x
    simp only [Set.mem_pi, mem_univ, forall_const]
    rfl
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem Joint.settle_spec [Countable Φ] (hJ : Joint eval both sure) {W : Set World}
    (hne : W.Nonempty) {D : Quotes Φ → (Φ → ℝ) →L[ℝ] ℝ}
    (hD : ∀ v, ContinuousOn (fun x => D x v) box)
    (hfair : ∀ p ∈ outlook eval W, D (ratio both p) p = 0) :
    settle eval both W D ∈ fitting eval both W ∧
      ∀ v ∈ outlook eval W, D (settle eval both W D) v ≤ 0 := by
  obtain ⟨u, hu, hau⟩ := exists_alive hJ.mem hne
  have hex : ∃ x ∈ fitting eval both W, ∀ v ∈ outlook eval W, D x v ≤ 0 := by
    obtain ⟨x, -, hx, h⟩ := Rati.Math.exists_unbeatable_quotes (outlook_compact hJ.mem)
      outlook_convex isCompact_box hu (R := alive eval W) (fun p hp ε h0 h1 U hU =>
        add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) (outlook_mem hJ.mem hp U).1)
          (mul_pos h0 (hau U hU))) (q := ratio both) (fun p hp U A => hJ.ratio_mem hp.1 U A)
      (continuousOn_pi.mpr fun U => continuousOn_pi.mpr fun A => by
        by_cases hU : (given eval W U).Nonempty
        · exact (continuous_apply _).continuousOn.div (continuous_apply _).continuousOn
            fun p hp => (hp.2 U hU).ne'
        · refine continuousOn_const.congr (f := fun _ => (0 : ℝ)) fun p hp => ?_
          rw [ratio, hJ.price_eq_zero hU hp.1, div_zero])
      (ℓ := fun x => (D x : (Φ → ℝ) →ₗ[ℝ] ℝ)) (fun v _ => hD v) fun p hp => hfair p hp.1
    exact ⟨x, hx, h⟩
  rw [settle, dite_eq_left hex]
  exact hex.choose_spec

theorem units_continuous (share η : I → ℝ) (U : I → Φ) (σ : I → Bet Φ) (t : ℕ)
    (h : Fin t → Quotes Φ) (i : I) : Continuous fun x => units share η U σ t h x i := by
  cases t with
  | zero => exact continuous_const
  | succ t =>
    simp only [units]
    have h1 : Continuous fun x : Quotes Φ => σ i t (Fin.init h) (h (Fin.last t))
        (x (U i) - h (Fin.last t) (U i)) :=
      (σ i t _ _).continuous.comp ((continuous_apply (U i)).sub continuous_const)
    fun_prop

theorem bets_apply (members : ℕ → Finset I) (share η : I → ℝ) (U : I → Φ) (σ : I → Bet Φ) (t : ℕ)
    (h : Fin t → Quotes Φ) (x z : Quotes Φ) (v : Φ → ℝ) :
    bets both members share η U σ t h x z v = ∑ i ∈ members t, units share η U σ t h x i * η i *
      (σ i t h x (fun A => v (both A (U i))) - σ i t h x (z (U i)) * v (U i)) := by
  simp only [bets, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, calledOff_apply]

/-- At the quotes that follow from prices `p`, bets cost what they are worth at the prices `p`. -/
theorem Joint.bets_fair (hJ : Joint eval both sure) {W : Set World} {p : Φ → ℝ}
    (hp : p ∈ outlook eval W) (members : ℕ → Finset I) (share η : I → ℝ) (U : I → Φ)
    (σ : I → Bet Φ) (t : ℕ) (h : Fin t → Quotes Φ) (x : Quotes Φ) :
    bets both members share η U σ t h x (ratio both p) p = 0 := by
  rw [bets_apply]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (sub_eq_zero.mpr ?_)
  rcases eq_or_ne (p (U i)) 0 with h0 | h0
  · have h1 : (fun A => p (both A (U i))) = 0 := funext fun A => hJ.both_eq_zero A hp h0
    rw [h1, h0, map_zero, mul_zero]
  · have h1 : ratio both p (U i) = (p (U i))⁻¹ • fun A => p (both A (U i)) := funext fun A => by
      rw [ratio, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [h1, map_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ h0, one_mul]

theorem orders_continuous (members : ℕ → Finset I) (share η : I → ℝ) (U : I → Φ) {σ : I → Bet Φ}
    {W : ℕ → Set World} (hσ : ∀ i, (σ i).Smooth eval both W (U i)) (t : ℕ) (h : Fin t → Quotes Φ)
    (v : Φ → ℝ) : ContinuousOn (fun x => orders both members share η U σ t h x v) box := by
  have hnew : ∀ t h, ContinuousOn (fun x => bets both members share η U σ t h x x v) box :=
    fun t h => by
      simp only [bets_apply]
      exact continuousOn_finsetSum _ fun i _ =>
        ((units_continuous share η U σ t h i).continuousOn.mul continuousOn_const).mul
          (((hσ i).worth t h _).sub (((hσ i).cost t h).mul continuousOn_const))
  cases t with
  | zero => exact hnew 0 h
  | succ t =>
    simp only [orders, sub_apply]
    refine (hnew (t + 1) h).sub ?_
    simp only [bets_apply]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (continuousOn_const.sub
      (((σ i t _ _).continuous.comp (continuous_apply (U i))).continuousOn.mul continuousOn_const))

theorem units_eq (share η : I → ℝ) (U : I → Φ) (σ : I → Bet Φ) (x : ℕ → Quotes Φ) (t : ℕ) (i : I) :
    units share η U σ t (fun s => x s) (x t) i =
      share i * ∏ s ∈ Finset.range t, (1 + η i * (σ i).gain (U i) x s) := by
  induction t with
  | zero => simp [units]
  | succ t ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    rfl

/-- Nobody creates wealth: what the traders own together is worth at most what they started with,
at all prices that are still possible. -/
theorem worth_le {W : ℕ → Set World} (hanti : Antitone W) {members : ℕ → Finset I}
    (hmono : Monotone members) {share η : I → ℝ} {U : I → Φ} {σ : I → Bet Φ}
    (hsilent : ∀ t, ∀ i ∉ members t, ∀ h y, σ i t h y = 0) {x : ℕ → Quotes Φ}
    (hx : ∀ t, ∀ v ∈ outlook eval (W t),
      orders both members share η U σ t (fun s => x s) (x t) v ≤ 0) (t : ℕ) :
    ∀ v ∈ outlook eval (W t),
      ∑ i ∈ members t, units share η U σ t (fun s => x s) (x t) i * v (U i) +
        bets both members share η U σ t (fun s => x s) (x t) (x t) v ≤
      ∑ i ∈ members t, share i * v (U i) := by
  induction t with
  | zero => exact fun v hv => add_le_of_nonpos_right (hx 0 v hv)
  | succ t ih =>
    intro v hv
    have h1 := ih v (outlook_mono eval (hanti t.le_succ) hv)
    have h2 : bets both members share η U σ (t + 1) (fun s => x s) (x (t + 1)) (x (t + 1)) v -
      bets both members share η U σ t (fun s => x s) (x t) (x (t + 1)) v ≤ 0 := hx (t + 1) v hv
    have h3 : ∑ i ∈ members t, units share η U σ t (fun s => x s) (x t) i * v (U i) +
        bets both members share η U σ t (fun s => x s) (x t) (x t) v =
        ∑ i ∈ members t, units share η U σ (t + 1) (fun s => x s) (x (t + 1)) i * v (U i) +
          bets both members share η U σ t (fun s => x s) (x t) (x (t + 1)) v := by
      rw [bets_apply, bets_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : units share η U σ (t + 1) (fun s => x s) (x (t + 1)) i =
          units share η U σ t (fun s => x s) (x t) i *
            (1 + η i * (σ i t (fun s => x s) (x t) (x (t + 1) (U i)) -
              σ i t (fun s => x s) (x t) (x t (U i)))) := by
        rw [← map_sub]
        rfl
      rw [h4]
      ring
    have h5 : ∑ i ∈ members t, (units share η U σ (t + 1) (fun s => x s) (x (t + 1)) i -
        share i) * v (U i) = ∑ i ∈ members (t + 1),
          (units share η U σ (t + 1) (fun s => x s) (x (t + 1)) i - share i) * v (U i) := by
      refine Finset.sum_subset (hmono t.le_succ) fun i _ hi => ?_
      rw [units_eq, Finset.prod_eq_one fun s hs => ?_, mul_one, sub_self, zero_mul]
      rw [Bet.gain, hsilent s i fun h => hi (hmono (by
        have := Finset.mem_range.mp hs
        omega) h), zero_apply, mul_zero, add_zero]
    simp only [sub_mul, Finset.sum_sub_distrib] at h5
    linarith

/-- As long as `U` has not been ruled out, a smooth strategy gains or loses at most `1` a day. -/
theorem Joint.abs_gain_le (hJ : Joint eval both sure) {W : ℕ → Set World} (hanti : Antitone W)
    {U : Φ} {σ : Bet Φ} (hσ : σ.Smooth eval both W U) {x : ℕ → Quotes Φ}
    (hfit : ∀ t, x t ∈ fitting eval both (W t)) {n : ℕ} (hn : (given eval (W n) U).Nonempty) :
    ∀ t < n, |σ.gain U x t| ≤ 1 := fun t ht => by
  have hgiven : ∀ {s t}, s ≤ t → given eval (W t) U ⊆ given eval (W s) U := fun hst =>
    given_mono eval (hanti hst) U
  exact hσ.abs_le t _ _ (hfit t) (hn.mono (hgiven ht.le)) _ (outlook_mono eval (hgiven t.le_succ)
    (hJ.fitting_outlook (hfit (t + 1)) (hn.mono (hgiven ht))))

/-- **Bets That Are Called Off**: let traders bet with each other on all claims, each under its own
condition `U i`. The quotes `openQuotes` fit what is possible on every day. As long as `U i` has not
been ruled out, trader `i` earns at most `log (1 / share i) / η i` plus `η i` times its squared
gains. The price of `U i` does not matter, not even if it is `0`. -/
theorem Joint.quotes_earned_le [Countable Φ] (hJ : Joint eval both sure) {W : ℕ → Set World}
    (hanti : Antitone W) (hne : ∀ t, (W t).Nonempty) {members : ℕ → Finset I}
    (hmono : Monotone members) {share η : I → ℝ} {U : I → Φ} {σ : I → Bet Φ}
    (hs : ∀ i, 0 < share i) (hs1 : ∀ t, ∑ i ∈ members t, share i ≤ 1)
    (hη : ∀ i, 0 < η i ∧ η i ≤ 1 / 2) (hU : ∀ i w, eval w (U i) = 0 ∨ eval w (U i) = 1)
    (hσ : ∀ i, (σ i).Smooth eval both W (U i))
    (hsilent : ∀ t, ∀ i ∉ members t, ∀ h y, σ i t h y = 0) :
    (∀ t, openQuotes eval both W members share η U σ t ∈ fitting eval both (W t)) ∧
    ∀ i m, i ∈ members m → ∀ n, (given eval (W n) (U i)).Nonempty →
      (σ i).earned (U i) (openQuotes eval both W members share η U σ) n ≤
        Real.log (1 / share i) / η i +
          η i * (σ i).turnover (U i) (openQuotes eval both W members share η U σ) n := by
  have hspec := fun t h => hJ.settle_spec (hne t) (orders_continuous members share η U hσ t h)
    fun p hp => by
      cases t with
      | zero => exact hJ.bets_fair hp members share η U σ 0 h _
      | succ t =>
        rw [orders, sub_apply, hJ.bets_fair hp, hJ.bets_fair hp, sub_zero]
  set x := openQuotes eval both W members share η U σ with hxdef
  have hxt : ∀ t, x t = settle eval both (W t) (orders both members share η U σ t fun s => x s) :=
    fun t => by rw [hxdef, openQuotes, follow, tape_eq]
  have hfit : ∀ t, x t ∈ fitting eval both (W t) := fun t => by
    rw [hxt]
    exact (hspec t _).1
  have hclear : ∀ t, ∀ v ∈ outlook eval (W t),
      orders both members share η U σ t (fun s => x s) (x t) v ≤ 0 := fun t v hv => by
    have h := (hspec t fun s => x s).2 v hv
    rwa [← hxt] at h
  have hgain := fun i n (hn : (given eval (W n) (U i)).Nonempty) =>
    hJ.abs_gain_le hanti (hσ i) hfit hn
  refine ⟨hfit, fun i m hi n hn => gain_le_of_capital_le (hs i) (hη i) (hgain i n hn) ?_⟩
  by_cases hin : i ∈ members n
  swap
  · -- Before a trader joins, nothing happens to its share.
    rw [Finset.prod_eq_one fun s hs => ?_, mul_one]
    · exact (Finset.single_le_sum (fun j _ => (hs j).le) hi).trans (hs1 m)
    · rw [Bet.gain, hsilent s i fun h => hin (hmono (Finset.mem_range.mp hs).le h), zero_apply,
        mul_zero, add_zero]
  have hown : ∀ j, ∀ v ∈ outlook eval (W n), 0 ≤ units share η U σ n (fun s => x s) (x n) j *
      v (U j) + units share η U σ n (fun s => x s) (x n) j * η j *
        (σ j n (fun s => x s) (x n) (fun A => v (both A (U j))) -
          σ j n (fun s => x s) (x n) (x n (U j)) * v (U j)) := fun j v hv => by
    by_cases hj : (given eval (W n) (U j)).Nonempty
    swap
    · have h0 := hJ.price_eq_zero hj hv
      have h1 : (fun A => v (both A (U j))) = 0 := funext fun A => hJ.both_eq_zero A hv h0
      rw [h1, h0, map_zero, mul_zero, mul_zero, sub_zero, mul_zero, add_zero]
    have hpos : 0 ≤ units share η U σ n (fun s => x s) (x n) j := by
      rw [units_eq]
      refine mul_nonneg (hs j).le (Finset.prod_nonneg fun t ht => ?_)
      have h1 := abs_le.mp (hgain j n hj t (Finset.mem_range.mp ht))
      have h2 := mul_le_mul_of_nonneg_left h1.1 (hη j).1.le
      linarith [(hη j).2]
    set d := σ j n (fun s => x s) (x n) with hd
    -- In every world that is left the bets lose at most half of what the trader owns.
    have hw : -(v (U j)) ≤ d (fun A => v (both A (U j))) - d (x n (U j)) * v (U j) := by
      have h1 := price_le_of_worlds (c := -(calledOff both (U j) d (x n)) - .proj (U j)) (r := 0)
        (W := W n) (eval := eval) (fun w hw => ?_) hv
      · change -(d (fun A => v (both A (U j))) - d (x n (U j)) * v (U j)) - v (U j) ≤ 0 at h1
        linarith
      · change -(d (fun A => eval w (both A (U j))) - d (x n (U j)) * eval w (U j)) -
          eval w (U j) ≤ 0
        have h2 : (fun A => eval w (both A (U j))) = eval w (U j) • eval w := funext fun A => by
          rw [hJ.both, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [h2, map_smul, smul_eq_mul]
        rcases hU j w with h | h
        · rw [h]
          simp
        · have h3 := abs_le.mp ((hσ j).abs_le n (fun s => x s) (x n) (hfit n) hj (eval w)
            (subset_closedConvexHull ⟨w, ⟨hw, by rw [h]; exact one_pos⟩, rfl⟩))
          rw [← hd, map_sub] at h3
          rw [h]
          linarith [h3.1]
    have hv0 := (outlook_mem hJ.mem hv (U j)).1
    have h1 := mul_le_mul_of_nonneg_left hw (mul_nonneg hpos (hη j).1.le)
    have h2 := mul_le_mul_of_nonneg_left (hη j).2 (mul_nonneg hpos hv0)
    linarith [mul_nonneg hpos hv0]
  -- Look at the prices given `U i`. At these prices all bets of trader `i` are worth nothing.
  have hin' := hJ.fitting_outlook (hfit n) hn
  have hv : x n (U i) ∈ outlook eval (W n) := outlook_mono eval (sep_subset _ _) hin'
  have hone : x n (U i) (U i) = 1 := price_eq_of_worlds (c := .proj (U i))
    (W := given eval (W n) (U i)) (fun w hw => (hU i w).resolve_left hw.2.ne') hin'
  have hboth : (fun A => x n (U i) (both A (U i))) = x n (U i) := funext fun A =>
    price_congr (fun w hw => by
      rw [hJ.both, (hU i w).resolve_left hw.2.ne', mul_one]) hin'
  have h1 := worth_le hanti hmono hsilent hclear n _ hv
  rw [bets_apply, ← Finset.sum_add_distrib] at h1
  have h2 := (Finset.single_le_sum (fun j _ => hown j _ hv) hin).trans h1
  rw [hboth, hone, mul_one, mul_one, sub_self, mul_zero, add_zero, units_eq] at h2
  exact h2.trans ((Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hs j).le
    (outlook_mem hJ.mem hv _).2).trans (hs1 n))

end Rule

end Rati.Market
