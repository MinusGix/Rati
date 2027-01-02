/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Laws
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Order.Sigma
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Laws on an Unknown Scale

If fast trains run on fast trains, their speeds do not add up, but some function of them does. So a
law may be simple only on the right scale, and nobody tells us which one this is. Can one test that
there is such a scale? Then nothing is left of the numbers on the dials but their order. A scale
gives a number to each setting, and the claim is that the outcome rises with it: on a higher setting
the same luck never gives less.

* **`some_law`**: "one of these laws is true" is refuted once each of them is. This costs no
  confidence, however many they are, since only one of them has to be the true one.
* **`scale_bet`**, **`pair_fair`**: bets on a scale are fair if one believes the less in the high
  settings the higher the outcome is. For two settings, one bets that the lower one gives more. This
  allows all errors of the instruments that keep the order.
* **`few_comparisons`**: if no scale gets finitely many comparisons right, then a few of them show
  this, at most one more than the scale has hidden numbers. Counted suitably, both sides use each
  hidden number equally often. So there is a short certificate that everybody can check.
* **`proposed_lists`**: the verdict is fair. At any time one may propose such a list, and starts
  from zero. Then one pays once for the whole list, and not for each comparison.
* **`price_of_a_scale`**, **`price_with_noise`**: let there be `m` comparisons, and for each of them
  a scale that gets only this one wrong. Then every judge needs `m` times as many rounds as for one
  of the comparisons. With noise they are also harder one by one, since they share the violation.
  Then the number of rounds grows about like `m ^ 3`.
* **`equal_steps`**, **`not_the_same_scale`**: if a step on one dial makes up for a step on the
  other, again and again, then all these steps are equally long on every scale that fits. So two
  dials make a ruler for each other, and one can compare the rulers of two laws.

All of this is also about **several laws** at once that share a dial.

## Background

Luce and Tukey (1964) showed that one can measure things in this way without any unit, from order
alone, and Scott (1964) that balanced lists are all that can go wrong. Here `few_comparisons` is
Carathéodory's theorem with a separating plane. In psychology such conditions are tested with other
statistics (Karabatsos 2018). Fast trains add up in their rapidity, the inverse hyperbolic tangent
of the speed.

## What is not covered

The whole distribution of the outcome has to rise with the scale. If only the mean does, and the
noise depends on the setting, the claim is false and may well die. That a scale fits at finitely
many settings does not mean that one fits everywhere, and small steps hide small errors. The price
is only shown if no other setting lies between the two of a comparison. In a fine grid many do, and
we do not know the price there. `scale_bet` is not used by the program.
-/

namespace Rati.Market.Experiment

open Finset
open scoped BigOperators

/-! ## §1. One of these laws is true -/

section Some

variable {A Y Θ : Type*} [Fintype A] [Fintype Y] [DecidableEq A] [DecidableEq Y]
  {coin : Coin A Y} {world : World A Y}

open Classical in
/-- **Some Law**: let the world obey one of many laws, and nobody knows which. Bet against each of
them with a bet that is fair to it. With a chance of at most `δ` one ever wins `1 / δ` against all.
It does not matter how many laws there are. -/
theorem some_law (hs : Sound coin world) {L : Θ → Law A Y} {θ₀ : Θ}
    {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ} (hL : Obeys world (L θ₀) draw)
    {bet : Θ → (t : ℕ) → Past A Y t → A × Y → ℝ} (hb : ∀ θ, FairTo coin (L θ) (bet θ))
    {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∀ θ, ∃ (t : ℕ) (ht : t ≤ T),
      1 / δ ≤ winnings (bet θ) t (upTo ht h)), probability (run coin world) T h ≤ δ :=
  (sum_le_sum_of_subset_of_nonneg (fun h hh => mem_filter.mpr
    ⟨mem_univ h, by exact (mem_filter.mp hh).2 θ₀⟩) fun h _ _ =>
      (probability_pos hs.proper T h).le).trans (law_test hs hL (hb θ₀) hδ T)

end Some

/-! ## §2. Only the order is left -/

section Rising

variable {A S Y : Type*}

/-- **A scale** gives a value to each setting, such as a number. The outcome rises with it if a
setting that is at least as high on the scale never gives less. If one cannot compare some values,
the claim says nothing about them. -/
def Rising [LE S] [LE Y] (u : A → S) : Set (A → Y) := {f | ∀ a b, u a ≤ u b → f a ≤ f b}

/-- **Several laws** at once: each setting belongs to one of them, and one can only compare settings
of the same law. For instance, the speed of a train may matter for two laws, and the claim may be
that one scale for the speed is right in both. -/
def several {M : Type*} (law : A → M) (u : A → ℝ) (a : A) : Σ _ : M, ℝ := ⟨law a, u a⟩

theorem several_le {M : Type*} {law : A → M} {u : A → ℝ} {a b : A} :
    several law u a ≤ several law u b ↔ law a = law b ∧ u a ≤ u b := by
  simp only [several, Sigma.le_def]
  exact ⟨fun ⟨h, h1⟩ => ⟨h, by simpa using h1⟩, fun ⟨h, h1⟩ => ⟨h, by simpa using h1⟩⟩

variable [Preorder S] [Fintype A] [Fintype Y] [LinearOrder Y]

/-- Somebody sees the outcome and says how likely each setting is. The higher the outcome, the more
they believe that it was one of the settings that are low on the scale. -/
structure Contrary (u : A → S) (belief : Y → A → ℝ) : Prop where
  nonneg : ∀ y a, 0 ≤ belief y a
  sum_le : ∀ y, ∑ a, belief y a ≤ 1
  sinks : ∀ D : Finset A, (∀ a ∈ D, ∀ b, u b ≤ u a → b ∈ D) → ∀ y z, y ≤ z →
    ∑ a ∈ D, belief y a ≤ ∑ a ∈ D, belief z a

/-- Such a belief finds the true setting less often than somebody who picks one at random, if the
outcome rises with the scale. -/
theorem Contrary.le_one {u : A → S} {belief : Y → A → ℝ} (hb : Contrary u belief) {f : A → Y}
    (hf : f ∈ Rising u) : ∑ a, belief (f a) a ≤ 1 := by
  have key : ∀ y : Y, ∑ a with f a ≤ y, belief (f a) a ≤ ∑ a with f a ≤ y, belief y a := by
    intro y
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      have hdown : ∀ z : Y, ∀ a ∈ univ.filter (fun a => f a ≤ z), ∀ b, u b ≤ u a →
          b ∈ univ.filter (fun a => f a ≤ z) := fun z a ha b hab =>
        mem_filter.mpr ⟨mem_univ b, (hf b a hab).trans (mem_filter.mp ha).2⟩
      have hsplit : ∀ g : A → ℝ, ∑ a with f a ≤ y, g a =
          ∑ a with f a < y, g a + ∑ a with f a = y, g a := fun g => by
        rw [← sum_filter_add_sum_filter_not (univ.filter fun a => f a ≤ y) (fun a => f a < y),
          filter_filter, filter_filter]
        congr 1 <;> refine sum_congr (filter_congr fun a _ => ?_) fun _ _ => rfl
        · exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
        · exact ⟨fun h => le_antisymm h.1 (not_lt.mp h.2), fun h => ⟨h.le, h.not_lt⟩⟩
      have hlow : ∑ a with f a < y, belief (f a) a ≤ ∑ a with f a < y, belief y a := by
        rcases (univ.filter fun a => f a < y).eq_empty_or_nonempty with h0 | h0
        · simp [h0]
        · obtain ⟨m, hm, hmax⟩ := exists_max_image _ f h0
          have hlt := (mem_filter.mp hm).2
          have hsame : univ.filter (fun a => f a < y) = univ.filter fun a => f a ≤ f m := by
            ext a
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => hmax a (mem_filter.mpr ⟨mem_univ a, h⟩), fun h => h.trans_lt hlt⟩
          rw [hsame]
          exact (ih (f m) hlt).trans (hb.sinks _ (hdown (f m)) _ _ hlt.le)
      rw [hsplit, hsplit]
      refine add_le_add hlow (le_of_eq (sum_congr rfl fun a ha => ?_))
      rw [(mem_filter.mp ha).2]
  rcases isEmpty_or_nonempty A with h0 | h0
  · simp
  · obtain ⟨m, -, hmax⟩ := exists_max_image (univ : Finset A) f univ_nonempty
    have h1 := key (f m)
    rw [filter_true_of_mem fun a _ => hmax a (mem_univ a)] at h1
    exact h1.trans (hb.sum_le _)

/-- **The Test of a Scale**: whoever believes less in the high settings the higher the outcome is
plays a fair game against the claim that the outcome rises with the scale. -/
theorem scale_bet {coin : Coin A Y} {world : World A Y} [DecidableEq A] (hs : Sound coin world)
    {u : A → S} {belief : (t : ℕ) → Past A Y t → Y → A → ℝ}
    (hb : ∀ t h, Contrary u (belief t h)) :
    FairTo coin (fun _ _ => Rising u) fun t h o => belief t h o.2 o.1 / coin t h o.1 where
  nonneg t h o := div_nonneg ((hb t h).nonneg _ _) (hs.coin_pos t h _).le
  sum_le t h f hf := by
    refine (le_of_eq (sum_congr rfl fun a _ => ?_)).trans ((hb t h).le_one hf)
    have := (hs.coin_pos t h a).ne'
    field_simp

/-- A bet that `a` gives more than `b`: `trust` says how much one believes that the coin picked `a`
and not `b`, for each outcome. If it picked something else, nothing happens. -/
noncomputable def pairBet [DecidableEq A] (p : A → ℝ) (a b : A) (trust : Y → ℝ) (o : A × Y) : ℝ :=
  if o.1 = a then trust o.2 * (p a + p b) / p a
  else if o.1 = b then (1 - trust o.2) * (p a + p b) / p b else 1

/-- **Two Settings**: to bet that `a` gives more than `b` is fair if `a` is at most as high as `b`
on the scale. One only has to trust more in `a` the higher the outcome is. -/
theorem pair_fair {coin : Coin A Y} {world : World A Y} [DecidableEq A] (hs : Sound coin world)
    {u : A → S} {a b : A} (hab : a ≠ b) (hu : u a ≤ u b)
    {trust : (t : ℕ) → Past A Y t → Y → ℝ} (h0 : ∀ t h y, 0 ≤ trust t h y)
    (h1 : ∀ t h y, trust t h y ≤ 1) (hm : ∀ t h, Monotone (trust t h)) :
    FairTo coin (fun _ _ => Rising u) fun t h o => pairBet (coin t h) a b (trust t h) o where
  nonneg t h o := by
    have ha := hs.coin_pos t h a
    have hb := hs.coin_pos t h b
    have := h0 t h o.2
    have := sub_nonneg.mpr (h1 t h o.2)
    unfold pairBet
    split_ifs <;> positivity
  sum_le t h f hf := by
    have ha := (hs.coin_pos t h a).ne'
    have hb := (hs.coin_pos t h b).ne'
    have h2 : ∀ c, coin t h c * pairBet (coin t h) a b (trust t h) (c, f c) = coin t h c +
        ((if c = a then trust t h (f a) * (coin t h a + coin t h b) - coin t h a else 0) +
          if c = b then (1 - trust t h (f b)) * (coin t h a + coin t h b) - coin t h b else 0) := by
      intro c
      unfold pairBet
      by_cases hca : c = a
      · subst hca
        simp only [ite_true, hab, ite_false]
        field_simp
        ring
      · by_cases hcb : c = b
        · subst hcb
          simp only [hca, ite_true, ite_false]
          field_simp
          ring
        · simp [hca, hcb]
    rw [sum_congr rfl fun c _ => h2 c, sum_add_distrib, sum_add_distrib, hs.coin_sum]
    simp only [sum_ite_eq', mem_univ, ite_true]
    have h3 := hm t h (hf a b hu)
    nlinarith [hs.coin_pos t h a, hs.coin_pos t h b]

end Rising

/-! ## §3. Few comparisons are enough -/

section Certificates

variable {A ι P : Type*} [Fintype ι]

/-- A scale with hidden numbers `w`. `F a` says how often each hidden number counts for `a`. For
instance, if two quantities add up on some scale, there is a hidden number for each level of each of
them, and two of them count for each setting. -/
def scale (F : A → ι → ℝ) (w : ι → ℝ) (a : A) : ℝ := ∑ j, w j * F a j

/-- Comparisons `high i > low i`, each counted with a `weight`, are **balanced** if both sides use
each hidden number equally often. -/
def Balanced (F : A → ι → ℝ) (high low : P → A) (S : Finset P) (weight : P → ℝ) : Prop :=
  (∀ i ∈ S, 0 < weight i) ∧ ∀ j, ∑ i ∈ S, weight i * (F (high i) j - F (low i) j) = 0

/-- Every scale gets a comparison of a balanced list wrong. Some comparisons may be `sure`: one
knows that the scale gets them right, for instance since a dial is known to push upwards. Then it
gets another one wrong. -/
theorem Balanced.some_wrong {F : A → ι → ℝ} {high low : P → A} {S : Finset P} {weight : P → ℝ}
    (hb : Balanced F high low S weight) (w : ι → ℝ) {sure : Set P} (hS : ∃ i ∈ S, i ∉ sure)
    (hsure : ∀ i ∈ sure, scale F w (low i) ≤ scale F w (high i)) :
    ∃ i ∈ S, i ∉ sure ∧ scale F w (high i) ≤ scale F w (low i) := by
  by_contra hno
  push Not at hno
  have h1 : ∑ i ∈ S, weight i * (scale F w (high i) - scale F w (low i)) = 0 := by
    have : ∀ i, weight i * (scale F w (high i) - scale F w (low i)) =
        ∑ j, w j * (weight i * (F (high i) j - F (low i) j)) := fun i => by
      rw [scale, scale, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun i _ => this i, sum_comm]
    exact sum_eq_zero fun j _ => by rw [← mul_sum, hb.2 j, mul_zero]
  obtain ⟨i, hi, hni⟩ := hS
  have h2 : ∀ k ∈ S, 0 ≤ weight k * (scale F w (high k) - scale F w (low k)) := fun k hk => by
    refine mul_nonneg (hb.1 k hk).le (sub_nonneg.mpr ?_)
    by_cases h : k ∈ sure
    · exact hsure k h
    · exact (hno k hk h).le
  exact (sum_pos' h2 ⟨i, hi, mul_pos (hb.1 i hi) (sub_pos.mpr (hno i hi hni))⟩).ne' h1

/-- **Few Comparisons Are Enough**: take finitely many comparisons. If no scale gets them all right,
there is a balanced list with at most one comparison more than the differences between the settings
have dimensions. So it is at most one more than there are hidden numbers. If two dials with `r` and
`c` levels add up, it is at most `r + c - 1`. -/
theorem few_comparisons [Finite P] [Nonempty P] (F : A → ι → ℝ) (high low : P → A)
    (hno : ¬ ∃ w, ∀ i, scale F w (low i) < scale F w (high i)) :
    ∃ (S : Finset P) (weight : P → ℝ), S.Nonempty ∧
      S.card ≤ Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i => fun j => F (high i) j - F (low i) j)) + 1 ∧
      Balanced F high low S weight := by
  classical
  have := Fintype.ofFinite P
  let v : P → ι → ℝ := fun i j => F (high i) j - F (low i) j
  have h0 : (0 : ι → ℝ) ∈ convexHull ℝ (Set.range v) := by
    by_contra h0
    have hclosed : IsClosed (convexHull ℝ (Set.range v)) :=
      ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, c, hc0, hc⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed h0
    rw [map_zero] at hc0
    refine hno ⟨fun j => f (Pi.single j 1), fun i => ?_⟩
    have h1 := hc (v i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
    have h2 : f (v i) = ∑ j, f (Pi.single j 1) * v i j := by
      have h3 : v i = ∑ j, v i j • (Pi.single j 1 : ι → ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h3]
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have h4 : scale F (fun j => f (Pi.single j 1)) (high i) -
        scale F (fun j => f (Pi.single j 1)) (low i) = f (v i) := by
      rw [h2, scale, scale, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [v]; ring
    linarith
  rw [convexHull_eq_union] at h0
  simp only [Set.mem_iUnion] at h0
  obtain ⟨t, htv, hind, ht0⟩ := h0
  have hcard : t.card ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) + 1 := by
    have := AffineIndependent.card_le_finrank_succ hind
    simp only [Fintype.card_coe] at this
    refine this.trans (Nat.succ_le_succ (Submodule.finrank_mono ?_))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span (htv a.2)) (Submodule.subset_span (htv b.2))
  obtain ⟨w, hw0, hw1, hw⟩ := Finset.mem_convexHull'.mp ht0
  choose g hg using fun x : t => htv x.2
  have hgi : Function.Injective g := fun x y h => Subtype.ext (by rw [← hg x, ← hg y, h])
  let S : Finset P := univ.filter fun i => ∃ x : t, g x = i ∧ 0 < w x
  have hwg : ∀ x : t, w (v (g x)) = w x := fun x => by rw [hg]
  refine ⟨S, fun i => w (v i), ?_, ?_, ?_, ?_⟩
  · by_contra hS
    have h1 : ∀ x ∈ t, w x = 0 := fun x hx => le_antisymm (not_lt.mp fun h => hS
      ⟨g ⟨x, hx⟩, mem_filter.mpr ⟨mem_univ _, ⟨x, hx⟩, rfl, h⟩⟩) (hw0 x hx)
    rw [sum_eq_zero h1] at hw1
    exact zero_ne_one hw1
  · refine le_trans ?_ hcard
    have h1 : S ⊆ (univ : Finset t).image g := fun i hi => by
      obtain ⟨x, h, -⟩ := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨x, mem_univ x, h⟩
    exact (card_le_card h1).trans (card_image_le.trans (by simp))
  · intro i hi
    obtain ⟨x, rfl, h⟩ := (mem_filter.mp hi).2
    exact h.trans_eq (hwg x).symm
  · intro j
    have h1 : S = (univ.filter fun x : t => 0 < w x).image g := by
      ext i
      simp [S, and_comm]
    rw [h1, sum_image fun x _ y _ h => hgi h]
    have h2 := congrFun hw j
    rw [Finset.sum_apply, ← sum_coe_sort t fun x => (w x • x) j] at h2
    rw [sum_filter]
    refine Eq.trans ?_ h2
    refine sum_congr rfl fun x _ => ?_
    have h3 : F (high (g x)) j - F (low (g x)) j = (x : ι → ℝ) j := congrFun (hg x) j
    split_ifs with h
    · rw [h3, Pi.smul_apply, smul_eq_mul]
      exact congrArg (· * _) (hwg x)
    · rw [le_antisymm (not_lt.mp h) (hw0 x x.2), zero_smul, Pi.zero_apply]

end Certificates

/-! ## §4. The verdict -/

section Verdict

variable {A Y M ι P : Type*} [Fintype A] [Fintype Y] [DecidableEq A] [LinearOrder Y] [Fintype ι]
  [Fintype P] {coin : Coin A Y} {world : World A Y}

open Classical in
/-- **The Verdict**: bet on many comparisons at once, and give a share to each of them. If a
balanced list of them becomes certain, no scale fits. This is wrong with a chance of at most `δ`. If
there are several laws, each comparison is within one of them, but the list may use them all. -/
theorem no_scale_fits (hs : Sound coin world) {law : A → M} {F : A → ι → ℝ} {w₀ : ι → ℝ}
    {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ}
    (hL : Obeys world (fun _ _ => Rising (several law (scale F w₀))) draw) {high low : P → A}
    (hlaw : ∀ i, law (high i) = law (low i)) (hne : ∀ i, high i ≠ low i)
    {trust : P → (t : ℕ) → Past A Y t → Y → ℝ} (h0 : ∀ i t h y, 0 ≤ trust i t h y)
    (h1 : ∀ i t h y, trust i t h y ≤ 1)
    (hm : ∀ i t h, Monotone (trust i t h)) {share : P → ℝ} (hsh : ∀ i, 0 < share i)
    (hsh1 : ∑ i, share i ≤ 1) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ (S : Finset P) (weight : P → ℝ), S.Nonempty ∧
      Balanced F high low S weight ∧ ∀ i ∈ S, ∃ (t : ℕ) (ht : t ≤ T), 1 / (share i * δ) ≤
        winnings (fun t h o => pairBet (coin t h) (high i) (low i) (trust i t h) o) t (upTo ht h)),
      probability (run coin world) T h ≤ δ := by
  let Wrong := {i : P // scale F w₀ (high i) ≤ scale F w₀ (low i)}
  have hfair := fun i : Wrong => pair_fair hs (hne i) (several_le.mpr ⟨hlaw i, i.2⟩)
    (h0 i) (h1 i) (hm i)
  refine (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
    (probability_pos hs.proper T h).le).trans (late_claims (Θ := Wrong) hs.proper
      (fun i => (hfair i).nonneg) (fun i => (hfair i).mean_le hL) (share := fun i => share i)
      (fun i => hsh i) (le_trans ?_ hsh1) hδ T)
  · obtain ⟨S, weight, hS, hb, hsure⟩ := (mem_filter.mp hh).2
    obtain ⟨i, hi, -, hwrong⟩ := hb.some_wrong w₀ (sure := ∅) (by simpa [Finset.Nonempty] using hS)
      (by simp)
    exact mem_filter.mpr ⟨mem_univ h, ⟨i, hwrong⟩, hsure i hi⟩
  · rw [← sum_subtype (univ.filter fun i => scale F w₀ (high i) ≤ scale F w₀ (low i)) (by simp)
      share]
    exact sum_le_univ_sum_of_nonneg fun i => (hsh i).le

end Verdict

section Proposals

variable {A Y K I Φ : Type*} [Fintype A] [Fintype Y] [Fintype K]

/-- What has been proposed stays as it is. -/
def Stays (list : (t : ℕ) → Past A Y t → Option Φ) : Prop :=
  ∀ (T : ℕ) (h : Past A Y T) (t : ℕ) (ht : t ≤ T) φ, list t (upTo ht h) = some φ → list T h = some φ

open Classical in
/-- **Proposals**: at any time one may propose something with many parts, of which at least one must
be wrong if the claim is true. One starts from zero and bets on all parts of it. Each proposal pays
only for its number, and not for its parts. Then the chance that every part of a proposal is ever
certain is at most `δ`, if the claim is true. -/
theorem proposals {r : Chances (A × Y)} (hr : Proper r)
    {list : K → (t : ℕ) → Past A Y t → Option Φ} (hlist : ∀ k, Stays (list k))
    {pays : K → I → (t : ℕ) → Past A Y t → A × Y → ℝ} (h0 : ∀ k i t h o, 0 ≤ pays k i t h o)
    (wait : ∀ k i t h, list k t h = none → ∀ o, pays k i t h o = 1) {parts : Φ → Set I}
    {wrong : Φ → I} (h1 : ∀ k t h φ, list k t h = some φ →
      wrong φ ∈ parts φ ∧ ∑ o, r t h o * pays k (wrong φ) t h o ≤ 1)
    {share : K → ℝ} (hs : ∀ k, 0 < share k) (hs1 : ∑ k, share k ≤ 1) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ k φ, list k T h = some φ ∧
      ∀ i ∈ parts φ, ∃ (t : ℕ) (ht : t ≤ T),
        1 / (share k * δ) ≤ winnings (pays k i) t (upTo ht h)), probability r T h ≤ δ := by
  -- Whoever knows the truth follows, in each list, the comparison that is wrong.
  let follow : K → (t : ℕ) → Past A Y t → A × Y → ℝ := fun k t h o =>
    match list k t h with
    | none => 1
    | some φ => pays k (wrong φ) t h o
  have hmean : ∀ k t h, ∑ o, r t h o * follow k t h o ≤ 1 := fun k t h => by
    cases hk : list k t h with
    | none => simp [follow, hk, hr.sum_one t h]
    | some φ => simpa [follow, hk] using (h1 k t h φ hk).2
  refine (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
    (probability_pos hr T h).le).trans (late_claims hr (pays := follow) (fun k t h o => ?_) hmean
      hs hs1 hδ T)
  · obtain ⟨k, φ, hφ, hall⟩ := (mem_filter.mp hh).2
    obtain ⟨t, ht, hwin⟩ := hall _ (h1 k T h φ hφ).1
    refine mem_filter.mpr ⟨mem_univ h, k, t, ht, hwin.trans (le_of_eq ?_)⟩
    clear hwin
    induction t with
    | zero => rfl
    | succ t ih =>
      have h2 : Fin.init (upTo ht h) = upTo (Nat.le_of_succ_le ht) h := rfl
      rw [winnings, winnings, h2, ih (Nat.le_of_succ_le ht)]
      congr 1
      cases hk : list k t (upTo (Nat.le_of_succ_le ht) h) with
      | none => simp only [follow, hk, wait k _ t _ hk]
      | some φ' =>
        have h3 := hlist k T h t (Nat.le_of_succ_le ht) φ' hk
        rw [hφ, Option.some.injEq] at h3
        simp only [follow, hk, h3]
  · simp only [follow]
    cases list k t h with
    | none => exact zero_le_one
    | some φ => exact h0 ..

variable {M ι : Type*} [DecidableEq A] [LinearOrder Y] [Fintype ι] {coin : Coin A Y}
  {world : World A Y}

/-- The bets on one comparison of a list: nothing happens until somebody proposes the list. -/
noncomputable def listBet (coin : Coin A Y) (list : (t : ℕ) → Past A Y t → Option Φ)
    (trust : (t : ℕ) → Past A Y t → Y → ℝ) (p : A × A) (t : ℕ) (h : Past A Y t) (o : A × Y) : ℝ :=
  if list t h = none then 1 else pairBet (coin t h) p.1 p.2 (trust t h) o

open Classical in
/-- **Proposed Lists**: this is what the program in `tools/lab` does. At any time one proposes a
balanced list of comparisons, perhaps with some that one is `sure` of. If all others become certain,
no scale fits. This is wrong with a chance of at most `δ`, and a list pays only for its number. -/
theorem proposed_lists (hs : Sound coin world) {law : A → M} {F : A → ι → ℝ} {w₀ : ι → ℝ}
    {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ}
    (hL : Obeys world (fun _ _ => Rising (several law (scale F w₀))) draw) {sure : Set (A × A)}
    (hsure : ∀ p ∈ sure, scale F w₀ p.2 ≤ scale F w₀ p.1)
    {list : K → (t : ℕ) → Past A Y t → Option (Finset (A × A))} (hlist : ∀ k, Stays (list k))
    (hbal : ∀ k t h S, list k t h = some S → (∃ p ∈ S, p ∉ sure) ∧
      (∀ p ∈ S, p.1 ≠ p.2 ∧ law p.1 = law p.2) ∧
      ∃ weight, Balanced F Prod.fst Prod.snd S weight)
    {trust : K → A × A → (t : ℕ) → Past A Y t → Y → ℝ} (h0 : ∀ k p t h y, 0 ≤ trust k p t h y)
    (h1 : ∀ k p t h y, trust k p t h y ≤ 1) (hm : ∀ k p t h, Monotone (trust k p t h))
    {share : K → ℝ} (hsh : ∀ k, 0 < share k) (hsh1 : ∑ k, share k ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ k S, list k T h = some S ∧
      ∀ p ∈ {p | p ∈ S ∧ p ∉ sure}, ∃ (t : ℕ) (ht : t ≤ T), 1 / (share k * δ) ≤
        winnings (listBet coin (list k) (trust k p) p) t (upTo ht h)),
      probability (run coin world) T h ≤ δ := by
  let Bad : Finset (A × A) → A × A → Prop := fun S p =>
    p ∈ S ∧ p ∉ sure ∧ scale F w₀ p.1 ≤ scale F w₀ p.2
  have : Nonempty A := by
    by_contra h
    have := not_nonempty_iff.mp h
    simpa using hs.coin_sum 0 Fin.elim0
  let wrong : Finset (A × A) → A × A := fun S =>
    if h : ∃ p, Bad S p then h.choose else Classical.arbitrary _
  let pays : K → A × A → (t : ℕ) → Past A Y t → A × Y → ℝ := fun k p =>
    listBet coin (list k) (trust k p) p
  let parts : Finset (A × A) → Set (A × A) := fun S => {p | p ∈ S ∧ p ∉ sure}
  have hpos : ∀ k p t h o, 0 ≤ pays k p t h o := fun k p t h o => by
    simp only [pays]
    unfold listBet pairBet
    have ha := hs.coin_pos t h p.1
    have hb := hs.coin_pos t h p.2
    have h2 := h0 k p t h o.2
    have h3 := sub_nonneg.mpr (h1 k p t h o.2)
    split_ifs <;> positivity
  have hfair : ∀ k t h S, list k t h = some S →
      wrong S ∈ parts S ∧ ∑ o, run coin world t h o * pays k (wrong S) t h o ≤ 1 := by
    intro k t h S hk
    obtain ⟨hne, hpair, weight, hb⟩ := hbal k t h S hk
    have hex : ∃ p, Bad S p := by
      obtain ⟨p, hp⟩ := hb.some_wrong w₀ hne hsure
      exact ⟨p, hp⟩
    have hw : wrong S = hex.choose := by simp only [wrong, hex, dite_true]
    obtain ⟨hmem, hnot, hle⟩ := hex.choose_spec
    rw [← hw] at hmem hnot hle
    refine ⟨⟨hmem, hnot⟩, ?_⟩
    simp only [pays, listBet, hk, reduceCtorEq, ite_false]
    exact (pair_fair hs (hpair _ hmem).1 (several_le.mpr ⟨(hpair _ hmem).2, hle⟩) (h0 k _) (h1 k _)
      (hm k _)).mean_le hL t h
  have key := proposals hs.proper hlist hpos (fun k p t h hk o => by simp [pays, listBet, hk])
    hfair hsh hsh1 hδ T
  refine (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
    (probability_pos hs.proper T h).le).trans key
  have hh := ((@Finset.mem_filter _ _ (_) _ _).mp hh).2
  exact (@Finset.mem_filter _ _ (_) _ _).mpr ⟨mem_univ h, hh⟩

end Proposals

/-! ## §5. What an unknown scale costs -/

section Price

variable {A S Y : Type*} [Fintype A] [Fintype Y] {coin : Coin A Y} {world : World A Y}

open Classical in
/-- **What "Some" Costs**: let there be `m` worlds in which the claim is true, and let each of them
differ from the real one only in its own part of the settings, by the factor `ρ`. A round can speak
against only one of them, so no judge wins more than the factor `ρ ^ (1 / m)` in a round. -/
theorem price_of_some (hs : Sound coin world) {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {part : Fin m → A → Prop} (hpart : ∀ a i j, part i a → part j a → i = j)
    {other : Fin m → World A Y} (hso : ∀ i, Sound coin (other i))
    (hnear : ∀ i t h a y, world t h a y ≤ (if part i a then ρ else 1) * other i t h a y)
    {δ : ℝ} {T : ℕ} (R : Finset (Past A Y T))
    (hR : ∀ i, ∑ h ∈ R, probability (run coin (other i)) T h ≤ δ) :
    ∑ h ∈ R, probability (run coin world) T h ≤ ρ ^ ((T : ℝ) / m) * δ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hc0 : ∀ i a, 0 < (if part i a then ρ else 1 : ℝ) := fun i a => by split_ifs <;> linarith
  -- Each round helps against at most one of the scales.
  have hone : ∀ a, ∏ i, (if part i a then ρ else 1 : ℝ) ≤ ρ := fun a => by
    by_cases h : ∃ i, part i a
    · obtain ⟨i, hi⟩ := h
      rw [prod_eq_single i (fun j _ hj => ite_eq_right fun h => hj (hpart a j i h hi))
        (fun h => absurd (mem_univ i) h), ite_eq_left hi]
    · rw [prod_eq_one fun i _ => ite_eq_right fun h1 => h ⟨i, h1⟩]
      exact hρ
  have key : ∀ i (t : ℕ) (h : Past A Y t), probability (run coin world) t h ≤
      (∏ s, if part i (h s).1 then ρ else 1) * probability (run coin (other i)) t h := by
    intro i t
    induction t with
    | zero => simp [probability]
    | succ t ih =>
      intro h
      rw [Fin.prod_univ_castSucc, probability, probability]
      have h1 : run coin world t (Fin.init h) (h (Fin.last t)) ≤
          (if part i (h (Fin.last t)).1 then ρ else 1) *
            run coin (other i) t (Fin.init h) (h (Fin.last t)) := by
        simp only [run]
        have := mul_le_mul_of_nonneg_left (hnear i t (Fin.init h) (h (Fin.last t)).1
          (h (Fin.last t)).2) (hs.coin_pos t (Fin.init h) (h (Fin.last t)).1).le
        linarith
      refine (mul_le_mul (ih (Fin.init h)) h1 (hs.proper.pos ..).le (mul_nonneg
        (prod_nonneg fun s _ => (hc0 i _).le) (probability_pos (hso i).proper t _).le)).trans
        (le_of_eq ?_)
      exact mul_mul_mul_comm _ _ _ _
  have hpath : ∀ h : Past A Y T, probability (run coin world) T h ≤
      ρ ^ ((T : ℝ) / m) * ∑ i, 1 / (m : ℝ) * probability (run coin (other i)) T h := fun h => by
    have hP := probability_pos hs.proper T h
    have hQ := fun i => probability_pos (hso i).proper T h
    have hall : ∏ i, ∏ s, (if part i (h s).1 then ρ else 1 : ℝ) ≤ ρ ^ T := by
      rw [prod_comm]
      exact (prod_le_prod₀ (fun s _ => prod_nonneg fun i _ => (hc0 i _).le)
        fun s _ => hone (h s).1).trans (by simp)
    have hprod0 : ∀ i, 0 ≤ ∏ s, (if part i (h s).1 then ρ else 1 : ℝ) := fun i =>
      prod_nonneg fun s _ => (hc0 i _).le
    calc probability (run coin world) T h
        = ∏ _i : Fin m, probability (run coin world) T h ^ (1 / (m : ℝ)) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hP.le,
            one_div_mul_cancel hm0.ne', Real.rpow_one]
      _ ≤ ∏ i, ((∏ s, if part i (h s).1 then ρ else 1) *
            probability (run coin (other i)) T h) ^ (1 / (m : ℝ)) :=
          prod_le_prod₀ (fun i _ => Real.rpow_nonneg hP.le _) fun i _ =>
            Real.rpow_le_rpow hP.le (key i T h) (by positivity)
      _ = (∏ i, ∏ s, if part i (h s).1 then ρ else 1) ^ (1 / (m : ℝ)) *
            ∏ i, probability (run coin (other i)) T h ^ (1 / (m : ℝ)) := by
          rw [← Real.finsetProd_rpow _ _ fun i _ => hprod0 i, ← prod_mul_distrib]
          exact prod_congr rfl fun i _ => Real.mul_rpow (hprod0 i) (hQ i).le
      _ ≤ (ρ ^ T) ^ (1 / (m : ℝ)) * ∑ i, 1 / (m : ℝ) * probability (run coin (other i)) T h := by
          refine mul_le_mul (Real.rpow_le_rpow (prod_nonneg fun i _ => hprod0 i) hall
            (by positivity)) (Real.geom_mean_le_arith_mean_weighted univ _ _
              (fun i _ => by positivity) ?_ fun i _ => (hQ i).le)
            (prod_nonneg fun i _ => Real.rpow_nonneg (hQ i).le _) (by positivity)
          simp [hm0.ne']
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, mul_one_div]
  calc _ ≤ ∑ h ∈ R, ρ ^ ((T : ℝ) / m) *
        ∑ i, 1 / (m : ℝ) * probability (run coin (other i)) T h := sum_le_sum fun h _ => hpath h
    _ = ρ ^ ((T : ℝ) / m) * ∑ i, 1 / (m : ℝ) *
        ∑ h ∈ R, probability (run coin (other i)) T h := by
        rw [← mul_sum, sum_comm]
        simp only [mul_sum]
    _ ≤ ρ ^ ((T : ℝ) / m) * ∑ _i : Fin m, 1 / (m : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hR i) (by positivity)) (by positivity)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- **Hard to Tell from All of Them**: compare a world with many others, which have shares that add
up to `1`. Say how unlike it is to each of them in a round, and take the mean of this. Then whatever
seldom happens in all the others cannot happen often here, unless one waits long enough. -/
theorem hard_to_tell_from_all {O I : Type*} [Fintype O] [Fintype I] {r : Chances O}
    {q : I → Chances O} (hq : ∀ i, Proper (q i)) {share : I → ℝ} (h0 : ∀ i, 0 ≤ share i)
    (h1 : ∑ i, share i = 1) {e : ℝ}
    (he : ∀ t h, ∑ i, share i * ∑ o, r t h o ^ 2 / q i t h o ≤ 1 + e) {T : ℕ}
    (B : Finset (Fin T → O)) :
    (∑ h ∈ B, probability r T h) ^ 2 ≤
      (1 + e) ^ T * ∑ i, share i * ∑ h ∈ B, probability (q i) T h := by
  -- The geometric mean of the others is a product over the rounds, too.
  let m : Chances O := fun t h o => ∏ i, q i t h o ^ share i
  have hm : ∀ t h o, 0 < m t h o := fun t h o =>
    prod_pos fun i _ => Real.rpow_pos_of_pos ((hq i).pos t h o) _
  have hrun : ∀ t h, probability m t h = ∏ i, probability (q i) t h ^ share i := by
    intro t
    induction t with
    | zero => simp [probability]
    | succ t ih =>
      intro h
      simp only [probability]
      rw [ih, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ =>
        (Real.mul_rpow (probability_pos (hq i) t _).le ((hq i).pos ..).le).symm
  have hround : ∀ t h, ∑ o, r t h o ^ 2 / m t h o ≤ 1 + e := fun t h => by
    refine le_trans ?_ (he t h)
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun o _ => ?_
    have h2 : (m t h o)⁻¹ = ∏ i, (q i t h o)⁻¹ ^ share i := by
      simp only [m, ← prod_inv_distrib]
      exact prod_congr rfl fun i _ => (Real.inv_rpow ((hq i).pos ..).le _).symm
    rw [div_eq_mul_inv, h2]
    refine (mul_le_mul_of_nonneg_left (Real.geom_mean_le_arith_mean_weighted univ share
      (fun i => (q i t h o)⁻¹) (fun i _ => h0 i) h1 fun i _ =>
        (inv_pos.mpr ((hq i).pos t h o)).le) (sq_nonneg _)).trans (le_of_eq ?_)
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  refine (hard_to_tell hm hround B).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg
    ((sum_nonneg fun o _ => div_nonneg (sq_nonneg _) (hm 0 Fin.elim0 o).le).trans
      (hround 0 Fin.elim0)) _))
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun h _ => ?_
  rw [hrun]
  exact Real.geom_mean_le_arith_mean_weighted univ share _ (fun i _ => h0 i) h1
    fun i _ => (probability_pos (hq i) T h).le

/-- How well one can tell two settings apart by one outcome of each: `0` if they give the same, and
never more than `1`. If the outcomes have normal errors `σ` and the means differ by a small `g`,
this is about `(g / 2 σ) ^ 2`. -/
noncomputable def apart (p q : Y → ℝ) : ℝ := ∑ y, (p y - q y) ^ 2 / (2 * (p y + q y))

theorem apart_eq {p q : Y → ℝ} (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (hp1 : ∑ y, p y = 1)
    (hq1 : ∑ y, q y = 1) : ∑ y, p y ^ 2 / ((p y + q y) / 2) = 1 + apart p q := by
  have h : ∀ y, p y ^ 2 / ((p y + q y) / 2) =
      (3 * p y - q y) / 2 + (p y - q y) ^ 2 / (2 * (p y + q y)) := fun y => by
    have := (add_pos (hp y) (hq y)).ne'
    field_simp
    ring
  rw [sum_congr rfl fun y _ => h y, sum_add_distrib, ← sum_div, sum_sub_distrib, ← mul_sum, hp1,
    hq1, apart]
  norm_num

variable [Preorder S] [DecidableEq A] [LinearOrder Y]

/-- The scale `u` gets everything right that `u₀` gets right, except for one thing: `p` is above `q`
for `u₀`, and not for `u`. So for `u₀` no other setting is between the two. -/
structure OnlyWrong (u₀ u : A → S) (p q : A) : Prop where
  right : u₀ q ≤ u₀ p
  wrong : u p ≤ u q
  only : ∀ a b, u a ≤ u b → u₀ a ≤ u₀ b ∨ a = p ∧ b = q

/-- The same table, with the same value at two settings. -/
def level (p q : A) (f : A → Y) (v : Y) : A → Y := fun a => if a = p ∨ a = q then v else f a

omit [Fintype A] [Fintype Y] in
theorem level_rising {u₀ u : A → S} {p q : A} (hu : OnlyWrong u₀ u p q) {f : A → Y}
    (hf : f ∈ Rising u₀) {v : Y} (hv1 : f q ≤ v) (hv2 : v ≤ f p) : level p q f v ∈ Rising u := by
  intro a b hab
  have up : ∀ c, c ≠ p → c ≠ q → u p ≤ u c ∨ u q ≤ u c → v ≤ f c := fun c hcp hcq h => by
    have h4 : u p ≤ u c := h.elim id fun h => hu.wrong.trans h
    exact hv2.trans (hf p c ((hu.only p c h4).elim id fun h => absurd h.2 hcq))
  have down : ∀ c, c ≠ p → c ≠ q → u c ≤ u p ∨ u c ≤ u q → f c ≤ v := fun c hcp hcq h => by
    have h4 : u c ≤ u q := h.elim (fun h => h.trans hu.wrong) id
    exact (hf c q ((hu.only c q h4).elim id fun h => absurd h.1 hcp)).trans hv1
  unfold level
  split_ifs with ha hb hb
  · exact le_rfl
  · push Not at hb
    exact up b hb.1 hb.2 (by rcases ha with rfl | rfl <;> simp [hab])
  · push Not at ha
    exact down a ha.1 ha.2 (by rcases hb with rfl | rfl <;> simp [hab])
  · push Not at ha
    exact hf a b ((hu.only a b hab).elim id fun h => absurd h.1 ha.1)

/-- The same world, but one cannot tell two of its settings apart. -/
noncomputable def merged (world : World A Y) (p q : A) : World A Y := fun t h a y =>
  if a = p ∨ a = q then (world t h p y + world t h q y) / 2 else world t h a y

omit [LinearOrder Y] in
theorem merged_sound (hs : Sound coin world) (p q : A) : Sound coin (merged world p q) :=
  ⟨hs.coin_pos, hs.coin_sum, fun t h a y => by
    have := hs.world_pos t h
    simp only [merged]
    split_ifs
    · exact div_pos (add_pos (this _ _) (this _ _)) two_pos
    · exact this a y, fun t h a => by
    simp only [merged]
    split_ifs
    · rw [← sum_div, sum_add_distrib, hs.world_sum, hs.world_sum]
      norm_num
    · exact hs.world_sum t h a⟩

/-- If a scale gets only one comparison wrong, it is right in the world that merges its settings. -/
theorem merged_obeys {u₀ u : A → S} {p q : A} (hu : OnlyWrong u₀ u p q)
    {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ} (hL : Obeys world (fun _ _ => Rising u₀) draw) :
    ∃ draw', Obeys (merged world p q) (fun _ _ => Rising u) draw' := by
  classical
  refine ⟨fun t h g => ∑ f, draw t h f * ((if level p q f (f p) = g then 1 / 2 else 0) +
      if level p q f (f q) = g then 1 / 2 else 0), ?_, ?_, ?_, ?_⟩
  · intro t h g
    exact sum_nonneg fun f _ => mul_nonneg (hL.nonneg t h f) (by split_ifs <;> norm_num)
  · intro t h
    rw [sum_comm]
    simp only [← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    norm_num
    exact hL.sum_one t h
  · intro t h g hg
    obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero hg
    have hrise := hL.allowed t h f (left_ne_zero_of_mul hf)
    have hle : f q ≤ f p := hrise _ _ hu.right
    have h4 := right_ne_zero_of_mul hf
    by_cases h5 : level p q f (f p) = g
    · exact h5 ▸ level_rising hu hrise hle le_rfl
    · by_cases h6 : level p q f (f q) = g
      · exact h6 ▸ level_rising hu hrise le_rfl hle
      · simp [h5, h6] at h4
  · intro t h a y
    have h4 : ∀ v : (A → Y) → Y, ∑ g with g a = y, ∑ f, draw t h f *
        (if level p q f (v f) = g then 1 / 2 else 0) =
          ∑ f with level p q f (v f) a = y, draw t h f / 2 := fun v => by
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun f _ => ?_
      rw [← mul_sum, sum_ite_eq]
      simp only [mem_filter, mem_univ, true_and]
      split_ifs <;> ring
    simp only [mul_add, sum_add_distrib]
    rw [h4, h4, ← sum_div, ← sum_div]
    simp only [merged, level]
    split_ifs with ha
    · rw [hL.shows t h p y, hL.shows t h q y]
      ring
    · rw [hL.shows t h a y]
      ring

variable {u₀ : A → S} {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ} {m : ℕ} {high low : Fin m → A}
  {u : Fin m → A → S}

/-- **The Price of an Unknown Scale**: let the outcome rise with `u₀`, which need not be allowed.
Take `m` comparisons that it gets right, without a common setting. For each of them let there be an
allowed scale `u i` that gets only this one wrong. Suppose that a judge condemns "some allowed scale
is right" with a chance of at most `δ` if it is true. Then the judge condemns it here with a chance
of at most `2 ^ (T / m) * δ` after `T` rounds, for every way to choose the settings. So one needs
`m` times as many rounds as for a claim that loses a factor of `2` in each. -/
theorem price_of_a_scale (hs : Sound coin world) (hL : Obeys world (fun _ _ => Rising u₀) draw)
    (hm : 0 < m) (hdis : ∀ a i j, (a = high i ∨ a = low i) → (a = high j ∨ a = low j) → i = j)
    (hu : ∀ i, OnlyWrong u₀ (u i) (high i) (low i)) {δ : ℝ} {T : ℕ}
    (R : Finset (Past A Y T)) (hR : ∀ i world' draw', Sound coin world' →
      Obeys world' (fun _ _ => Rising (u i)) draw' →
        ∑ h ∈ R, probability (run coin world') T h ≤ δ) :
    ∑ h ∈ R, probability (run coin world) T h ≤ 2 ^ ((T : ℝ) / m) * δ := by
  classical
  refine price_of_some hs hm one_le_two (part := fun i a => a = high i ∨ a = low i) hdis
    (fun i => merged_sound hs (high i) (low i)) (fun i t h a y => ?_) R fun i => ?_
  · have := hs.world_pos t h
    simp only [merged]
    split_ifs with ha
    · rcases ha with rfl | rfl <;> linarith [this (high i) y, this (low i) y]
    · rw [one_mul]
  · obtain ⟨draw', h⟩ := merged_obeys (hu i) hL
    exact hR i _ draw' (merged_sound hs _ _) h

/-- **The Price with Noise**: now let one round of each setting of a pair say at most `κ` about
which of the two is higher. Then one needs about `m * log (1 / δ) / κ` rounds. If `m` small gaps add
up to a violation `V`, each of them is about `V / m`, and `κ` is about `(V / 2 m σ) ^ 2`. So the
number of rounds grows with the third power of `m`, and falls with the square of the violation. -/
theorem price_with_noise (hs : Sound coin world) (hL : Obeys world (fun _ _ => Rising u₀) draw)
    (hm : 0 < m) (hdis : ∀ a i j, (a = high i ∨ a = low i) → (a = high j ∨ a = low j) → i = j)
    (hu : ∀ i, OnlyWrong u₀ (u i) (high i) (low i)) {κ : ℝ}
    (hκ : ∀ i t h, apart (world t h (high i)) (world t h (low i)) ≤ κ) {δ : ℝ} {T : ℕ}
    (R : Finset (Past A Y T)) (hR : ∀ i world' draw', Sound coin world' →
      Obeys world' (fun _ _ => Rising (u i)) draw' →
        ∑ h ∈ R, probability (run coin world') T h ≤ δ) :
    (∑ h ∈ R, probability (run coin world) T h) ^ 2 ≤ (1 + κ / m) ^ T * δ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hκ0 : 0 ≤ κ := (sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le
    (add_pos (hs.world_pos ..) (hs.world_pos ..)).le)).trans (hκ ⟨0, hm⟩ 0 Fin.elim0)
  have hproper := fun i => (merged_sound hs (high i) (low i)).proper
  have hone : ∀ i t h a, ∑ y, world t h a y ^ 2 / merged world (high i) (low i) t h a y ≤
      1 + if a = high i ∨ a = low i then κ else 0 := by
    intro i t h a
    have hp := hs.world_pos t h
    have h1 := hs.world_sum t h
    by_cases ha : a = high i ∨ a = low i
    · simp only [merged, ha, ite_true]
      rcases ha with rfl | rfl
      · rw [apart_eq (hp _) (hp _) (h1 _) (h1 _)]
        linarith [hκ i t h]
      · have h2 := apart_eq (hp (low i)) (hp (high i)) (h1 _) (h1 _)
        have h3 : apart (world t h (low i)) (world t h (high i)) =
            apart (world t h (high i)) (world t h (low i)) :=
          sum_congr rfl fun y _ => by rw [add_comm, ← neg_sub, neg_sq]
        simp only [add_comm (world t h (high i) _)]
        rw [h2, h3]
        linarith [hκ i t h]
    · simp only [merged, ha, ite_false, add_zero]
      refine le_of_eq ((sum_congr rfl fun y _ => ?_).trans (h1 a))
      rw [sq, mul_div_assoc, div_self (hp a y).ne', mul_one]
  have hround : ∀ t h, ∑ i : Fin m, 1 / (m : ℝ) * ∑ o, run coin world t h o ^ 2 /
      run coin (merged world (high i) (low i)) t h o ≤ 1 + κ / m := by
    intro t h
    have h2 : ∀ i, ∑ o, run coin world t h o ^ 2 / run coin (merged world (high i) (low i)) t h o =
        ∑ a, coin t h a * ∑ y, world t h a y ^ 2 / merged world (high i) (low i) t h a y := by
      intro i
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have h3 := (hs.coin_pos t h a).ne'
      have h4 := ((merged_sound hs (high i) (low i)).world_pos t h a y).ne'
      simp only [run]
      field_simp
    have h5 : ∀ a, ∑ i : Fin m, (if a = high i ∨ a = low i then κ else 0) ≤ κ := fun a => by
      by_cases h : ∃ i, a = high i ∨ a = low i
      · obtain ⟨i, hi⟩ := h
        rw [sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (hdis a j i h hi))
          (fun h => absurd (mem_univ i) h), ite_eq_left hi]
      · rw [sum_eq_zero fun i _ => ite_eq_right fun h1 => h ⟨i, h1⟩]
        exact hκ0
    calc _ = ∑ a, coin t h a * (1 / (m : ℝ) * ∑ i : Fin m,
          ∑ y, world t h a y ^ 2 / merged world (high i) (low i) t h a y) := by
          simp only [h2, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring
      _ ≤ ∑ a, coin t h a * (1 + κ / m) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hs.coin_pos t h a).le
          have h6 := (sum_le_sum fun i (_ : i ∈ univ) => hone i t h a).trans
            (le_of_eq sum_add_distrib)
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h6
          rw [one_div, inv_mul_le_iff₀ hm0, mul_add, mul_one, mul_div_cancel₀ _ hm0.ne']
          linarith [h5 a]
      _ = _ := by rw [← sum_mul, hs.coin_sum, one_mul]
  have hshare : ∑ _i : Fin m, 1 / (m : ℝ) = 1 := by simp [hm0.ne']
  refine (hard_to_tell_from_all hproper (fun _ => by positivity) hshare hround R).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc _ ≤ ∑ _i : Fin m, 1 / (m : ℝ) * δ := sum_le_sum fun i _ => by
        obtain ⟨draw', h⟩ := merged_obeys (hu i) hL
        exact mul_le_mul_of_nonneg_left (hR i _ draw' (merged_sound hs _ _) h) (by positivity)
    _ = δ := by rw [← sum_mul, hshare, one_mul]

end Price

/-! ## §6. A ruler -/

section Ruler

/-- **Equal Steps**: the first quantity has the levels `f 0, f 1, …` on some scale, and the second
one `g₀` and `g₁`. If each step of the first makes up for the step of the second, all steps are
equally long. So each scale that fits says the same about them, up to its zero and its unit. -/
theorem equal_steps {f : ℕ → ℝ} {g₀ g₁ : ℝ} (h : ∀ i, f (i + 1) + g₀ = f i + g₁) (i : ℕ) :
    f i = f 0 + i * (g₁ - g₀) := by
  induction i with
  | zero => simp
  | succ i ih => push_cast; linarith [h i]

/-- **One Scale for Two Laws**: let the first law add `a` and `b` on some scale, and the second one
`c` and `b`. The step from `b₀` to `b₁` is at most as long as a step of `a`, and this one is at most
as long as the step from `b₂` to `b₃`. If the second law shows the opposite with a step of `c`, then
`b` has not the same scale in both laws, even if each law has one. It takes four comparisons. -/
theorem not_the_same_scale {a₀ a₁ b₀ b₁ b₂ b₃ c₀ c₁ : ℝ} (h1 : a₀ + b₁ ≤ a₁ + b₀)
    (h2 : a₁ + b₂ ≤ a₀ + b₃) (h3 : c₀ + b₃ < c₁ + b₂) : ¬ c₁ + b₀ ≤ c₀ + b₁ := by
  intro h4
  linarith

end Ruler

end Rati.Market.Experiment
