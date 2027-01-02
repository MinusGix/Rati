/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Laws
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Laws on an Unknown Scale

If fast trains run on fast trains, their speeds do not add up, but some function of them does. So a
law may be simple only on the right scale, and nobody tells us which one this is. Can one test that
there is such a scale? Then nothing is left of the numbers on the dials but their order. A scale
gives a number to each setting, and the claim is that the outcome rises with it.

* **`some_law`**: "one of these laws is true" is refuted once each of them is. This costs no
  confidence, however many they are, since only one of them has to be the true one.
* **`scale_bet`**, **`pair_fair`**: bets on a scale are fair if one believes the less in the high
  settings the higher the outcome is. For two settings, one bets that the lower one gives more. This
  allows all errors of the instruments that keep the order.
* **`few_comparisons`**: let the scale have `k` hidden numbers. If no scale gets all comparisons
  right, then at most `k + 1` of them show this: counted suitably, both sides use each hidden number
  equally often. So there is a short certificate that everybody can check.
* **`no_scale_fits`**, **`proposals`**: the verdict is fair. If one proposes a list of comparisons
  and starts from zero, it pays once for the whole list, and not for each comparison.
* **`price_of_a_scale`**: if there are `m` comparisons, and for each of them a scale that gets only
  this one wrong, then no judge wins more than `1 / m` bits in a round. So an unknown scale makes a
  law `m` times as dear. One gets this much without noise by coming back to these settings.
* **`equal_steps`**: if a step on one dial makes up for a step on the other, again and again, then
  all these steps are equally long on every scale that fits. So two dials make a ruler for each
  other.

## Background

Luce and Tukey (1964) showed that one can measure things in this way without any unit, from order
alone, and Scott (1964) that balanced lists are all that can go wrong. Here `few_comparisons` is
Carathéodory's theorem with a separating plane. In psychology such conditions are tested with other
statistics (Karabatsos 2001). Fast trains add up in their rapidity, the inverse hyperbolic tangent
of the speed.

## What is not covered

That a scale fits at finitely many settings does not mean that one fits everywhere. Small steps hide
small errors. `price_of_a_scale` counts rounds without noise. If the outcomes of two settings are
close, each comparison costs more. `scale_bet` is not yet used by the program.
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

variable {A Y : Type*}

/-- **A scale** gives a number to each setting. The outcome rises with it if a setting that is at
least as high on the scale never gives less. -/
def Rising [LE Y] (u : A → ℝ) : Set (A → Y) := {f | ∀ a b, u a ≤ u b → f a ≤ f b}

variable [Fintype A] [Fintype Y] [LinearOrder Y]

/-- Somebody sees the outcome and says how likely each setting is. The higher the outcome, the more
they believe that it was one of the settings that are low on the scale. -/
structure Contrary (u : A → ℝ) (belief : Y → A → ℝ) : Prop where
  nonneg : ∀ y a, 0 ≤ belief y a
  sum_le : ∀ y, ∑ a, belief y a ≤ 1
  sinks : ∀ D : Finset A, (∀ a ∈ D, ∀ b, u b ≤ u a → b ∈ D) → ∀ y z, y ≤ z →
    ∑ a ∈ D, belief y a ≤ ∑ a ∈ D, belief z a

/-- Such a belief finds the true setting less often than somebody who picks one at random, if the
outcome rises with the scale. -/
theorem Contrary.le_one {u : A → ℝ} {belief : Y → A → ℝ} (hb : Contrary u belief) {f : A → Y}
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
    {u : A → ℝ} {belief : (t : ℕ) → Past A Y t → Y → A → ℝ}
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

/-- **Two Settings**: to bet that `a` gives more than `b` is fair if `a` is not above `b` on the
scale. One only has to trust more in `a` the higher the outcome is. -/
theorem pair_fair {coin : Coin A Y} {world : World A Y} [DecidableEq A] (hs : Sound coin world)
    {u : A → ℝ} {a b : A} (hab : a ≠ b) (hu : u a ≤ u b)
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

/-- Every scale gets a comparison of a balanced list wrong. -/
theorem Balanced.some_wrong {F : A → ι → ℝ} {high low : P → A} {S : Finset P} {weight : P → ℝ}
    (hS : S.Nonempty) (hb : Balanced F high low S weight) (w : ι → ℝ) :
    ∃ i ∈ S, scale F w (high i) ≤ scale F w (low i) := by
  by_contra hno
  push Not at hno
  have h1 : ∑ i ∈ S, weight i * (scale F w (high i) - scale F w (low i)) = 0 := by
    have : ∀ i, weight i * (scale F w (high i) - scale F w (low i)) =
        ∑ j, w j * (weight i * (F (high i) j - F (low i) j)) := fun i => by
      rw [scale, scale, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun i _ => this i, sum_comm]
    exact sum_eq_zero fun j _ => by rw [← mul_sum, hb.2 j, mul_zero]
  exact (sum_pos (fun i hi => mul_pos (hb.1 i hi) (sub_pos.mpr (hno i hi))) hS).ne' h1

/-- **Few Comparisons Are Enough**: if no scale gets all comparisons right, there is a balanced list
with at most one comparison more than there are hidden numbers. -/
theorem few_comparisons [Finite P] [Nonempty P] (F : A → ι → ℝ) (high low : P → A)
    (hno : ¬ ∃ w, ∀ i, scale F w (low i) < scale F w (high i)) :
    ∃ (S : Finset P) (weight : P → ℝ), S.Nonempty ∧ S.card ≤ Fintype.card ι + 1 ∧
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
  have hcard : t.card ≤ Fintype.card ι + 1 := by
    have := AffineIndependent.card_le_finrank_succ hind
    simp only [Fintype.card_coe] at this
    exact this.trans (Nat.succ_le_succ ((Submodule.finrank_le _).trans (by simp)))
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

variable {A Y ι P : Type*} [Fintype A] [Fintype Y] [DecidableEq A] [LinearOrder Y] [Fintype ι]
  [Fintype P] {coin : Coin A Y} {world : World A Y}

open Classical in
/-- **The Verdict**: bet on many comparisons at once, and give a share to each of them. If a
balanced list of them becomes certain, no scale fits. This is wrong with a chance of at most `δ`. -/
theorem no_scale_fits (hs : Sound coin world) {F : A → ι → ℝ} {w₀ : ι → ℝ}
    {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ}
    (hL : Obeys world (fun _ _ => Rising (scale F w₀)) draw) {high low : P → A}
    (hne : ∀ i, high i ≠ low i) {trust : P → (t : ℕ) → Past A Y t → Y → ℝ}
    (h0 : ∀ i t h y, 0 ≤ trust i t h y) (h1 : ∀ i t h y, trust i t h y ≤ 1)
    (hm : ∀ i t h, Monotone (trust i t h)) {share : P → ℝ} (hsh : ∀ i, 0 < share i)
    (hsh1 : ∑ i, share i ≤ 1) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ (S : Finset P) (weight : P → ℝ), S.Nonempty ∧
      Balanced F high low S weight ∧ ∀ i ∈ S, ∃ (t : ℕ) (ht : t ≤ T), 1 / (share i * δ) ≤
        winnings (fun t h o => pairBet (coin t h) (high i) (low i) (trust i t h) o) t (upTo ht h)),
      probability (run coin world) T h ≤ δ := by
  let Wrong := {i : P // scale F w₀ (high i) ≤ scale F w₀ (low i)}
  have hfair := fun i : Wrong => pair_fair hs (hne i) i.2 (h0 i) (h1 i) (hm i)
  refine (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
    (probability_pos hs.proper T h).le).trans (late_claims (Θ := Wrong) hs.proper
      (fun i => (hfair i).nonneg) (fun i => (hfair i).mean_le hL) (share := fun i => share i)
      (fun i => hsh i) (le_trans ?_ hsh1) hδ T)
  · obtain ⟨S, weight, hS, hb, hsure⟩ := (mem_filter.mp hh).2
    obtain ⟨i, hi, hwrong⟩ := hb.some_wrong hS w₀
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
/-- **Proposals**: at any time one may propose something, such as a list of comparisons of which at
least one must be wrong if the claim is true. One starts from zero and bets on all parts of it. Each
proposal pays only for its number, and not for its parts. Then the chance that every part of a
proposal is ever certain is at most `δ`, if the claim is true. -/
theorem proposals {r : Chances (A × Y)} (hr : Proper r)
    {list : K → (t : ℕ) → Past A Y t → Option Φ} (hlist : ∀ k, Stays (list k))
    {pays : K → I → (t : ℕ) → Past A Y t → A × Y → ℝ} (h0 : ∀ k i t h o, 0 ≤ pays k i t h o)
    (wait : ∀ k i t h, list k t h = none → ∀ o, pays k i t h o = 1) (wrong : Φ → I)
    (h1 : ∀ k t h φ, list k t h = some φ → ∑ o, r t h o * pays k (wrong φ) t h o ≤ 1)
    {share : K → ℝ} (hs : ∀ k, 0 < share k) (hs1 : ∑ k, share k ≤ 1) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ univ.filter (fun h : Past A Y T => ∃ k φ, list k T h = some φ ∧
      ∀ i, ∃ (t : ℕ) (ht : t ≤ T), 1 / (share k * δ) ≤ winnings (pays k i) t (upTo ht h)),
      probability r T h ≤ δ := by
  -- Whoever knows the truth follows, in each list, the comparison that is wrong.
  let follow : K → (t : ℕ) → Past A Y t → A × Y → ℝ := fun k t h o =>
    match list k t h with
    | none => 1
    | some φ => pays k (wrong φ) t h o
  have hmean : ∀ k t h, ∑ o, r t h o * follow k t h o ≤ 1 := fun k t h => by
    cases hk : list k t h with
    | none => simp [follow, hk, hr.sum_one t h]
    | some φ => simpa [follow, hk] using h1 k t h φ hk
  refine (sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
    (probability_pos hr T h).le).trans (late_claims hr (pays := follow) (fun k t h o => ?_) hmean
      hs hs1 hδ T)
  · obtain ⟨k, φ, hφ, hall⟩ := (mem_filter.mp hh).2
    obtain ⟨t, ht, hwin⟩ := hall (wrong φ)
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

end Proposals

/-! ## §5. What an unknown scale costs -/

section Price

variable {A Y : Type*} [Fintype A] [Fintype Y] {coin : Coin A Y} {world : World A Y}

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

variable [DecidableEq A] [LinearOrder Y]

/-- The same table, with the same value at two settings. -/
def level (p q : A) (f : A → Y) (v : Y) : A → Y := fun a => if a = p ∨ a = q then v else f a

omit [Fintype A] [Fintype Y] in
/-- If `p` was just above `q`, and is just below on another scale, then the same value for both is
right on the other scale. -/
theorem level_rising {u₀ u : A → ℝ} {p q : A} (h1 : u₀ q ≤ u₀ p) (h2 : u p ≤ u q)
    (h3 : ∀ a b, u a ≤ u b → u₀ a ≤ u₀ b ∨ a = p ∧ b = q) {f : A → Y} (hf : f ∈ Rising u₀) {v : Y}
    (hv1 : f q ≤ v) (hv2 : v ≤ f p) : level p q f v ∈ Rising u := by
  intro a b hab
  have up : ∀ c, c ≠ p → c ≠ q → u p ≤ u c ∨ u q ≤ u c → v ≤ f c := fun c hcp hcq h => by
    have h4 : u p ≤ u c := h.elim id fun h => h2.trans h
    exact hv2.trans (hf p c ((h3 p c h4).elim id fun h => absurd h.2 hcq))
  have down : ∀ c, c ≠ p → c ≠ q → u c ≤ u p ∨ u c ≤ u q → f c ≤ v := fun c hcp hcq h => by
    have h4 : u c ≤ u q := h.elim (fun h => h.trans h2) id
    exact (hf c q ((h3 c q h4).elim id fun h => absurd h.1 hcp)).trans hv1
  unfold level
  split_ifs with ha hb hb
  · exact le_rfl
  · push Not at hb
    exact up b hb.1 hb.2 (by rcases ha with rfl | rfl <;> simp [hab])
  · push Not at ha
    exact down a ha.1 ha.2 (by rcases hb with rfl | rfl <;> simp [hab])
  · push Not at ha
    exact hf a b ((h3 a b hab).elim id fun h => absurd h.1 ha.1)

/-- **The Price of an Unknown Scale**: let the outcome rise with `u₀`, which need not be allowed.
Take `m` comparisons that it gets right, without a common setting. For each of them let there be an
allowed scale `u i` that gets only this one wrong. Then no judge wins more than the factor `2 ^ (1 /
m)` in a round against the claim that some allowed scale is right, for every way to choose the
settings. -/
theorem price_of_a_scale (hs : Sound coin world) {u₀ : A → ℝ}
    {draw : (t : ℕ) → Past A Y t → (A → Y) → ℝ} (hL : Obeys world (fun _ _ => Rising u₀) draw)
    {m : ℕ} (hm : 0 < m) {high low : Fin m → A}
    (hdis : ∀ a i j, (a = high i ∨ a = low i) → (a = high j ∨ a = low j) → i = j)
    {u : Fin m → A → ℝ} (h1 : ∀ i, u₀ (low i) ≤ u₀ (high i)) (h2 : ∀ i, u i (high i) ≤ u i (low i))
    (h3 : ∀ i a b, u i a ≤ u i b → u₀ a ≤ u₀ b ∨ a = high i ∧ b = low i) {δ : ℝ} {T : ℕ}
    (R : Finset (Past A Y T)) (hR : ∀ i world' draw', Sound coin world' →
      Obeys world' (fun _ _ => Rising (u i)) draw' →
        ∑ h ∈ R, probability (run coin world') T h ≤ δ) :
    ∑ h ∈ R, probability (run coin world) T h ≤ 2 ^ ((T : ℝ) / m) * δ := by
  classical
  let other : Fin m → World A Y := fun i t h a y => if a = high i ∨ a = low i
    then (world t h (high i) y + world t h (low i) y) / 2 else world t h a y
  let draw' : Fin m → (t : ℕ) → Past A Y t → (A → Y) → ℝ := fun i t h g =>
    ∑ f, draw t h f * ((if level (high i) (low i) f (f (high i)) = g then 1 / 2 else 0) +
      if level (high i) (low i) f (f (low i)) = g then 1 / 2 else 0)
  have hso : ∀ i, Sound coin (other i) := fun i =>
    ⟨hs.coin_pos, hs.coin_sum, fun t h a y => by
      have := hs.world_pos t h
      simp only [other]
      split_ifs
      · exact div_pos (add_pos (this _ _) (this _ _)) two_pos
      · exact this a y, fun t h a => by
      simp only [other]
      split_ifs
      · rw [← sum_div, sum_add_distrib, hs.world_sum, hs.world_sum]
        norm_num
      · exact hs.world_sum t h a⟩
  refine price_of_some hs hm one_le_two (part := fun i a => a = high i ∨ a = low i) hdis hso
    (fun i t h a y => ?_) R fun i => hR i (other i) (draw' i) (hso i) ⟨?_, ?_, ?_, ?_⟩
  · have := hs.world_pos t h
    simp only [other]
    split_ifs with ha
    · rcases ha with rfl | rfl <;> linarith [this (high i) y, this (low i) y]
    · rw [one_mul]
  · intro t h g
    exact sum_nonneg fun f _ => mul_nonneg (hL.nonneg t h f) (by split_ifs <;> norm_num)
  · intro t h
    simp only [draw']
    rw [sum_comm]
    simp only [← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    norm_num
    exact hL.sum_one t h
  · intro t h g hg
    obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero hg
    have hrise := hL.allowed t h f (left_ne_zero_of_mul hf)
    have hle : f (low i) ≤ f (high i) := hrise _ _ (h1 i)
    have h4 := right_ne_zero_of_mul hf
    by_cases h5 : level (high i) (low i) f (f (high i)) = g
    · exact h5 ▸ level_rising (h1 i) (h2 i) (h3 i) hrise hle le_rfl
    · by_cases h6 : level (high i) (low i) f (f (low i)) = g
      · exact h6 ▸ level_rising (h1 i) (h2 i) (h3 i) hrise le_rfl hle
      · simp [h5, h6] at h4
  · intro t h a y
    have h4 : ∀ v : (A → Y) → Y, ∑ g with g a = y, ∑ f, draw t h f *
        (if level (high i) (low i) f (v f) = g then 1 / 2 else 0) =
          ∑ f with level (high i) (low i) f (v f) a = y, draw t h f / 2 := fun v => by
      rw [sum_comm, sum_filter]
      refine sum_congr rfl fun f _ => ?_
      rw [← mul_sum, sum_ite_eq]
      simp only [mem_filter, mem_univ, true_and]
      split_ifs <;> ring
    simp only [draw', mul_add, sum_add_distrib]
    rw [h4, h4, ← sum_div, ← sum_div]
    simp only [other, level]
    split_ifs with ha
    · rw [hL.shows t h (high i) y, hL.shows t h (low i) y]
      ring
    · rw [hL.shows t h a y]
      ring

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

end Ruler

end Rati.Market.Experiment
