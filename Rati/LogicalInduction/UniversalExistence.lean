/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalApproximation

/-!
# Existence from finite cross-date tests

`exists_unrestricted_iff` classifies the shrinking evidence streams for which
there is a market safe against *all* trading schedules. Claims are countable.
Payoffs and worlds are arbitrary. The criterion only involves
finite lists of dated gambles with cancelling shares.

The field need only be Archimedean. The proof constructs a path approaching
one common system of lower price cuts in units of the uncertainty remaining
on each day. It does not assert an exact constant price, computability or
causality with respect to a previously unknown stream of evidence.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

variable {s t : Set World} {p r : Φ → R} {C : QuoteCone Φ R}
  {D ε η δ τ : R} {m n : ℕ}

/-- For an approximate quote, the apparent error term is itself controlled
by the upside we want to bound. Close this inequality with a near maximum. -/
theorem Covers.centered [Archimedean R] (cover : Covers W eval m D C)
    (hn : m ≤ n) (pay : Tracks C (W.atDay n) eval ε p)
    (localCap : FiniteUpside (W.atDay n) eval Set.univ) (pos : 0 < D)
    (slack : 0 < δ) (small : D * ε * (D + δ) ≤ δ / 2) :
    Centered (W.atDay n) eval p (D-1+δ) := by
  intro q risk w hw
  let b := value p q - 1
  let f (v : World) := value (eval v) q - b
  have low (v) (hv : v ∈ W.atDay n) : b ≤ value (eval v) q := by
    have h := risk v hv
    rw [profit_value] at h
    change -1 ≤ value (eval v) q - value p q at h
    unfold b
    linarith
  obtain ⟨B, cap⟩ := localCap q trivial b low
  have bound : BddAbove (f '' W.atDay n) := by
    refine ⟨B-b, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact sub_le_sub_right (cap _ hv) _
  obtain ⟨_, ⟨u, hu, rfl⟩, top⟩ := near_max (Set.Nonempty.image f ⟨w, hw⟩) bound
    (half_pos slack)
  let d := f u + δ/2
  have width : Spread (W.atDay n) eval q d := fun v hv y hy =>
    (sub_le_sub_left (low y hy) _).trans (top _ ⟨v, hv, rfl⟩)
  have hd : 0 ≤ d := (sub_nonneg.mpr (low w hw)).trans (top _ ⟨w, hw, rfl⟩)
  have ticket := pay _ _ (cover ⟨n, hn, q, b, low, u, hu⟩) d hd width
  change b + f u / D ≤ value p q + ε*d at ticket
  have le : f u ≤ D * (1 + ε*d) := by
    rw [mul_comm, ← div_le_iff₀ pos]
    unfold b at ticket
    linarith
  have below : D*ε < 1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ D+δ)
    linarith
  have lim : d ≤ D+δ := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr below)
    have eq : d = f u + δ/2 := rfl
    linarith only [le, small, eq]
  have win : f w ≤ d := top _ ⟨w, hw, rfl⟩
  rw [profit_value]
  change value (eval w) q - value p q ≤ _
  unfold f b at win
  linarith

/-- Two approximate representatives of the same cuts have to agree on
each portfolio to within the sum of the errors, even over different sets. -/
theorem Decides.distance (complete : Decides C) (left : Tracks C s eval ε p)
    (right : Tracks C t eval η r) {q : Portfolio Φ R} {d e : R}
    (hd : 0 ≤ d) (hs : Spread s eval q d) (he : 0 ≤ e) (ht : Spread t eval q e) :
    |value r q - value p q| ≤ ε*d + η*e := by
  have gap {u v : Φ → R} {S T : Set World} {a b f g : R}
      (hu : Tracks C S eval a u) (hv : Tracks C T eval b v)
      (hf : 0 ≤ f) (hS : Spread S eval q f) (hg : 0 ≤ g) (hT : Spread T eval q g) :
      value v q - value u q ≤ a*f + b*g := by
    by_contra! bad
    let c := (value u q + a*f + (value v q - b*g))/2
    rcases complete q c with l | r'
    · have h := hu q _ l f hf hS
      unfold c at h
      linarith
    · have h := hv _ _ r' g hg hT.neg
      rw [value_neg] at h
      unfold c at h
      linarith
  refine abs_sub_le_iff.mpr ⟨gap left right hd hs he ht, ?_⟩
  rw [add_comm]
  exact gap right left he ht hd hs

/-- Improving simultaneous approximations geometrically gives a uniform
variation bound even in an infinite-dimensional language. -/
theorem Decides.variation (complete : Decides C) (nn : 0 ≤ η)
    (track : ∀ n ≥ m, (W.atDay n).Nonempty →
      Tracks C (W.atDay n) eval (η * (1 / 2 : R) ^ (n + 1)) (P n)) :
    VariationAt W eval P m (2*η) := by
  intro n hn live H unit
  let e (i : ℕ) := η*(1/2 : R)^(i+1)
  have before (i : ℕ) (hi : i ≤ n) : (W.atDay i).Nonempty := live.mono (W.anti hi)
  calc
    _ ≤ ∑ i ∈ Finset.Ico m n, (2*η) * (1/2 : R)^(i+1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨mi, in'⟩ := Finset.mem_Ico.mp hi
      have gap := complete.distance (track i mi (before _ in'.le))
        (track (i+1) (by omega) (before _ in')) zero_le_one (unit _ hi)
        zero_le_one ((unit _ hi).mono (W.anti (Nat.le_succ i)))
      change |tick P i (H i)| ≤ e i * 1 + e (i+1) * 1 at gap
      have eq : e (i+1) = e i * (1/2) := by unfold e; rw [pow_succ, mul_assoc]
      have pos : 0 ≤ e i := by unfold e; positivity
      rw [eq] at gap
      unfold e at *
      linarith
    _ ≤ ∑ i ∈ Finset.range (n+1), (2*η) * (1/2 : R)^(i+1) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans (Nat.lt_succ_self n)))
        (fun _ _ _ => by positivity)
    _ ≤ 2*η := by
      rw [← Finset.mul_sum, Rati.Math.sum_half_pow_succ, mul_sub, mul_one]
      exact sub_le_self _ (by positivity)

/-- Every positive accuracy is available separately on every live date
of the tail. No consistency between the approximating quotes is required. -/
def Approximable (W : WorldStream World) (eval : World → Φ → R) (m : ℕ)
    (C : QuoteCone Φ R) : Prop :=
  ∀ i ≥ m, (W.atDay i).Nonempty → ∀ ε : R, 0 < ε → ∃ p, Tracks C (W.atDay i) eval ε p

/-- A single system of decisions meets all ticket demands and can be
rounded in the original field, in units of each day's portfolio spreads. -/
def Realizable (W : WorldStream World) (eval : World → Φ → R) (m : ℕ) (D : R) : Prop :=
  ∃ C : QuoteCone Φ R, Coherent C ∧ Decides C ∧ Covers W eval m D C ∧ Approximable W eval m C

omit [IsStrictOrderedRing R] in
theorem Realizable.balanced (test : Realizable W eval m D) : Balanced W eval m D := by
  obtain ⟨_, ok, _, cover, _⟩ := test
  exact cover.balanced ok

theorem Balanced.realizable [Archimedean R] [Countable Φ]
    (test : Balanced W eval m D) (pos : 0 < D) : Realizable W eval m D := by
  obtain ⟨C, ok, complete, cover⟩ := test.decide
  exact ⟨C, ok, complete, cover, fun i hi live _ he =>
    ok.tracks (cover.valid ok pos hi live) live he⟩

/-- Approximate the finite-test constant to arbitrary precision from
the very date tested, with as little price variation as desired. -/
theorem Realizable.approximate [Archimedean R]
    (test : Realizable W eval m D) (pos : 0 < D)
    (localCap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (slack : 0 < δ) (budget : 0 < τ) :
    ∃ P : Market Φ R, (∀ i ≥ m, Centered (W.atDay i) eval (P i) (D-1+δ)) ∧
      VariationAt W eval P m τ := by
  classical
  obtain ⟨C, _, complete, cover, approx⟩ := test
  let η := min (τ/2) ((δ/2)/(D*(D+δ)))
  have he : 0 < η := by unfold η; positivity
  have quotes (i : ℕ) : ∃ p, m ≤ i → (W.atDay i).Nonempty →
      Tracks C (W.atDay i) eval (η*(1/2 : R)^(i+1)) p := by
    by_cases h : m ≤ i ∧ (W.atDay i).Nonempty
    · obtain ⟨p, hp⟩ := approx i h.1 h.2 _
        (by positivity : 0 < η*(1/2 : R)^(i+1))
      exact ⟨p, fun _ _ => hp⟩
    exact ⟨0, fun hi live => (h ⟨hi, live⟩).elim⟩
  choose P track using quotes
  refine ⟨P, ?_, ?_⟩
  · intro i hi q risk w hw
    apply cover.centered hi (track i hi ⟨w, hw⟩) (localCap i hi) pos slack _ q risk w hw
    have lim := (le_div_iff₀ (by positivity : 0 < D*(D+δ))).mp
      (show η ≤ (δ/2)/(D*(D+δ)) from min_le_right ..)
    have le : η*(1/2 : R)^(i+1) ≤ η := mul_le_of_le_one_right he.le
      (pow_le_one₀ (by norm_num) (by norm_num))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le pos.le)
      (by positivity : 0 ≤ D+δ)).trans (by linarith)
  · intro n hn live H unit
    exact (complete.variation he.le track n hn live H unit).trans
      (by linarith [show η ≤ τ/2 from min_le_left ..])

/-- The same test controls cumulative wealth, with arbitrarily small slack
and no additional waiting. There is no restriction on the trading horizon. -/
theorem Realizable.wealth [Archimedean R] (test : Realizable W eval m D)
    (one : 1 ≤ D) (localCap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (slack : 0 < δ) : ∃ P : Market Φ R, WealthAt W eval P m (D-1+δ) := by
  let K := D - 1 + δ/2
  have hk : 0 ≤ K := by unfold K; linarith
  let B := (δ/2)/(K+1)
  have hb : 0 < B := by unfold B; positivity
  let τ := B / ((K+1)*(1+B))
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨P, deep, var⟩ := test.approximate (zero_lt_one.trans_le one) localCap (half_pos slack) hτ
  have small : (K+1)*(1+B)*τ ≤ B :=
    (mul_div_cancel₀ _ (by positivity : (K+1)*(1+B) ≠ 0)).le
  refine ⟨P, ?_⟩
  have limit := wealth_of_variation var deep hk hb.le small
  have eq : K + (K+1)*B = D-1+δ := by
    rw [show (K+1)*B = δ/2 from mul_div_cancel₀ _ (by positivity : K+1 ≠ 0)]
    unfold K
    ring
  rwa [eq] at limit

/-- Approximate the finite-test constant to arbitrary precision from
the very date tested, with as little price variation as desired. -/
theorem Balanced.approximate [Archimedean R] [Countable Φ]
    (test : Balanced W eval m D) (pos : 0 < D)
    (localCap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (slack : 0 < δ) (budget : 0 < τ) :
    ∃ P : Market Φ R, (∀ i ≥ m, Centered (W.atDay i) eval (P i) (D-1+δ)) ∧
      VariationAt W eval P m τ :=
  (test.realizable pos).approximate pos localCap slack budget

/-- The same test controls cumulative wealth, with arbitrarily small slack
and no additional waiting. There is no restriction on the trading horizon. -/
theorem Balanced.wealth [Archimedean R] [Countable Φ] (test : Balanced W eval m D)
    (one : 1 ≤ D) (localCap : ∀ i ≥ m, FiniteUpside (W.atDay i) eval Set.univ)
    (slack : 0 < δ) : ∃ P : Market Φ R, WealthAt W eval P m (D-1+δ) :=
  (test.realizable (zero_lt_one.trans_le one)).wealth one localCap slack

/-- The achievable cumulative wealth constants and the finite test
constants (minus one) have exactly the same strict upper thresholds.
Using strict thresholds avoids any appeal to a real-valued infimum. -/
theorem wealth_threshold_iff [Archimedean R] [Countable Φ]
    (localCap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ) (A : R) :
    (∃ P m K, 0 ≤ K ∧ K < A ∧ WealthAt W eval P m K) ↔
      ∃ m D, 1 ≤ D ∧ D-1 < A ∧ Balanced W eval m D := by
  constructor
  · rintro ⟨P, m, K, nn, lt, bound⟩
    obtain ⟨s, _, test⟩ := packing_of_depth (variation_of_li (bound.protects localCap))
      (m := m) (fun _ hi => one_day_of_wealth bound hi) nn (half_pos (sub_pos.mpr lt))
    exact ⟨s, _, by linarith, by linarith, test⟩
  · rintro ⟨m, D, one, lt, test⟩
    obtain ⟨P, cap⟩ := test.wealth one (fun n _ => localCap n)
      (half_pos (sub_pos.mpr lt))
    exact ⟨P, m, _, by linarith, by linarith, cap⟩

/-- **Existence criterion with no prices and no traders in the test.**
The only single-date obstruction is a portfolio that pays arbitrarily
much with finite downside. The remaining condition tests cancellation of
finite lists of bets across dates, uniformly on some tail. -/
theorem exists_unrestricted_iff [Archimedean R] [Countable Φ] :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
        ∃ m : ℕ, ∃ D : R, 1 ≤ D ∧ Balanced W eval m D := by
  refine ⟨fun ⟨_, safe⟩ => ⟨(unrestricted_iff.mp safe).1, packing_of_li safe⟩, ?_⟩
  rintro ⟨localCap, m, D, one, test⟩
  obtain ⟨P, _, _, _, _, cap⟩ := (wealth_threshold_iff localCap D).mpr
    ⟨m, D, one, by linarith, test⟩
  exact ⟨P, cap.protects localCap⟩

/-- A countable, individually bounded claim language admits a market protected
against all schedules precisely when the finite cross-date tests have a
uniform constant on a tail. This includes rational prices and payoffs. -/
theorem exists_iff_balanced [Archimedean R] [Countable Φ]
    (bounded : ∀ x, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w x| ≤ b) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      ∃ m : ℕ, ∃ D : R, 1 ≤ D ∧ Balanced W eval m D := by
  rw [exists_unrestricted_iff, and_iff_right (fun n => finiteUpside_of_initial bounded n)]

end Rati.LogicalInduction.Universal
