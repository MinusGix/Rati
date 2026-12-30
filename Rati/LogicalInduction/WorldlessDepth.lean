/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessSafety

/-!
# A direct safety criterion for fixed prices

One-day depth has a meaning without worlds. A trade known to lose at most
one must be known to gain at most K. If no common K works on a tail, trade
once at each of a sequence of bad dates. Shrink the daily risks to fit a
geometric budget. A bound on cumulative upside would cap every one of
these trades, contradicting its selection.

This gives a uniform depth bound directly from world-free safety. For
constant prices the converse follows from accumulated holdings, even on
systems of cuts with no exact scalar representation.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A one-day cap on profit at unit risk. -/
def Center (C : QuoteCone Φ R) (p : Φ → R) (K : R) : Prop :=
  ∀ q, (q, -1 + value p q) ∈ C → (-q, -(K + value p q)) ∈ C

/-- A common cap from some date onward. -/
def Deep (A : ℕ → QuoteCone Φ R) (P : Market Φ R) : Prop :=
  ∃ m : ℕ, ∃ K : R, 1 ≤ K ∧ ∀ n ≥ m, Center (A n) (P n) K

variable {C : QuoteCone Φ R} {p : Φ → R} {q : Portfolio Φ R} {K δ : R}
  {A : ℕ → QuoteCone Φ R} {P : Market Φ R} {T : Trader Φ R}

theorem center_iff {s : Set World} {eval : World → Φ → R} :
    Center (bounds s eval) p K ↔ Centered s eval p K := by
  simp only [Center, mem_bounds, value_neg, neg_le_neg_iff, Centered, profit_value,
    sub_le_iff_le_add, le_sub_iff_add_le]

theorem Center.cap (h : Center C p K) (ok : Coherent C) (pos : 0 < δ)
    (risk : (q, -δ + value p q) ∈ C) :
    (-q, -(δ*K + value p q)) ∈ C := by
  have norm : (δ⁻¹ • q, -1 + value p (δ⁻¹ • q)) ∈ C := by
    have mem := ok.scale risk δ⁻¹ (inv_nonneg.mpr pos.le)
    rwa [value_smul, ← inv_mul_cancel₀ pos.ne', ← mul_neg, ← mul_add]
  have upper := ok.scale (h _ norm) δ pos.le
  rwa [smul_neg, smul_inv_smul₀ pos.ne', mul_neg, mul_add, value_smul,
    mul_inv_cancel_left₀ pos.ne'] at upper

private theorem failed (ok : Coherent C) (pos : 0 < δ) (failure : ¬ Center C p (K/δ)) :
    ∃ q, (q, -δ + value p q) ∈ C ∧ (-q, -(K + value p q)) ∉ C := by
  unfold Center at failure
  push Not at failure
  obtain ⟨r, low, miss⟩ := failure
  refine ⟨δ • r, ?_, fun hi => ?_⟩
  · simpa only [mul_add, mul_neg, mul_one, value_smul] using ok.scale low δ pos.le
  apply miss
  have cap := ok.scale hi δ⁻¹ (inv_nonneg.mpr pos.le)
  rwa [smul_neg, inv_smul_smul₀ pos.ne', mul_neg, mul_add, value_smul,
    inv_mul_cancel_left₀ pos.ne', ← div_eq_inv_mul] at cap

section Placement

open Classical in
private noncomputable def place {V : Type*} [Zero V] (d : ℕ → ℕ) (g : ℕ → V)
    (n : ℕ) : V := if n ∈ Set.range d then g (Function.invFun d n) else 0

private theorem hit {V : Type*} [Zero V] {d : ℕ → ℕ} (inc : StrictMono d) (g : ℕ → V) (i : ℕ) :
    place d g (d i) = g i := by
  rw [place, ite_eq_left (Set.mem_range_self _), Function.leftInverse_invFun inc.injective]

private def weight (i : ℕ) := (1/2 : R)^(i+1)

private theorem budget {d : ℕ → ℕ} (inc : StrictMono d) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), place d (weight (R := R)) j ≤ 1 := by
  classical
  let f := place d (weight (R := R))
  let s := Finset.range (n+1)
  have sub : s.filter (· ∈ Set.range d) ⊆ s.image d := by
    intro j hj
    obtain ⟨hj, i, rfl⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
      (lt_of_le_of_lt (inc.id_le i) (Finset.mem_range.mp hj)), rfl⟩
  calc
    _ = ∑ j ∈ s.filter (· ∈ Set.range d), f j := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro j hj out
      exact ite_eq_right (fun h => out (Finset.mem_filter.mpr ⟨hj, h⟩))
    _ ≤ ∑ j ∈ s.image d, f j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg sub fun j hj _ => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      rw [show f (d i) = weight i from hit inc _ i, weight]
      positivity
    _ = ∑ i ∈ s, (1/2 : R)^(i+1) := by
      rw [Finset.sum_image inc.injective.injOn]
      exact Finset.sum_congr rfl fun i _ => hit inc _ i
    _ ≤ 1 := by
      rw [show s = Finset.range (n+1) from rfl, Rati.Math.sum_half_pow_succ]
      exact sub_le_self _ (by positivity)

end Placement

omit [IsStrictOrderedRing R] in
private theorem day_cap (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (risk : ∀ i, Lower A P T i (-1)) {n : ℕ} (pos : 0 < n) (cap : Upper A P T n K) :
    (-T n, -(K+1 + value (P n) (T n))) ∈ A n := by
  cases n with
  | zero => omega
  | succ n =>
    have pay := (ok (n+1)).add cap (mono (Nat.le_succ n) (risk n))
    have eq : -holdings T (n+1) + holdings T n = -T (n+1) := by
      rw [holdings, Finset.sum_range_succ _ (n+1), neg_add, add_right_comm,
        holdings, neg_add_cancel, zero_add]
    have cash : -(K + outlay P T (n+1)) + (-1 + outlay P T n) =
        -(K+1 + value (P (n+1)) (T (n+1))) := by
      rw [outlay, Finset.sum_range_succ _ (n+1), outlay]
      ring
    rwa [eq, cash] at pay


/-- The direct one-day necessity theorem. Neither existence of scalar
profiles nor local boundedness nor closure is assumed. -/
theorem depth_of_safe [Archimedean R] (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (safe : Safe A P Set.univ) : Deep A P := by
  classical
  by_contra failure
  unfold Deep at failure
  push Not at failure
  have bad (i s : ℕ) : ∃ n ≥ s, ∃ q,
      (q, -weight i + value (P n) q) ∈ A n ∧
        (-q, -((i : R)+1 + value (P n) q)) ∉ A n := by
    have pos : 0 < weight (R := R) i := by unfold weight; positivity
    have lim : (1 : R) ≤ (i + 1 : R) / weight i := by
      rw [le_div_iff₀ pos, one_mul]
      exact (pow_le_one₀ (by positivity) (by norm_num)).trans (by simp)
    obtain ⟨n, hn, fail⟩ := failure s _ lim
    exact ⟨n, hn, failed (ok n) pos fail⟩
  choose date hdate using bad
  let d : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (date 0 1) (fun i n => date (i+1) (n+1))
  have inc : StrictMono d :=
    strictMono_nat_of_lt_succ fun i => (hdate (i+1) (d i + 1)).1
  have bets (i) : 0 < d i ∧ ∃ q, (q, -weight i + value (P (d i)) q) ∈ A (d i) ∧
      (-q, -((i : R)+1 + value (P (d i)) q)) ∉ A (d i) := by
    cases i with
    | zero => exact hdate 0 1
    | succ i => exact ⟨Nat.zero_lt_of_lt (inc (Nat.lt_succ_self i)), (hdate _ _).2⟩
  choose q lo hi using fun i => (bets i).2
  let T := place d q
  let g := place d (weight (R := R))
  have daily (n : ℕ) : (T n, -g n + value (P n) (T n)) ∈ A n := by
    rcases Classical.em (n ∈ Set.range d) with seen | seen
    · obtain ⟨i, rfl⟩ := seen
      unfold T g
      rw [hit inc, hit inc]
      exact lo i
    simp [T, g, place, seen, (ok n).cash]
  have risk (n) : Lower A P T n (-1) := by
    have cap := cumulative mono ok daily n
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at cap
    exact (ok n).weaken cap (add_le_add (neg_le_neg (budget inc n)) le_rfl)
  refine safe T (Set.mem_univ _) ⟨⟨1, risk⟩, fun M => ?_⟩
  obtain ⟨i, large⟩ := exists_nat_gt M
  refine ⟨d i, fun cap => ?_⟩
  have gain := day_cap mono ok risk (bets i).1 cap
  unfold T at gain
  rw [hit inc] at gain
  exact hi i ((ok _).weaken gain (by linarith))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem same_cost (p : Φ → R) (T : Trader Φ R) (n : ℕ) :
    outlay (fun _ => p) T n = value p (holdings T n) :=
  (value_finset_sum _ _ _).symm

private theorem bounded (n : ℕ) (hn : Coherent (A n))
    (deep : Center (A n) p K) {B : R} (risk : Lower A (fun _ => p) T n (-B)) :
    Upper A (fun _ => p) T n ((|B|+1)*K) := by
  rw [Lower, same_cost] at risk
  rw [Upper, same_cost]
  exact deep.cap hn (by positivity) (hn.weaken risk (add_le_add
    (neg_le_neg ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) le_rfl))

/-- For constant prices the tail criterion is sufficient when earlier
positions have finite upside. An initial order unit gives this bound. -/
theorem fixed_iff_deep [Archimedean R] (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (unit : OrderUnit (A 0)) :
    Safe A (fun _ => p) Set.univ ↔ Deep A (fun _ => p) := by
  refine ⟨depth_of_safe mono ok, ?_⟩
  rintro ⟨m, K, _, h⟩ T _ ⟨⟨B, risk⟩, big⟩
  have early (i : Fin m) : ∃ b, Upper A (fun _ => p) T i b := by
    obtain ⟨a, ha⟩ := unit (-holdings T i)
    exact ⟨-a - outlay (fun _ => p) T i, by
      rw [Upper, sub_add_cancel, neg_neg]
      exact mono (Nat.zero_le _) ha⟩
  choose cap hc using early
  obtain ⟨b, hb⟩ := Finite.bddAbove_range cap
  obtain ⟨n, miss⟩ := big (max b ((|B|+1)*K))
  apply miss
  rcases lt_or_ge n m with before | after
  · have le := (hb (Set.mem_range_self (⟨n, before⟩ : Fin m))).trans
      (le_max_left b ((|B|+1)*K))
    exact (ok n).weaken (hc ⟨n, before⟩) (neg_le_neg (add_le_add le le_rfl))
  exact (ok n).weaken (bounded n (ok n) (h n after) (risk n))
    (neg_le_neg (add_le_add (le_max_right _ _) le_rfl))

/-- Static existence over arbitrary Archimedean price fields. Uniform
depth at a single scalar profile suffices. This applies to nonrepresentable
evidence too, with no order-unit assumption. -/
theorem static_iff [Archimedean R] (ok : Coherent C) :
    (∃ P, Safe (fun _ => C) P Set.univ) ↔
      ∃ p K, 1 ≤ K ∧ Center C p K := by
  constructor
  · rintro ⟨P, safe⟩
    obtain ⟨m, k, h, depth⟩ := depth_of_safe monotone_const (fun _ => ok) safe
    exact ⟨P m, k, h, depth m le_rfl⟩
  rintro ⟨p, k, _, depth⟩
  refine ⟨fun _ => p, ?_⟩
  rintro T _ ⟨⟨B, risk⟩, upper⟩
  obtain ⟨n, bad⟩ := upper ((|B|+1)*k)
  exact bad (bounded n ok depth (risk n))

end Rati.LogicalInduction.Worldless
