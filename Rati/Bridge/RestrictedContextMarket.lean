/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.FinitePosterior
import Rati.Math.RationalStiemke

/-!
# Linear price requirements under restricted evidence

Prices must obey a fixed family of affine equalities each day. With finitely many
possible worlds, a safe market exists precisely when the equations are consistent
and can be balanced by strictly positive weights on the worlds that survive.
Necessity uses one constant portfolio. Sufficiency protects against all schedules.
There is also a common rule that observes only today's set of plausible worlds.

The comparison here concerns the existence of a market satisfying given equations.
It does not claim that every safe process conditions a prior.
-/

namespace Rati.Bridge.RestrictedContext

open Finset Rati.LogicalInduction Rati.LogicalInduction.FinitePosterior Rati.Math.Stiemke

variable {H Φ I : Type}

/-- A shrinking stream on finitely many worlds stabilizes after some finite time.
There is no deadline common to all such streams. -/
theorem settles [Finite H] (W : WorldStream H) :
    ∃ t, ∀ n ≥ t, W.atDay n = W.limit := by
  have times (w : H) : ∃ k, w ∈ W.atDay k → w ∈ W.limit := by
    by_contra! no
    exact (no 0).2 (Set.mem_iInter.mpr fun n => (no n).1)
  choose time ht using times
  obtain ⟨t,upper⟩ := Finite.bddAbove_range time
  refine ⟨t,fun n hn => Set.Subset.antisymm ?_ (W.limit_subset n)⟩
  exact fun w hw => ht w (W.anti (le_trans (upper (Set.mem_range_self w)) hn) hw)

section Tail

variable [Finite H] {W U : WorldStream H} {v : H → Φ → ℚ} {P Q : Market Φ ℚ}

/-- When two streams and quote processes agree eventually, any *fixed* trading
schedule exploits one if it exploits the other. This does not change the
schedule in response to a changed price history. -/
theorem transfer {T : Trader Φ ℚ} {t : ℕ}
    (tail : ∀ n ≥ t, W.atDay n = U.atDay n ∧ P n = Q n)
    (bad : ExploitsStream W v P T) : ExploitsStream U v Q T := by
  have bounds (p : Market Φ ℚ) :
      ∃ B : ℚ, 0 ≤ B ∧ ∀ w, ∀ n ≤ t, |worldProfit p v T w n| ≤ B := by
    obtain ⟨b, hb⟩ := Finite.bddAbove_range (fun x : H × Fin (t + 1) =>
      |worldProfit p v T x.1 x.2|)
    exact ⟨|b|,abs_nonneg _,fun w n hn =>
      le_trans (hb ⟨(w,⟨n,Nat.lt_succ_of_le hn⟩),rfl⟩) (le_abs_self _)⟩
  obtain ⟨A, a, small⟩ := bounds P
  obtain ⟨B, b, small'⟩ := bounds Q
  have gap (w : H) (n : ℕ) (hn : t ≤ n) :
      worldProfit P v T w n - worldProfit Q v T w n ≤ A + B := by
    induction hn with
    | refl => linarith [(abs_le.mp (small w t le_rfl)).2, (abs_le.mp (small' w t le_rfl)).1]
    | @step n hn ih =>
      rw [worldProfit_succ, worldProfit_succ]
      have day : dayProfit P v T w (n+1) = dayProfit Q v T w (n+1) := by
        simp only [dayProfit, portfolioProfit_eq_sub, (tail (n+1) (Nat.le.step hn)).2]
      linarith
  obtain ⟨⟨D,risk⟩,big⟩ := bad
  refine ⟨⟨|D|+A+B, fun n w hw => ?_⟩, fun M => ?_⟩
  · rcases le_total n t with hn | hn
    · linarith [abs_nonneg D, (abs_le.mp (small' w n hn)).1]
    · rw [← (tail n hn).1] at hw
      linarith [gap w n hn, risk n w hw, le_abs_self D]
  obtain ⟨n,w,hw,gain⟩ := big (|M|+A+B)
  rcases le_total n t with hn | hn
  · linarith [abs_nonneg M, (abs_le.mp (small w n hn)).2]
  rw [(tail n hn).1] at hw
  exact ⟨n,w,hw,by linarith [gap w n hn, le_abs_self M]⟩

/-- A finite population of worlds makes transients irrelevant to the criterion
for each fixed schedule, including when there is no surviving world. -/
theorem exploits_iff_limit (W : WorldStream H) (v : H → Φ → ℚ) (P : Market Φ ℚ)
    (T : Trader Φ ℚ) :
    ExploitsStream W v P T ↔ ExploitsStream (.const W.limit) v P T := by
  obtain ⟨t,h⟩ := settles W
  exact ⟨transfer (t := t) fun n hn => ⟨h n hn,rfl⟩,
    transfer (t := t) fun n hn => ⟨(h n hn).symm,rfl⟩⟩

end Tail

/-- A quote vector acts linearly on portfolios. -/
def value (p : Φ → ℚ) (b : Portfolio Φ ℚ) : ℚ := b.sum fun φ q => q * p φ

/-- The market must assign price `target` to the basket `asset`. -/
structure Equation (Φ : Type) where
  asset : Portfolio Φ ℚ
  target : ℚ

variable (v : H → Φ → ℚ) (law : I → Equation Φ)

/-- Signed discrepancy of hypothesis `w` with the required price. -/
def gap (i : I) (w : H) : ℚ := value (v w) (law i).asset - (law i).target

def Fits (p : Φ → ℚ) : Prop := ∀ i, value p (law i).asset = (law i).target

/-- The constraints apply even on transient dates. -/
def Admits (W : WorldStream H) (traders : Set (Trader Φ ℚ)) : Prop :=
  ∃ P, IsLogicalInductorStream W v traders P ∧ ∀ n, Fits law (P n)

/-- Which worlds can be used when balancing a particular set of equations? -/
noncomputable def points [Finite H] (S : Set H) : Finset H := (Set.toFinite S).toFinset

@[simp] theorem mem_points [Finite H] {w : H} {S : Set H} :
    w ∈ points S ↔ w ∈ S := Set.Finite.mem_toFinset _

/-- Shorting is allowed. Each equation contributes one signed position. -/
noncomputable def combine (s : Finset I) (c : I → ℚ) : Portfolio Φ ℚ := ∑ i ∈ s, c i • (law i).asset

theorem profit {P : Market Φ ℚ} (s : Finset I) (c : I → ℚ) (n : ℕ) (w : H)
    (fit : ∀ i ∈ s, value (P n) (law i).asset = (law i).target) :
    portfolioProfit P v (combine law s c) w n = ∑ i ∈ s, c i * gap v law i w := by
  classical
  unfold combine
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj, portfolioProfit_add, portfolioProfit_smul, sum_insert hj,
      ih (fun i hi => fit i (mem_insert_of_mem hi))]
    rw [portfolioProfit_eq_sub]
    change _ * (value (v w) (law j).asset - value (P n) (law j).asset) + _ = _
    rw [fit j (mem_insert_self j s)]
    rfl

variable [Finite H]

/-- An obstruction exploits *every* process respecting even just its listed
equations. The portfolio never reads a quote and need not wait for evidence. -/
theorem repeated {W : WorldStream H} {s : Finset I} {c : I → ℚ}
    (bad : Obstruction (points W.limit) (gap v law) s c)
    {P : Market Φ ℚ} (fit : ∀ n, ∀ i ∈ s, value (P n) (law i).asset = (law i).target) :
    ExploitsStream W v P (fun _ => combine law s c) := by
  obtain ⟨w,hw,pos⟩ := bad.2
  apply (exploits_iff_limit _ _ _ _).mpr
  have liveW : w ∈ (WorldStream.const W.limit).limit := by simpa using hw
  exact exploitsStream_of_nonneg_and_inf_gain liveW pos
    (fun n u hu => (profit v law s c n u (fit n)).trans_ge (bad.1 u (mem_points.mpr hu)))
    (fun n => ⟨n,le_rfl,(profit v law s c n w (fit n)).ge⟩)

/-- Failure of positive balancing is witnessed by one time-independent
portfolio using at most one equation per surviving world in total. -/
theorem small_witness (W : WorldStream H)
    (no : ¬ ∃ μ, Balances (points W.limit) (gap v law) μ) :
    ∃ s : Finset I, s.card ≤ (points W.limit).card ∧ ∃ c : I → ℚ,
      ∀ P : Market Φ ℚ, (∀ n, ∀ i ∈ s, value (P n) (law i).asset = (law i).target) →
        ExploitsStream W v P (fun _ => combine law s c) := by
  obtain ⟨s,hs,c,hc⟩ := (not_exists_iff _ _).mp no
  exact ⟨s,hs,c,fun _ fit => repeated v law hc fit⟩

/-- Conditional mean for arbitrary positive weights on the specified support. -/
noncomputable def mean (S : Set H) (μ : H → ℚ) (φ : Φ) : ℚ :=
  (∑ w ∈ points S, μ w * v w φ) / ∑ w ∈ points S, μ w

theorem mass_pos {S : Set H} {μ : H → ℚ} (liveS : S.Nonempty)
    (pos : ∀ w ∈ points S, 0 < μ w) :
    0 < ∑ w ∈ points S, μ w := by
  obtain ⟨w,hw⟩ := liveS
  exact sum_pos pos ⟨w,mem_points.mpr hw⟩

theorem mean_fair {S : Set H} {μ : H → ℚ} (liveS : S.Nonempty)
    (pos : ∀ w ∈ points S, 0 < μ w) :
    Fair (.const S) v (fun _ => mean v S μ) μ := by
  intro n φ
  change ∑ w ∈ points S, μ w * (v w φ - mean v S μ φ) = 0
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, mean, mul_div_cancel₀ _
    (mass_pos liveS pos).ne', sub_self]

theorem mean_fits {S : Set H} {μ : H → ℚ} (liveS : S.Nonempty)
    (ok : Balances (points S) (gap v law) μ) :
    Fits law (mean v S μ) := by
  intro i
  have eq := zero_sum (mean_fair v liveS ok.1) (fun _ => (law i).asset) 0
  change ∑ w ∈ points S, μ w * portfolioProfit _ _ _ w 0 = 0 at eq
  simp only [portfolioProfit_eq_sub, mul_sub, sum_sub_distrib, ← sum_mul] at eq
  have h := ok.2 i
  simp only [gap, value, mul_sub, sum_sub_distrib, ← sum_mul] at h
  exact mul_left_cancel₀ (mass_pos liveS ok.1).ne'
    ((sub_eq_zero.mp eq).symm.trans (sub_eq_zero.mp h))

/-- If no world survives, arbitrary prices are safe. Feasibility of the
equations is still required on every day. -/
theorem constant (S : Set H) (feasible : ∃ p, Fits law p)
    (ok : ∃ μ, Balances (points S) (gap v law) μ) :
    ∃ p, Fits law p ∧ IsLogicalInductorStream (.const S) v Set.univ (fun _ => p) := by
  obtain ⟨μ,h⟩ := ok
  rcases S.eq_empty_or_nonempty with rfl | liveS
  · obtain ⟨p,hp⟩ := feasible
    refine ⟨p,hp,fun _ _ bad => ?_⟩
    obtain ⟨_,w,hw,_⟩ := bad.2 0
    exact hw
  exact ⟨mean v S μ, mean_fits v law liveS h,
    all_traders (mean_fair v liveS h.1) (fun _ hw => h.1 _ (mem_points.mpr hw))⟩

/-- Existence under a class including constant portfolios is equivalent
to existence under unrestricted schedules. The positive weights can
depend on the final support. -/
theorem admits_iff (W : WorldStream H) {traders : Set (Trader Φ ℚ)}
    (covers : ∀ q : Portfolio Φ ℚ, (fun _ => q) ∈ traders) :
    Admits v law W traders ↔
      (∃ p, Fits law p) ∧ ∃ μ, Balances (points W.limit) (gap v law) μ := by
  constructor
  · rintro ⟨P,safe,fit⟩
    refine ⟨⟨P 0,fit 0⟩, ?_⟩
    by_contra no
    obtain ⟨s,_,c,bad⟩ := small_witness v law W no
    exact safe _ (covers _) (bad P (fun n i _ => fit n i))
  rintro ⟨possible,balanced⟩
  obtain ⟨p,h,safe⟩ := constant v law W.limit possible balanced
  exact ⟨fun _ => p, fun T _ bad => safe T (Set.mem_univ _) ((exploits_iff_limit _ _ _ T).mp bad),
    fun _ => h⟩

/-- One rule for every allowed history observes only the *current* plausible
set. It need not infer whether further eliminations will occur.
No common prior or computability of the evidence oracle is assumed. -/
theorem simultaneous_iff (streams : Set (WorldStream H)) :
    (∃ q : Set H → Φ → ℚ, (∀ S, Fits law (q S)) ∧
      ∀ W ∈ streams, IsLogicalInductorStream W v Set.univ (fun n => q (W.atDay n))) ↔
      (∃ p, Fits law p) ∧
        ∀ W ∈ streams, ∃ μ, Balances (points W.limit) (gap v law) μ := by
  classical
  constructor
  · rintro ⟨q,fit,safe⟩
    exact ⟨⟨q ∅,fit _⟩, fun W h =>
      ((admits_iff v law W (fun _ => Set.mem_univ _)).mp
        ⟨_,safe W h,fun _ => fit _⟩).2⟩
  rintro ⟨possible,bal⟩
  have selector (S : Set H) : ∃ p, Fits law p ∧
      ((∃ μ, Balances (points S) (gap v law) μ) →
        IsLogicalInductorStream (.const S) v Set.univ (fun _ => p)) := by
    by_cases h : ∃ μ, Balances (points S) (gap v law) μ
    · obtain ⟨p,fit,safe⟩ := constant v law S possible h
      exact ⟨p,fit,fun _ => safe⟩
    obtain ⟨p,hp⟩ := possible
    exact ⟨p,hp,fun ok => (h ok).elim⟩
  choose q hq using selector
  refine ⟨q,fun S => (hq S).1,fun W h T ht bad => ?_⟩
  obtain ⟨t,htail⟩ := settles W
  exact (hq W.limit).2 (bal W h) T ht (transfer (t := t) (fun n hn =>
    ⟨htail n hn,congrArg q (htail n hn)⟩) bad)

end Rati.Bridge.RestrictedContext
