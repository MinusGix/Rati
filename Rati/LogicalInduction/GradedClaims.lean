/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Complete

/-!
# Rational logical induction for arbitrarily many truth degrees

The original claims can have infinite image on a single day. Use a new finite-valued
copy on each trading day, and translate *all* price lookups through the same diagonal.
This preserves the exact order sizes even for stateful traders. A precision schedule
based on the enumeration makes the total error in each shifted trader's wealth < 1.

The existence proof uses a classical model enumerator. `GradedProposer` uses the same
transfer theorem with a supplied projection algorithm.
-/

namespace Rati.LogicalInduction.GradedClaims

open Existence Complete Rati.Math

variable {Φ World : Type*}

/-- Each claim has its own finite code type. Codes need not agree across claims.
Only joint code tuples realized by a plausible world are retained. -/
noncomputable def codedProjection (W : WorldStream World)
    (C : Φ → Type) [∀ φ, Fintype (C φ)]
    (code : (w : World) → (φ : Φ) → C φ) (value : (φ : Φ) → C φ → ℚ) :
    FiniteProjectionStream W (fun w φ => value φ (code w φ)) := by
  classical
  let extend (S : Finset Φ) (b : (φ : S) → C φ.val) (φ : Φ) : ℚ :=
    if h : φ ∈ S then value φ (b ⟨φ, h⟩) else 0
  refine
    { proj := fun n S =>
        (Finset.univ.filter fun b : (φ : S) → C φ.val =>
          ∃ w ∈ W.atDay n, ∀ φ ∈ S, value φ (code w φ) = extend S b φ).image (extend S)
      proj_sound := ?_
      proj_complete := ?_ }
  · intro n S v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hb).2
  · intro n S w hw
    let b : (φ : S) → C φ.val := fun φ => code w φ.val
    have he : ∀ φ ∈ S, value φ (code w φ) = extend S b φ := by
      intro φ hφ
      simp [extend, hφ, b]
    exact ⟨extend S b, Finset.mem_image.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, w, hw, he⟩, rfl⟩, he⟩

/-- An auxiliary claim is tagged with the date it will trade. -/
def diagonal (Q : Market (ℕ × Φ) ℚ) : Market Φ ℚ := fun n φ => Q n (n, φ)

/-- Route old price reads to the copy used at the time. The same copy
may be used on several dates, each with its own quote. -/
def tagAt (copy : ℕ → ℕ) : ExpressibleFeature Φ ℚ → ExpressibleFeature (ℕ × Φ) ℚ
  | .const c => .const c
  | .price d φ => .price d (copy d, φ)
  | .add f g => .add (tagAt copy f) (tagAt copy g)
  | .mul f g => .mul (tagAt copy f) (tagAt copy g)
  | .max f g => .max (tagAt copy f) (tagAt copy g)
  | .safeInv f => .safeInv (tagAt copy f)

theorem tagAt_eval (copy : ℕ → ℕ) (Q : Market (ℕ × Φ) ℚ) (f : ExpressibleFeature Φ ℚ) :
    (tagAt copy f).eval Q = f.eval (fun d φ => Q d (copy d, φ)) := by
  induction f <;> simp_all [tagAt, ExpressibleFeature.eval]

theorem tagAt_rank (copy : ℕ → ℕ) (f : ExpressibleFeature Φ ℚ) : (tagAt copy f).rank = f.rank := by
  induction f <;> simp_all [tagAt, ExpressibleFeature.rank]

def ordersAt (copy : ℕ → ℕ) (n : ℕ) (s : DayStrategy Φ ℚ) : DayStrategy (ℕ × Φ) ℚ :=
  ⟨s.orders.map fun p => ((copy n, p.1), tagAt copy p.2)⟩

theorem ordersAt_rank (copy : ℕ → ℕ) (n : ℕ) (s : DayStrategy Φ ℚ) :
    (ordersAt copy n s).rank = s.rank := by
  rcases s with ⟨l⟩
  induction l <;> simp_all [ordersAt, DayStrategy.rank, tagAt_rank]

abbrev tag := @tagAt Φ id

theorem tag_eval (Q : Market (ℕ × Φ) ℚ) (f : ExpressibleFeature Φ ℚ) :
    (tagAt id f).eval Q = f.eval (diagonal Q) := tagAt_eval id Q f

theorem tag_rank (f : ExpressibleFeature Φ ℚ) : (tag f).rank = f.rank := tagAt_rank id f

abbrev tagOrders := @ordersAt Φ id

theorem tagOrders_rank (n : ℕ) (s : DayStrategy Φ ℚ) :
    (tagOrders n s).rank = s.rank := ordersAt_rank id n s

def translate (s : ExprStrategy Φ ℚ) : ExprStrategy (ℕ × Φ) ℚ where
  day n := tagOrders n (s.day n)
  causal n := by rw [tagOrders_rank]; exact s.causal n

/-- Only the payoff approximation matters. Price observations incur no error. -/
theorem profit_error (Q : Market (ℕ × Φ) ℚ) (eval : World → Φ → ℚ)
    (approx : World → ℕ × Φ → ℚ) (w : World) (n : ℕ)
    (hQ : ∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1)
    {δ : ℚ} (herr : ∀ φ, |eval w φ - approx w (n, φ)| ≤ δ)
    (s : DayStrategy Φ ℚ) :
    |portfolioProfit (diagonal Q) eval (s.toPortfolio (diagonal Q)) w n -
      portfolioProfit Q approx ((tagOrders n s).toPortfolio Q) w n| ≤ s.l1Bound * δ := by
  rcases s with ⟨l⟩
  induction l with
  | nil => simp [DayStrategy.toPortfolio, DayStrategy.l1Bound, tagOrders, ordersAt]
  | cons a l ih =>
    simp only [tagOrders, ordersAt, DayStrategy.toPortfolio, DayStrategy.l1Bound, List.map_cons,
      List.foldr_cons, portfolioProfit_add, portfolioProfit_single, tag_eval, id_eq] at ih ⊢
    rw [add_sub_add_comm, ← mul_sub, add_mul]
    apply (abs_add_le ..).trans
    refine add_le_add ?_ ih
    change |a.2.eval (diagonal Q) * (eval w a.1 - Q n (n, a.1) -
      (approx w (n, a.1) - Q n (n, a.1)))| ≤ _
    rw [sub_sub_sub_cancel_right, abs_mul]
    exact mul_le_mul (a.2.abs_eval_le_bound (fun d φ => hQ d (d, φ))) (herr a.1)
      (abs_nonneg _) a.2.bound_nonneg

/-- Per day we need enough precision for the first n + 1 traders. -/
def ticks (enum : ℕ → ExprStrategy Φ ℚ) (n : ℕ) : ℕ :=
  ⌈(∑ k ∈ Finset.range (n + 1), ((enum k).day n).l1Bound) / (1 / 2 : ℚ) ^ (n + 1)⌉₊ + 1

theorem ticks_pos (enum : ℕ → ExprStrategy Φ ℚ) (n : ℕ) : 0 < (ticks enum n : ℚ) := by
  unfold ticks
  positivity

theorem resolution (enum : ℕ → ExprStrategy Φ ℚ) {k n : ℕ} (hk : k ≤ n) :
    ((enum k).day n).l1Bound * (1 / (ticks enum n : ℚ)) ≤ (1 / 2 : ℚ) ^ (n + 1) := by
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (ticks_pos enum n), mul_comm]
  apply (div_le_iff₀ (by positivity : 0 < (1 / 2 : ℚ) ^ (n + 1))).mp
  have h : ((enum k).day n).l1Bound ≤ ∑ j ∈ Finset.range (n + 1), ((enum j).day n).l1Bound :=
    Finset.single_le_sum (fun j _ => ((enum j).day n).l1Bound_nonneg)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  unfold ticks
  rw [Nat.cast_add, Nat.cast_one]
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

/-- Bound the code even outside the initial plausible set. -/
def bin (m : ℕ) (x : ℚ) : Fin (m + 1) :=
  ⟨min m ⌊m * x⌋₊, Nat.lt_succ_of_le (min_le_left ..)⟩

def rounded (m : ℕ) (x : ℚ) : ℚ := ((bin m x).val : ℚ) / m

theorem rounded_unit {m : ℕ} (hm : 0 < (m : ℚ)) (x : ℚ) :
    0 ≤ rounded m x ∧ rounded m x ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) hm.le, (div_le_one hm).mpr ?_⟩
  exact_mod_cast Nat.le_of_lt_succ (bin m x).isLt

theorem rounded_error {m : ℕ} (hm : 0 < (m : ℚ)) {x : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) :
    |x - rounded m x| ≤ 1 / (m : ℚ) := by
  have h : (m : ℚ) * x ≤ m := mul_le_of_le_one_right hm.le hx.2
  have hbin : (bin m x).val = ⌊m * x⌋₊ := min_eq_right (Nat.floor_le_of_le h)
  unfold rounded
  rw [hbin, sub_div' hm.ne', abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le (mul_nonneg hm.le hx.1), Nat.lt_floor_add_one (m * x)]

/-- One-sided comparison suffices for both downside safety and unbounded upside.
The two markets can have different claim languages. -/
theorem transfer {Ψ : Type*} {W : WorldStream World}
    {eval : World → Φ → ℚ} {other : World → Ψ → ℚ}
    {P : Market Φ ℚ} {Q : Market Ψ ℚ} {T : Trader Φ ℚ} {U : Trader Ψ ℚ}
    (day : ∀ n w, w ∈ W.atDay n →
      dayProfit P eval T w n - dayProfit Q other U w n ≤ (1 / 2 : ℚ) ^ (n + 1))
    (exploit : ExploitsStream W eval P T) : ExploitsStream W other Q U := by
  have gap (N : ℕ) (w : World) (hw : w ∈ W.atDay N) :
      worldProfit P eval T w N - worldProfit Q other U w N ≤ 1 := by
    unfold worldProfit
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum (fun n hn => day n w
      (W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hw))).trans ?_
    rw [sum_half_pow_succ]
    exact sub_le_self _ (by positivity)
  rcases exploit with ⟨⟨B, hb⟩, hu⟩
  constructor
  · refine ⟨B + 1, fun N w hw => ?_⟩
    linarith [gap N w hw, hb N w hw]
  · intro M
    obtain ⟨N, w, hw, hp⟩ := hu (M + 1)
    exact ⟨N, w, hw, by linarith [gap N w hw]⟩

/-- Give each dated claim the precision required for the traders active on that date. -/
def quantized (eval : World → Φ → ℚ) (enum : ℕ → ExprStrategy Φ ℚ)
    (w : World) (x : ℕ × Φ) : ℚ :=
  rounded (ticks enum x.1) (eval w x.2)

theorem quantized_unit (eval : World → Φ → ℚ) (enum : ℕ → ExprStrategy Φ ℚ)
    (w : World) (x : ℕ × Φ) :
    0 ≤ quantized eval enum w x ∧ quantized eval enum w x ≤ 1 :=
  rounded_unit (ticks_pos enum x.1) _

/-- Translate the kth strategy and delay its first trade until day k. -/
def lifted (enum : ℕ → ExprStrategy Φ ℚ) (k : ℕ) : ExprStrategy (ℕ × Φ) ℚ :=
  ExprStrategy.shift k (translate (enum k))

def liftedClass (enum : ℕ → ExprStrategy Φ ℚ) : EfficiencyClass (ℕ × Φ) ℚ :=
  ⟨Set.range (lifted enum), lifted enum, fun _ h => h⟩

/-- Any bounded auxiliary market protected against the shifted translations
induces a logical inductor for the original, unrounded payoffs. -/
theorem diagonal_li {W : WorldStream World} {eval : World → Φ → ℚ}
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (E : EfficiencyClass Φ ℚ) (enum : ℕ → ExprStrategy Φ ℚ)
    (hcover : ∀ S ∈ E.strategies, ∃ k, enum k = S)
    (Q : Market (ℕ × Φ) ℚ) (hQ : ∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1)
    (hli : IsLogicalInductorStream W (quantized eval enum) ((liftedClass enum).toTraderClass Q) Q) :
    IsLogicalInductorStream W eval (E.toTraderClass (diagonal Q)) (diagonal Q) := by
  have hp : ∀ d φ, 0 ≤ diagonal Q d φ ∧ diagonal Q d φ ≤ 1 := fun d φ => hQ d (d, φ)
  rintro T ⟨S, hS, rfl⟩ hex
  obtain ⟨k, rfl⟩ := hcover S hS
  -- A finite delay cannot save an exploitable market.
  have hshift : ExploitsStream W eval (diagonal Q)
      (shiftTrader k ((enum k).toTrader (diagonal Q))) := by
    apply Construction.shiftTrader_exploits k
      (C := ∑ i ∈ Finset.range k, ((enum k).day i).l1Bound) _ _ hex
    · exact Finset.sum_nonneg fun i _ => ((enum k).day i).l1Bound_nonneg
    · intro i hi w hw
      exact ((enum k).dayProfit_le_l1Bound _ _ _ _ hp (h01 w hw)).trans
        (Finset.single_le_sum (fun j _ => ((enum k).day j).l1Bound_nonneg)
          (Finset.mem_range.mpr hi))
  apply hli _ ⟨lifted enum k, ⟨k, rfl⟩, rfl⟩
  refine transfer ?_ hshift
  intro n w hw
  unfold dayProfit lifted
  rw [ExprStrategy.toTrader_shift]
  by_cases hk : k ≤ n
  · rw [shiftTrader, shiftTrader, ite_eq_left hk, ite_eq_left hk]
    have herr (φ : Φ) : |eval w φ - quantized eval enum w (n, φ)| ≤
        1 / (ticks enum n : ℚ) :=
      rounded_error (ticks_pos enum n) (h01 w (W.anti (Nat.zero_le n) hw) φ)
    exact (le_abs_self _).trans ((profit_error Q eval (quantized eval enum) w n hQ herr
      ((enum k).day n)).trans (resolution enum hk))
  · simp only [shiftTrader, ite_eq_right hk, portfolioProfit_zero, sub_zero]
    positivity

/-- Rational LI for arbitrary unit-interval payoffs. The enumeration covers the
original class. Neither the claims nor the worlds have to be countable. -/
theorem lia_exists_bounded {W : WorldStream World} {eval : World → Φ → ℚ}
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (E : EfficiencyClass Φ ℚ) :
    ∃ P : Market Φ ℚ, (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) ∧
      IsLogicalInductorStream W eval (E.toTraderClass P) P := by
  obtain ⟨enum, hcover⟩ := E.countable_cover
  let m := ticks enum
  let fp : FiniteProjectionStream W (quantized eval enum) := codedProjection W
    (fun x : ℕ × Φ => Fin (m x.1 + 1))
    (fun w x => bin (m x.1) (eval w x.2)) (fun x i => (i.val : ℚ) / m x.1)
  obtain ⟨Q, hQ, hli⟩ := lia_exists_over_rat fp
    (fun w _ => quantized_unit eval enum w) (liftedClass enum)
  exact ⟨diagonal Q, fun d φ => hQ d (d, φ), diagonal_li h01 E enum hcover Q hQ hli⟩

/-- The ten core conclusions now apply to arbitrary bounded rational payoffs. -/
theorem core_lia_exists_bounded [Countable Φ] {W : WorldStream World}
    (hW : W.limit.Nonempty) {eval : World → Φ → ℚ}
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    ∃ P : Market Φ ℚ,
      IsLogicalInductorStream W eval ((completeEfficiencyClass (Φ := Φ)).toTraderClass P) P ∧
      SatisfiesCompleteLIA W eval P := by
  obtain ⟨P, hp, hli⟩ := lia_exists_bounded h01 (completeEfficiencyClass (Φ := Φ))
  exact ⟨P, hli, satisfiesCompleteLIA_of_isLI hW h01 hp hli⟩

end Rati.LogicalInduction.GradedClaims
