/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Market

/-!
# The local obstruction for unbounded payoffs

An allowed order whose payoff is bounded below but unbounded above
already exploits every price path. Conversely, ruling out such orders
bounds the upside over each finite prefix of every trader with bounded
downside. The claims themselves need not be bounded, even individually.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

section Linear
omit [LinearOrder R] [IsStrictOrderedRing R]

/-- Apply a vector of quotes or payoffs to a finite portfolio. -/
def value (p : Φ → R) (q : Portfolio Φ R) : R := q.sum (fun x c => c * p x)

theorem profit_value (P : Market Φ R) (eval : World → Φ → R) (q : Portfolio Φ R)
    (w : World) (n : ℕ) :
    portfolioProfit P eval q w n = value (eval w) q - value (P n) q :=
  portfolioProfit_eq_sub ..

@[simp] theorem value_zero (p : Φ → R) : value p 0 = 0 := by simp [value]

@[simp] theorem value_single (p : Φ → R) (φ : Φ) (x : R) :
    value p (Finsupp.single φ x) = x * p φ := by simp [value]

theorem value_add (p : Φ → R) (q t : Portfolio Φ R) :
    value p (q+t) = value p q + value p t :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

@[simp] theorem value_neg (p : Φ → R) (q : Portfolio Φ R) : value p (-q) = -value p q := by
  have h := value_add p q (-q)
  rw [add_neg_cancel, value_zero, eq_comm, add_eq_zero_iff_eq_neg] at h
  rw [h, neg_neg]

theorem value_smul (p : Φ → R) (x : R) (q : Portfolio Φ R) :
    value p (x • q) = x * value p q := by
  unfold value
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_assoc]

end Linear

theorem value_bounded {s : Set World} (bounded : ∀ x, ∃ b : R, ∀ w ∈ s, |eval w x| ≤ b)
    (q : Portfolio Φ R) : ∃ B : R, ∀ w ∈ s, |value (eval w) q| ≤ B := by
  choose b hb using bounded
  refine ⟨∑ x ∈ q.support, |q x| * b x, fun w hw => ?_⟩
  unfold value Finsupp.sum
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x w hw) (abs_nonneg _)

/-- No allowed order with bounded downside has unbounded upside.
This condition refers solely to the payoffs and the menu of orders. -/
def FiniteUpside (s : Set World) (eval : World → Φ → R) (A : Set (Portfolio Φ R)) : Prop :=
  ∀ q ∈ A, ∀ b : R, (∀ w ∈ s, b ≤ value (eval w) q) →
    ∃ B : R, ∀ w ∈ s, value (eval w) q ≤ B

theorem finiteUpside_of_bounded {s : Set World}
    (bounded : ∀ x, ∃ b : R, ∀ w ∈ s, |eval w x| ≤ b) {A : Set (Portfolio Φ R)} :
    FiniteUpside s eval A := by
  intro q _ _ _
  obtain ⟨B, hb⟩ := value_bounded bounded q
  exact ⟨B, fun w hw => (le_abs_self _).trans (hb w hw)⟩

theorem finiteUpside_of_initial
    (bounded : ∀ x, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w x| ≤ b)
    (n : ℕ) {A : Set (Portfolio Φ R)} : FiniteUpside (W.atDay n) eval A := by
  apply finiteUpside_of_bounded
  intro x
  obtain ⟨b, hb⟩ := bounded x
  exact ⟨b, fun w hw => hb w (W.anti (Nat.zero_le n) hw)⟩

variable {allowed : ℕ → Set (Portfolio Φ R)}

/-- A single dated order tests this condition. The downside remains
bounded forever because later worlds are included among today's. -/
theorem finiteUpside_of_one_day (safe : ∀ n, ∀ q ∈ allowed n,
    ¬ ExploitsStream W eval P (fun i => if i = n then q else 0)) (n : ℕ) :
    FiniteUpside (W.atDay n) eval (allowed n) := by
  intro q hq b low
  by_contra! win
  let T : Trader Φ R := fun i => if i = n then q else 0
  have eq (i : ℕ) (w) : worldProfit P eval T w i =
      if n ≤ i then value (eval w) q - value (P n) q else 0 := by
    unfold worldProfit dayProfit T
    have single (j : ℕ) : portfolioProfit P eval (if j = n then q else 0) w j =
        if n = j then value (eval w) q - value (P n) q else 0 := by
      by_cases e : j = n
      · subst j; simp [profit_value]
      simp [e, Ne.symm e]
    simp only [single, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  apply safe n q hq
  refine ⟨⟨|value (P n) q - b|, fun i w hw => ?_⟩, fun M => ?_⟩
  · rw [eq]
    split
    · linarith [low w (W.anti ‹n ≤ i› hw), le_abs_self (value (P n) q - b)]
    exact neg_nonpos.mpr (abs_nonneg _)
  · obtain ⟨w, hw, high⟩ := win (M + value (P n) q)
    exact ⟨n, w, hw, by rw [eq, ite_eq_left le_rfl]; linarith⟩

theorem finiteUpside_of_li (zero : ∀ n, 0 ∈ allowed n)
    (safe : IsLogicalInductorStream W eval {T | ∀ n, T n ∈ allowed n} P) (n : ℕ) :
    FiniteUpside (W.atDay n) eval (allowed n) := by
  refine finiteUpside_of_one_day (P := P) (fun t q hq => safe _ ?_) n
  intro i
  by_cases eq : i = t
  · subst i
    simpa using hq
  simpa [eq] using zero i

/-- A finite prefix of a downside-bounded trader has bounded upside.
The bound need only hold in the worlds still live on the dates tested. -/
theorem upper_prefix (localCap : ∀ n, FiniteUpside (W.atDay n) eval (allowed n))
    {T : Trader Φ R} (ht : ∀ i, T i ∈ allowed i) {B : R}
    (risk : ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit P eval T w n) (s : ℕ) :
    ∃ C : R, 0 ≤ C ∧ ∀ t ≤ s, ∀ w ∈ W.atDay t,
      ∑ i ∈ Finset.range t, dayProfit P eval T w i ≤ C ∧ worldProfit P eval T w t ≤ C := by
  have push (i : ℕ) (D : R)
      (h : ∀ w ∈ W.atDay i, ∑ j ∈ Finset.range i, dayProfit P eval T w j ≤ D) :
      ∃ C ≥ D, ∀ w ∈ W.atDay i, worldProfit P eval T w i ≤ C := by
    have eq (w) : worldProfit P eval T w i =
        (∑ j ∈ Finset.range i, dayProfit P eval T w j) +
          (value (eval w) (T i) - value (P i) (T i)) := by
      rw [worldProfit, Finset.sum_range_succ, dayProfit, profit_value]
    obtain ⟨U, limit⟩ := localCap i _ (ht i) (-B-D+value (P i) (T i)) (fun w hw => by
      linarith [risk i w hw, eq w, h w hw])
    exact ⟨D + |U - value (P i) (T i)|, le_add_of_nonneg_right (abs_nonneg _), fun w hw => by
      linarith [eq w, h w hw, limit w hw, le_abs_self (U-value (P i) (T i))]⟩
  induction s with
  | zero =>
    obtain ⟨C, nn, bound⟩ := push 0 0 (by simp)
    refine ⟨C, nn, ?_⟩
    intro t ht w hw
    obtain rfl := Nat.eq_zero_of_le_zero ht
    exact ⟨by simpa using nn, bound w hw⟩
  | succ s ih =>
    obtain ⟨D, nn, bound⟩ := ih
    have h (w) (hw : w ∈ W.atDay (s+1)) :
        ∑ j ∈ Finset.range (s+1), dayProfit P eval T w j ≤ D :=
      (bound s le_rfl w (W.anti (Nat.le_succ s) hw)).2
    obtain ⟨C, le, cap⟩ := push (s+1) D h
    refine ⟨C, nn.trans le, fun t ht w hw => ?_⟩
    rcases ht.eq_or_lt with rfl | lt
    · exact ⟨(h w hw).trans le, cap w hw⟩
    obtain ⟨pre, post⟩ := bound t (Nat.le_of_lt_succ lt) w hw
    exact ⟨pre.trans le, post.trans le⟩

end Rati.LogicalInduction.Universal
