/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ExposureTransfer

/-!
# Daily menus and the cost of exposure

Fix any set of available claims and a nonnegative volume per date. A quote
allocates a value to each order. At a given horizon in a given plausible
world, the largest possible absolute profit can be read from the payoffs
of single claims. Finite support permits the reduction even when the menu
is infinite and there is no maximizing claim. Use all selections of a
single claim per day to express a bound without taking suprema in the field.

One-sided settlement adds something stronger. The sign making a given claim
profitable against its settlement price can be fixed simultaneously for all
worlds still plausible that day. The same sequence then witnesses an exposure
bound on every prefix, while never losing money.
-/

namespace Rati.LogicalInduction.Exposure

/-- The volume cap can vary arbitrarily with the date and can be zero. -/
structure Menu (Φ R : Type*) [Zero R] [LE R] where
  listed : ℕ → Set Φ
  volume : ℕ → R
  nonneg : ∀ n, 0 ≤ volume n

namespace Menu

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {M : Menu Φ R} {W : WorldStream World} {v : World → Φ → R}
    {K : Rules Φ R} {A P Q : Market Φ R} {s t N : ℕ} {δ C : R} {T : Trader Φ R}
    {p : ℕ → Option Φ} {g : World → ℕ → Φ → R}

/-- Every allowed order uses listed claims, with the sum of absolute quantities
bounded by today's volume. -/
def Allows (M : Menu Φ R) (n : ℕ) (q : Portfolio Φ R) : Prop :=
  (∀ x ∈ q.support, x ∈ M.listed n) ∧ q.sum (fun _ r => |r|) ≤ M.volume n

/-- A trader may allocate the full volume to any one listed claim.
Other mixtures are optional. -/
structure Fits (M : Menu Φ R) (K : Rules Φ R) : Prop where
  upper : ∀ n, ∀ q ∈ K.orders n, M.Allows n q
  single : ∀ n, ∀ x ∈ M.listed n, Finsupp.single x (M.volume n) ∈ K.orders n

/-- The full daily menu, permitting all finite mixtures under the cap. -/
def full (M : Menu Φ R) : Rules Φ R where
  orders n := {q | M.Allows n q}
  zero n := by simp [Allows, M.nonneg]
  neg n q h := by
    obtain ⟨listed, vol⟩ := (show M.Allows n q from h)
    refine ⟨by rwa [Finsupp.support_neg], ?_⟩
    rw [Finsupp.sum_neg_index (by simp)]
    simpa only [abs_neg] using vol
  scale n q h c lc uc := by
    obtain ⟨listed, vol⟩ := (show M.Allows n q from h)
    refine ⟨fun _ hx => listed _ (Finsupp.support_smul hx), ?_⟩
    rw [Finsupp.sum_smul_index' (by simp)]
    simp only [smul_eq_mul, abs_mul, abs_of_nonneg lc, Finsupp.sum, ← Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) uc).trans vol

/-- The other endpoint permits at most one nonzero order each day. -/
def single (M : Menu Φ R) : Rules Φ R where
  orders n := {q | q ∈ M.full.orders n ∧ q.support.card ≤ 1}
  zero n := ⟨M.full.zero n, by simp⟩
  neg n q h := ⟨M.full.neg _ _ h.1, by rw [Finsupp.support_neg]; exact h.2⟩
  scale n q h c lc uc := ⟨M.full.scale _ _ h.1 c lc uc,
    (Finset.card_le_card Finsupp.support_smul).trans h.2⟩

theorem fits_full (M : Menu Φ R) : M.Fits M.full where
  upper _ _ h := h
  single n x hx := by
    refine ⟨?_, ?_⟩
    · intro y hy
      exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hy)).symm ▸ hx
    · rw [Finsupp.sum_single_index (by simp)]
      exact (abs_of_nonneg (M.nonneg n)).le

theorem fits_single (M : Menu Φ R) : M.Fits M.single where
  upper _ _ h := h.1
  single n x hx := ⟨M.fits_full.single n x hx,
    (Finset.card_le_card Finsupp.support_single_subset).trans (Finset.card_singleton x).le⟩

/-- A selection may skip any date, in particular those with an empty menu. -/
def Selects (M : Menu Φ R) (p : ℕ → Option Φ) : Prop :=
  ∀ n x, p n = some x → x ∈ M.listed n

/-- Weighted absolute error on a selected claim. -/
def fee (M : Menu Φ R) (f : Φ → R) (n : ℕ) : Option Φ → R
  | none => 0
  | some x => M.volume n * |f x|

theorem fee_nonneg (M : Menu Φ R) (f : Φ → R) (n : ℕ) (x : Option Φ) :
    0 ≤ M.fee f n x := by
  cases x with
  | none => exact le_rfl
  | some x => exact mul_nonneg (M.nonneg n) (abs_nonneg _)

/-- Total error up to the horizon, evaluated in *one* world. -/
def charge (M : Menu Φ R) (p : ℕ → Option Φ) (f : ℕ → Φ → R) (N : ℕ) : R :=
  ∑ n ∈ Finset.range (N + 1), M.fee (f n) n (p n)

theorem charge_nonneg (M : Menu Φ R) (p : ℕ → Option Φ) (f : ℕ → Φ → R) (N : ℕ) :
    0 ≤ M.charge p f N := Finset.sum_nonneg fun _ _ => M.fee_nonneg _ _ _

/-- A bound after discarding a fixed initial segment. -/
def Bound (M : Menu Φ R) (W : WorldStream World) (g : World → ℕ → Φ → R)
    (s : ℕ) (B : R) : Prop :=
  ∀ p, M.Selects p → (∀ i < s, p i = none) →
    ∀ N, ∀ w ∈ W.atDay N, M.charge p (g w) N ≤ B

/-- Uniform exposure over all finite horizons and plausible worlds. -/
def Limited (M : Menu Φ R) (W : WorldStream World) (g : World → ℕ → Φ → R) : Prop :=
  ∃ B, M.Bound W g 0 B

/-- The exposure to an order is the difference between payoff and quote. -/
def gap (v : World → Φ → R) (P : Market Φ R) (w : World) (n : ℕ) (x : Φ) : R :=
  v w x - P n x

/-- The sign of each payoff difference can be fixed across the worlds then
plausible. Different claims may have different signs. -/
def OneSided (M : Menu Φ R) (W : WorldStream World) (v : World → Φ → R)
    (A : Market Φ R) : Prop :=
  ∀ n, ∀ x ∈ M.listed n,
    (∀ w ∈ W.atDay n, A n x ≤ v w x) ∨ (∀ w ∈ W.atDay n, v w x ≤ A n x)

/-- Each listing eventually settles to within every positive tolerance.
The tolerance and the particular listing can both affect the delay. -/
def Resolves (M : Menu Φ R) (W : WorldStream World) (v : World → Φ → R)
    (A : Market Φ R) : Prop :=
  ∀ n, ∀ x ∈ M.listed n, ∀ ε : R, 0 < ε → ∃ m, ∀ w ∈ W.atDay m, |v w x - A n x| ≤ ε

/-- Each day's volume-weighted error has a bound over all listings and all
worlds still plausible then. The bound can vary with time. -/
def LocallyBounded (M : Menu Φ R) (W : WorldStream World) (g : World → ℕ → Φ → R) : Prop :=
  ∀ n, ∃ B : R, 0 ≤ B ∧ ∀ w ∈ W.atDay n, ∀ x ∈ M.listed n, M.volume n * |g w n x| ≤ B

theorem order_bound {q : Portfolio Φ R} {n : ℕ}
    (h : M.Allows n q) {w : World} (nonneg : 0 ≤ C)
    (le : ∀ x ∈ q.support, |v w x - P n x| ≤ C) :
    |portfolioProfit P v q w n| ≤ M.volume n * C := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right h.2 nonneg))
  unfold Finsupp.sum
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x hx => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le x hx) (abs_nonneg _)

/-- Finite support lets us pass from convergence of each listed claim to
settlement of every allowed portfolio. -/
theorem Fits.settles (h : M.Fits K) (pay : M.Resolves W v A) :
    Settles W v K A := by
  classical
  intro n q hq ε pos
  let δ := ε / (M.volume n + 1)
  have dpos : 0 < δ := div_pos pos (by linarith [M.nonneg n])
  have ex : ∀ x ∈ q.support, ∃ m, ∀ w ∈ W.atDay m, |v w x - A n x| ≤ δ :=
    fun x hx => pay n x ((h.upper n q hq).1 x hx) δ dpos
  choose! day proof using ex
  refine ⟨q.support.sup day, fun w hw => (order_bound (h.upper n q hq) dpos.le
    (fun x hx => proof x hx w (W.anti (Finset.le_sup hx) hw))).trans ?_⟩
  have hp : 0 < M.volume n + 1 := by linarith [M.nonneg n]
  unfold δ
  rw [← mul_div_assoc, div_le_iff₀ hp]
  linarith

/-- For each fixed world choose a worst supported claim every day. This
does not require a maximizer over the entire menu. -/
theorem Fits.majorize (h : M.Fits K) (hk : T ∈ K.traders) (P : Market Φ R)
    (v : World → Φ → R) (w : World) :
    ∃ p, M.Selects p ∧ (∀ i, T i = 0 → p i = none) ∧
      ∀ N, |worldProfit P v T w N| ≤ M.charge p (gap v P w) N := by
  classical
  have ex (n : ℕ) : ∃ a : Option Φ, (∀ x, a = some x → x ∈ M.listed n) ∧
      (T n = 0 → a = none) ∧ |dayProfit P v T w n| ≤ M.fee (gap v P w n) n a := by
    by_cases hz : T n = 0
    · exact ⟨none, by simp [dayProfit, hz, fee]⟩
    obtain ⟨x, hx, mx⟩ := Finset.exists_max_image (T n).support
      (fun y => |v w y - P n y|) (Finsupp.support_nonempty_iff.mpr hz)
    exact ⟨some x, fun y hy => Option.some.inj hy ▸ (h.upper n _ (hk n)).1 x hx,
      fun h0 => (hz h0).elim, order_bound (h.upper n _ (hk n)) (abs_nonneg _) mx⟩
  choose p hp idle cost using ex
  exact ⟨p, hp, idle, fun N => (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun i _ => cost i)⟩

/-- Simultaneous attainment when the orientation of each selected claim is
known. For a single specified world the orientation is always known. -/
theorem Fits.realize (h : M.Fits K) (side : M.OneSided W v A) (hp : M.Selects p) :
    ∃ T ∈ K.traders, (∀ i, p i = none → T i = 0) ∧
      ∀ N, ∀ w ∈ W.atDay N, worldProfit A v T w N = M.charge p (gap v A w) N := by
  have ex (n : ℕ) : ∃ q ∈ K.orders n, (p n = none → q = 0) ∧
      ∀ w ∈ W.atDay n, portfolioProfit A v q w n = M.fee (gap v A w n) n (p n) := by
    cases e : p n with
    | none => exact ⟨0, K.zero n, by simp [fee]⟩
    | some x =>
      rcases side n x (hp n x e) with pos | neg
      · refine ⟨_, h.single n x (hp n x e), by simp, fun w hw => ?_⟩
        rw [portfolioProfit_single, fee, gap, abs_of_nonneg (sub_nonneg.mpr (pos w hw))]
      · refine ⟨_, K.neg n _ (h.single n x (hp n x e)), by simp, fun w hw => ?_⟩
        rw [portfolioProfit_neg, portfolioProfit_single, fee, gap,
          abs_of_nonpos (sub_nonpos.mpr (neg w hw)), mul_neg]
  choose T hk idle cost using ex
  refine ⟨T, hk, idle, fun N w hw => Finset.sum_congr rfl fun n hn => ?_⟩
  exact cost n w (W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hw)

/-- Exact finite-horizon duality. The same constant bounds absolute profit
and the charge of every selection. -/
theorem Fits.bound_iff (h : M.Fits K) :
    M.Bound W (gap v P) s C ↔
      ∀ T ∈ K.traders, (∀ i < s, T i = 0) →
        ∀ N, ∀ w ∈ W.atDay N, |worldProfit P v T w N| ≤ C := by
  constructor
  · intro bound U hu idle N w hw
    obtain ⟨p, hp, stop, cost⟩ := h.majorize hu P v w
    exact (cost N).trans (bound p hp (fun i hi => stop i (idle i hi)) N w hw)
  · intro bound p hp late N w hw
    have side : M.OneSided (.const {w}) v P := by
      intro i x _
      rcases le_total (P i x) (v w x) with le | ge
      · exact Or.inl fun u hu => (show u = w from hu).symm ▸ le
      · exact Or.inr fun u hu => (show u = w from hu).symm ▸ ge
    obtain ⟨T, ht, idle, earn⟩ := h.realize side hp
    rw [← earn N w rfl]
    exact (le_abs_self _).trans (bound T ht (fun i hi => idle i (late i hi)) N w hw)

/-- A per-date bound absorbs a finite initial segment, including arbitrary
volumes on those dates. -/
theorem Bound.limited (h : M.Bound W g s C) (finite : M.LocallyBounded W g) :
    M.Limited W g := by
  choose L pos hB using finite
  refine ⟨C + ∑ n ∈ Finset.range s, L n, fun p hp _ N w hw => ?_⟩
  let q (i : ℕ) := if i < s then none else p i
  have hq : M.Selects q := by
    intro i x hi
    by_cases m : i < s
    · simp [q, m] at hi
    · exact hp i x (by simpa [q, m] using hi)
  have tail := h q hq (fun i hi => ite_eq_left hi) N w hw
  have head : ∑ i ∈ Finset.range (N+1), (if i < s then L i else 0) ≤
      ∑ n ∈ Finset.range s, L n := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) ?_
    exact fun i _ _ => pos i
  refine le_trans ?_ (add_le_add tail head)
  unfold charge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases m : i < s
  · have now := W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hw
    simp only [q, ite_eq_left m, fee, zero_add]
    cases e : p i with
    | none => exact pos i
    | some x => exact hB i w now x (hp i x e)
  · simp [q, m]

/-- Absolute errors compose through a change of quote. -/
theorem Limited.triangle {g₁ g₂ : World → ℕ → Φ → R}
    (h₁ : M.Limited W g₁) (h₂ : M.Limited W g₂)
    (le : ∀ w n x, |g w n x| ≤ |g₁ w n x| + |g₂ w n x|) :
    M.Limited W g := by
  obtain ⟨B, hb⟩ := h₁
  obtain ⟨D, hd⟩ := h₂
  refine ⟨B + D, fun p hp hi N w hw => le_trans ?_
    (add_le_add (hb _ hp hi N w hw) (hd _ hp hi N w hw))⟩
  unfold charge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  cases p n with
  | none => simp [fee]
  | some x =>
    simp only [fee, ← mul_add]
    exact mul_le_mul_of_nonneg_left (le w n x) (M.nonneg n)

end Menu

end Rati.LogicalInduction.Exposure
