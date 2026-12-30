/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ExposureMenu

/-!
# Exact protection under a daily share cap

Allow any fixed schedule trading on the day's menu, with an arbitrary daily
bound on total absolute shares. Every listed claim settles to a specified
endpoint from one side. This includes both binary answers and one-sided
graded errors. The delay can depend on the claim, its listing date, and
the tolerance. No common deadline or permanently surviving model is needed.

* `Fits.exists_iff` tests existence by summing the volume-weighted errors
  against *one* plausible world at any chosen horizon. Every individual
  listing counts, even when the same claim is listed repeatedly.
* `Fits.price_iff` tests a particular price path. Its extra condition is
  finite total volume-weighted distance from the settlement quotes.
* `Fits.binary_iff` and `unit_true_iff` specialize to binary claims. At
  unit volume, count dates on which a false claim could have been traded,
  in the single world selected at the horizon.

Every negative conclusion already holds with at most one order daily. All
schedules, including the one exploiting a given market, may be chosen with
knowledge of the entire market. This order of quantifiers leaves open the search
for an online trading algorithm.
-/

namespace Rati.LogicalInduction.Exposure.Menu

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {M : Menu Φ R} {W : WorldStream World} {v : World → Φ → R}
    {K : Rules Φ R} {A P Q : Market Φ R} {s t N : ℕ} {δ C : R} {T : Trader Φ R}
    {p : ℕ → Option Φ} {g : World → ℕ → Φ → R}

/-- The difference of two price paths, tested just on live dates. -/
def change (P A : Market Φ R) (_w : World) (i : ℕ) (x : Φ) : R :=
  P i x - A i x

/-- An exposure bound alone suffices at any quote, regardless of settlement. -/
theorem Limited.upper (bound : M.Limited W (gap v P)) (fit : M.Fits K) :
    ∃ B : R, ∀ T ∈ K.traders, ∀ N, ∀ w ∈ W.atDay N, |worldProfit P v T w N| ≤ B := by
  obtain ⟨B, h⟩ := bound
  exact ⟨B, fun U hu => fit.bound_iff.mp h U hu (by simp)⟩

theorem Limited.protects (bound : M.Limited W (gap v P)) (fit : M.Fits K) :
    IsLogicalInductorStream W v K.traders P := by
  obtain ⟨B, h⟩ := bound.upper fit
  rintro U hu ⟨_, large⟩
  obtain ⟨N, w, hw, gt⟩ := large B
  exact gt.not_ge ((le_abs_self _).trans (h U hu N w hw))

theorem Limited.move (h : M.Limited W (gap v A))
    (d : M.Limited W (change P A)) : M.Limited W (gap v P) := by
  apply h.triangle d
  intro w i x
  exact (abs_sub_le (v w x) (A i x) (P i x)).trans (by rw [abs_sub_comm (A i x)]; exact le_rfl)

theorem Limited.distance (h : M.Limited W (gap v A))
    (b : M.Limited W (gap v P)) : M.Limited W (change P A) := by
  apply b.triangle h
  intro w i x
  exact (abs_sub_le (P i x) (v w x) (A i x)).trans (by rw [abs_sub_comm (P i x)]; exact le_rfl)

theorem locallyBounded_of_unit
    (hv : ∀ w ∈ W.atDay 0, ∀ x, 0 ≤ v w x ∧ v w x ≤ 1)
    (hp : ∀ n, ∀ x ∈ M.listed n, 0 ≤ P n x ∧ P n x ≤ 1) :
    M.LocallyBounded W (gap v P) := by
  intro n
  refine ⟨M.volume n, M.nonneg n, fun w hw x hx => mul_le_of_le_one_right (M.nonneg n) ?_⟩
  obtain ⟨lo, hi⟩ := hv w (W.anti (Nat.zero_le n) hw) x
  obtain ⟨l, h⟩ := hp n x hx
  rw [gap, abs_le]
  constructor <;> linarith

variable [Archimedean R]

/-- At one-sided quotes the maximizing orientations have zero downside, so
a unit-risk tail bound controls the absolute error of every late order. -/
theorem Fits.tail_reference (fit : M.Fits K) (side : M.OneSided W v A)
    (safe : IsLogicalInductorStream W v K.traders A) :
    ∃ s : ℕ, ∃ C : R, 1 ≤ C ∧ M.Bound W (gap v A) s C := by
  obtain ⟨s, B, hb, cap⟩ := Universal.tail_bound K.zero K.scale safe
  refine ⟨s, B, hb, ?_⟩
  intro p hp late N w hw
  obtain ⟨T, ht, idle, earn⟩ := fit.realize side hp
  rw [← earn N w hw]
  refine cap T ht (fun i hi => idle i (late i hi)) N ?_ w hw
  intro i _ u hu
  rw [earn i u hu]
  exact (neg_nonpos.mpr zero_le_one).trans (charge_nonneg ..)

/-- A protected market has bounded absolute profit on *all* sufficiently
late schedules, even those without an imposed downside bound. -/
theorem Fits.tail (fit : M.Fits K) (side : M.OneSided W v A) (pay : M.Resolves W v A)
    (safe : IsLogicalInductorStream W v K.traders P) :
    ∃ s : ℕ, ∃ C : R, M.Bound W (gap v P) s C := by
  obtain ⟨fair, small⟩ := (Exposure.protects_iff (fit.settles pay)).mp safe
  obtain ⟨s, B, hb, bound⟩ := fit.tail_reference side fair
  obtain ⟨t, close⟩ := small 1 zero_lt_one
  refine ⟨max s t, B + B, fit.bound_iff.mpr ?_⟩
  intro U hu idle N w hw
  have upper := fit.bound_iff.mp bound U hu
    (fun i hi => idle i (hi.trans_le (le_max_left _ _)))
  have d := close.scaled hb hu (fun i hi => idle i (hi.trans_le (le_max_right _ _)))
    ⟨w, hw⟩ (fun i _ => upper i)
  rw [difference_eq v w, mul_one] at d
  rw [← sub_add_cancel (worldProfit P v U w N) (worldProfit A v U w N)]
  exact (abs_add_le _ _).trans (add_le_add d (upper N w hw))

/-- Test a particular market directly against its own quoted prices. -/
theorem Fits.protects_iff (fit : M.Fits K) (side : M.OneSided W v A)
    (pay : M.Resolves W v A) (finite : M.LocallyBounded W (gap v P)) :
    IsLogicalInductorStream W v K.traders P ↔ M.Limited W (gap v P) := by
  refine ⟨fun safe => ?_, fun h => h.protects fit⟩
  obtain ⟨_, _, bound⟩ := fit.tail side pay safe
  exact bound.limited finite

/-- Test existence without any restriction on the competing market's quotes. -/
theorem Fits.exists_iff (fit : M.Fits K) (side : M.OneSided W v A)
    (pay : M.Resolves W v A) (finite : M.LocallyBounded W (gap v A)) :
    (∃ P, IsLogicalInductorStream W v K.traders P) ↔ M.Limited W (gap v A) :=
  (Exposure.exists_iff (fit.settles pay)).trans (fit.protects_iff side pay finite)

/-- Separate unavoidable interim risk from the freedom to change prices.
Finite distance means uniformly bounded partial sums of absolute discrepancies
with the day's volume as weight. Only dates with plausible worlds count. -/
theorem Fits.price_iff (fit : M.Fits K) (side : M.OneSided W v A)
    (pay : M.Resolves W v A) (ref : M.LocallyBounded W (gap v A))
    (finite : M.LocallyBounded W (gap v P)) :
    IsLogicalInductorStream W v K.traders P ↔
      M.Limited W (gap v A) ∧ M.Limited W (change P A) := by
  constructor
  · intro safe
    have h := (fit.exists_iff side pay ref).mp ⟨P, safe⟩
    exact ⟨h, h.distance ((fit.protects_iff side pay finite).mp safe)⟩
  · exact fun ⟨h, f⟩ => (h.move f).protects fit

section Binary

/-- A listing can disagree in the given world. This predicate does not sum
over worlds, or over *all* wrong claims on a day. -/
def Disagrees (M : Menu Φ R) (v : World → Φ → R) (A : Market Φ R)
    (w : World) (i : ℕ) : Prop :=
  ∃ x ∈ M.listed i, v w x ≠ A i x

/-- Each date contributes at most once. -/
noncomputable def openDays (M : Menu Φ R) (v : World → Φ → R) (A : Market Φ R)
    (w : World) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (M.Disagrees v A w)

omit [IsStrictOrderedRing R] [Archimedean R] in
@[simp] theorem mem_openDays {w : World} {i : ℕ} :
    i ∈ M.openDays v A w N ↔ i ≤ N ∧ M.Disagrees v A w i := by
  classical
  simp [openDays]

omit [Archimedean R] in
/-- Exact verification suffices for the convergence assumption. -/
theorem resolves_of_reveal
    (reveal : ∀ n, ∀ x ∈ M.listed n, ∃ m, ∀ w ∈ W.atDay m, v w x = A n x) :
    M.Resolves W v A := by
  intro n x hx δ pos
  obtain ⟨m, hm⟩ := reveal n x hx
  exact ⟨m, fun w hw => by rw [hm w hw, sub_self, abs_zero]; exact pos.le⟩

omit [IsStrictOrderedRing R] [Archimedean R] in
theorem oneSided_of_endpoint
    (unit : ∀ w ∈ W.atDay 0, ∀ x, 0 ≤ v w x ∧ v w x ≤ 1)
    (ends : ∀ n, ∀ x ∈ M.listed n, A n x = 0 ∨ A n x = 1) :
    M.OneSided W v A := by
  intro i x hx
  rcases ends i x hx with eq | eq
  · exact Or.inl fun w hw => eq.le.trans (unit w (W.anti (Nat.zero_le i) hw) x).1
  · exact Or.inr fun w hw => (unit w (W.anti (Nat.zero_le i) hw) x).2.trans eq.ge

omit [Archimedean R] in
private theorem magnitude {a b : R} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : a ≠ b) : |a - b| = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

omit [Archimedean R] in
/-- Under binary payouts a worst listing costs the entire volume exactly
when some listing has the wrong value in this world. -/
theorem binary_limited_iff
    (binary : ∀ w ∈ W.atDay 0, ∀ x, v w x = 0 ∨ v w x = 1)
    (ends : ∀ n, ∀ x ∈ M.listed n, A n x = 0 ∨ A n x = 1) :
    M.Limited W (gap v A) ↔
      ∃ B : R, ∀ N, ∀ w ∈ W.atDay N, (∑ i ∈ M.openDays v A w N, M.volume i) ≤ B := by
  classical
  constructor
  · rintro ⟨B, h⟩
    refine ⟨B, fun N w hw => ?_⟩
    have witness (i : ℕ) : ∃ a : Option Φ, (∀ x, a = some x → x ∈ M.listed i) ∧
        M.fee (gap v A w i) i a = if M.Disagrees v A w i then M.volume i else 0 := by
      by_cases d : M.Disagrees v A w i
      · obtain ⟨x, hx, bad⟩ := d
        refine ⟨some x, fun y e => Option.some.inj e ▸ hx, ?_⟩
        have one := magnitude (binary w (W.anti (Nat.zero_le N) hw) x) (ends i x hx) bad
        rw [fee, gap, one, mul_one, ite_eq_left (show M.Disagrees v A w i from ⟨x, hx, bad⟩)]
      · exact ⟨none, by simp [fee, d]⟩
    choose p hp cost using witness
    have eq : M.charge p (gap v A w) N = ∑ i ∈ M.openDays v A w N, M.volume i := by
      unfold charge openDays
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun i _ => cost i)
    exact eq ▸ h p hp (by simp) N w hw
  · rintro ⟨B, h⟩
    refine ⟨B, fun p hp _ N w hw => le_trans ?_ (h N w hw)⟩
    unfold charge openDays
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    have nonneg : 0 ≤ if M.Disagrees v A w i then M.volume i else 0 := by
      split
      · exact M.nonneg i
      · exact le_rfl
    cases e : p i with
    | none => exact nonneg
    | some x =>
      by_cases hx : v w x = A i x
      · rw [fee, gap, hx, sub_self, abs_zero, mul_zero]
        exact nonneg
      · have d : M.Disagrees v A w i := ⟨x, hp i x e, hx⟩
        have one := magnitude (binary w (W.anti (Nat.zero_le N) hw) x) (ends i x (hp i x e)) hx
        rw [fee, gap, one, mul_one, ite_eq_left d]

/-- Weighted counting criterion for any sequence of volumes. -/
theorem Fits.binary_iff (fit : M.Fits K)
    (binary : ∀ w ∈ W.atDay 0, ∀ x, v w x = 0 ∨ v w x = 1)
    (ends : ∀ n, ∀ x ∈ M.listed n, A n x = 0 ∨ A n x = 1)
    (reveal : ∀ n, ∀ x ∈ M.listed n, ∃ m, ∀ w ∈ W.atDay m, v w x = A n x) :
    (∃ P, IsLogicalInductorStream W v K.traders P) ↔
      ∃ B : R, ∀ N, ∀ w ∈ W.atDay N, (∑ i ∈ M.openDays v A w N, M.volume i) ≤ B := by
  have unit : ∀ w ∈ W.atDay 0, ∀ x, 0 ≤ v w x ∧ v w x ≤ 1 := by
    intro w hw x
    rcases binary w hw x with h | h <;> simp [h]
  have ref : ∀ n, ∀ x ∈ M.listed n, 0 ≤ A n x ∧ A n x ≤ 1 := by
    intro n x hx
    rcases ends n x hx with h | h <;> simp [h]
  exact (fit.exists_iff (oneSided_of_endpoint unit ends) (resolves_of_reveal reveal)
    (locallyBounded_of_unit unit ref)).trans (binary_limited_iff binary ends)

/-- At unit volume, count opportunities to trade. -/
theorem Fits.count_iff (fit : M.Fits K) (one : ∀ n, M.volume n = 1)
    (binary : ∀ w ∈ W.atDay 0, ∀ x, v w x = 0 ∨ v w x = 1)
    (ends : ∀ n, ∀ x ∈ M.listed n, A n x = 0 ∨ A n x = 1)
    (reveal : ∀ n, ∀ x ∈ M.listed n, ∃ m, ∀ w ∈ W.atDay m, v w x = A n x) :
    (∃ P, IsLogicalInductorStream W v K.traders P) ↔
      ∃ B : ℕ, ∀ N, ∀ w ∈ W.atDay N, (M.openDays v A w N).card ≤ B := by
  rw [fit.binary_iff binary ends reveal]
  simp only [one, Finset.sum_const, nsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨B, h⟩
    obtain ⟨b, hb⟩ := exists_nat_gt B
    exact ⟨b, fun N w hw => Nat.cast_le.mp ((h N w hw).trans hb.le)⟩
  · rintro ⟨B, h⟩
    exact ⟨B, fun N w hw => Nat.cast_le.mpr (h N w hw)⟩

/-- Trade at most one share in absolute value, split across a daily menu. -/
def oneShare (S : ℕ → Set Φ) (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Menu Φ R := ⟨S, fun _ => 1, fun _ => zero_le_one⟩

/-- The dates through `N` on which some listed claim was false in `w`. -/
noncomputable def falseDates (S : ℕ → Set Φ) (v : World → Φ → R)
    (w : World) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun i => ∃ x ∈ S i, v w x = 0)

omit [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] in
@[simp] theorem mem_falseDates {w : World} {i : ℕ} {S : ℕ → Set Φ} :
    i ∈ falseDates S v w N ↔ i ≤ N ∧ ∃ x ∈ S i, v w x = 0 := by
  classical
  simp [falseDates]

/-- The unit-stake, eventually-true criterion. Existence permits changing prices
and needs no surviving world or common upper bound on the revelation delays.
Whenever the bound holds one can quote one from the start. -/
theorem unit_true_iff (S : ℕ → Set Φ)
    (binary : ∀ w ∈ W.atDay 0, ∀ x, v w x = 0 ∨ v w x = 1)
    (reveal : ∀ n, ∀ x ∈ S n, ∃ m, ∀ w ∈ W.atDay m, v w x = 1) :
    (∃ P, (∀ n x, 0 ≤ P n x ∧ P n x ≤ 1) ∧
      IsLogicalInductorStream W v (oneShare S R).full.traders P) ↔
      ∃ B : ℕ, ∀ N, ∀ w ∈ W.atDay N, (falseDates S v w N).card ≤ B := by
  let Q : Market Φ R := fun _ _ => 1
  let D := oneShare S R
  have eq (N : ℕ) (w : World) (hw : w ∈ W.atDay N) :
      D.openDays v Q w N = falseDates S v w N := by
    ext i
    rw [mem_openDays, mem_falseDates]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨x, hx, wrong⟩
      exact ⟨x, hx, (binary w (W.anti (Nat.zero_le N) hw) x).resolve_right wrong⟩
    · rintro ⟨x, hx, bad⟩
      exact ⟨x, hx, bad.trans_ne zero_ne_one⟩
  have count := D.fits_full.count_iff (A := Q) (fun _ => rfl) binary
    (fun _ _ _ => Or.inr rfl) reveal
  constructor
  · rintro ⟨P, _, li⟩
    obtain ⟨B, h⟩ := count.mp ⟨P, li⟩
    exact ⟨B, fun N w hw => eq N w hw ▸ h N w hw⟩
  · rintro ⟨B, h⟩
    have somePrice := count.mpr ⟨B, fun N w hw => (eq N w hw).symm ▸ h N w hw⟩
    exact ⟨Q, fun _ _ => ⟨zero_le_one, le_rfl⟩,
      (Exposure.exists_iff (D.fits_full.settles (A := Q) (v := v) (W := W)
        (resolves_of_reveal reveal))).mp somePrice⟩

end Binary

end Rati.LogicalInduction.Exposure.Menu
