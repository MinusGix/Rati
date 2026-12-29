/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementLawPrices

/-!
# When all positions with a floor have known payoffs

The multiplier test exactly characterizes protection. Individual
claims can still range over the entire rational line and can
reveal useful information about mispricing elsewhere.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Laws

open Game.Replay (Request)
open UnitStake (Floor limited has_floor)
open Mixtures (gain ClearsRisk AlmostOne)

variable {A : Set (Φ → ℚ)} {F : Finset Φ} {T : Finset (Portfolio Φ ℚ)}
  {q : Portfolio Φ ℚ} {L : Request Φ} {x : (Φ → ℚ) → ℚ}

def Rigid (s : Set World) (eval : World → Φ → ℚ) :=
  ∀ q, Floor s eval q → Known s eval q

theorem Rigid.cap (h : Rigid s eval) : FiniteUpside s eval Set.univ := by
  intro q _ b low
  by_cases live : s.Nonempty
  · obtain ⟨w, hw⟩ := live
    exact ⟨Universal.value (eval w) q, fun u hu => (h q ⟨b, low⟩ u hu w hw).le⟩
  exact ⟨0, fun w hw => (live ⟨w, hw⟩).elim⟩

theorem Prices.clears (ok : Prices s eval A) (rigid : Rigid s eval) : ClearsRisk s eval A := by
  classical
  intro L bid low ε pos
  obtain ⟨F, small⟩ := bid.finite
  let e j := project s eval (Finsupp.single j 1)
  let x p := ∑ j ∈ F, |L p j|
  have run : Scalar Φ x :=
    Scalar.sum (u := fun j p => |L p j|) F fun j _ => (Mixtures.quantity bid j).abs
  have known q (hq : q ∈ F.image e) : Known s eval q := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    exact rigid _ (has_floor (projected _))
  let δ := ε / ((F.card:ℚ) + 1)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨p, fit, test⟩ := ok _ known x run δ dp
  have floor : Floor s eval (L p) := by
    refine ⟨Universal.value p (L p) - 1, fun w hw => ?_⟩
    have bound := low p w hw
    unfold gain at bound
    linarith only [bound]
  have eq r : Universal.value r (L p) =
      ∑ j ∈ F, L p j * Universal.value r (e j) := by
    simpa only [fixed (limited rigid.cap floor)] using expand F (small p) (project s eval) r
  refine ⟨p, fit, fun w hw => ?_⟩
  rw [gain, eq, eq, ← sum_sub_distrib]
  have nn : 0 ≤ x p := sum_nonneg fun _ _ => abs_nonneg _
  apply le_trans (b := ∑ _ ∈ F, δ)
  · refine sum_le_sum fun j hj => ?_
    rw [← mul_sub]
    have bound := test _ (mem_image_of_mem e hj) w hw
    rw [abs_mul, abs_of_nonneg nn] at bound
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (single_le_sum
      (fun i _ => abs_nonneg (L p i)) hj) (abs_nonneg _)).trans bound
  rw [sum_const, nsmul_eq_mul]
  have eqδ : (F.card + (1:ℚ)) * δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [dp, eqδ]

theorem clears_iff (rigid : Rigid s eval) : ClearsRisk s eval A ↔ Prices s eval A :=
  ⟨fun h => prices_of_safe (W := .const s) (D := fun _ => A) (n := 0) (c := 1/2)
    (by norm_num) (Mixtures.first_risk_iff.mpr h _ (by norm_num) (by norm_num)),
    fun ok => ok.clears rigid⟩

theorem almost_iff (rigid : ∀ i ≥ n, Rigid (W.atDay i) eval) :
    AlmostOne W eval D n ↔ ∀ i ≥ n, Prices (W.atDay i) eval (D i) := by
  rw [Mixtures.risk_iff]
  exact forall_congr' fun i => forall_congr' fun le => clears_iff (rigid i le)

theorem defend_iff (rigid : ∀ i ≥ n, Rigid (W.atDay i) eval)
    (pos : 0 < c) (lt : c < 1) :
    (¬ Wins W eval D n (c, 0)) ↔ ∀ i ≥ n, Prices (W.atDay i) eval (D i) :=
  ⟨fun safe _ le => prices_of_safe pos.le (fun hit => start_later safe pos le hit.wins),
    fun tests => (almost_iff rigid).mpr tests c pos lt⟩

def Eventually (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  (∀ i, (D i).Nonempty) ∧ (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
    ∃ m, ∀ i ≥ m, Prices (W.atDay i) eval (D i)

theorem necessary (ok : Panel.Individual W eval D) : Eventually W eval D := by
  obtain ⟨m, c, cp, safe⟩ := Coverage.necessary ok
  exact ⟨ok.filled, ok.finiteUpside, m, fun _ le => prices_of_safe cp.le (safe _ le)⟩

theorem Eventually.joint (ok : Eventually W eval D)
    (rigid : ∀ i ≥ n, Rigid (W.atDay i) eval) : Panel.Joint W eval D := by
  obtain ⟨full, cap, m, h⟩ := ok
  have test := (almost_iff (D := D) (n := max n m)
    (fun i le => rigid i ((le_max_left ..).trans le))).mpr
    (fun i le => h i ((le_max_right ..).trans le))
  exact joint_iff.mpr ⟨full, cap, max n m, 1/2, by norm_num,
    test _ (by norm_num) (by norm_num)⟩

theorem criterion (rigid : ∀ i ≥ n, Rigid (W.atDay i) eval) :
    (Panel.Individual W eval D ↔ Eventually W eval D) ∧
    (Panel.Joint W eval D ↔ Eventually W eval D) :=
  ⟨⟨necessary, fun ok => (ok.joint rigid).individual⟩,
    ⟨fun ok => necessary ok.individual, fun ok => ok.joint rigid⟩⟩

theorem stationary (rigid : Rigid s eval) :
    Panel.Joint (.const s) eval (fun _ => A) ↔ Prices s eval A := by
  rw [(criterion (W := .const s) (eval := eval) (D := fun _ => A)
    (n := 0) (fun _ _ => rigid)).2]
  exact ⟨fun ⟨_, _, m, h⟩ => h m le_rfl,
    fun ok => ⟨fun _ => ok.full, fun _ => rigid.cap, 0, fun _ _ => ok⟩⟩

/-- A limit row need only price the known laws. Its other
coordinates may have nothing to do with the live worlds. -/
theorem prices_of_limit (rigid : Rigid s eval) (lim : p ∈ Game.numeric A)
    (same : ∀ q, Known s eval q → ∀ w ∈ s, Universal.value (eval w) q = Universal.value p q) :
    Prices s eval A := by
  apply (clears_iff rigid).mp
  intro L bid low ε ep
  have rule := (bid.pay p).sub bid.cost
  obtain ⟨u, near, fit⟩ := Game.Reports.price_filter lim
  obtain ⟨r, hr, le⟩ := (fit.and (rule.tracks near ε ep)).exists
  simp only [sub_self, zero_sub, abs_neg] at le
  have floor : Floor s eval (L r) := by
    refine ⟨Universal.value r (L r) - 1, fun w hw => ?_⟩
    have bound := low r w hw
    unfold gain at bound
    linarith only [bound]
  refine ⟨r, hr, fun w hw => ?_⟩
  rw [gain, same _ (rigid _ floor) w hw]
  exact (le_abs_self _).trans le

end Laws

end Announcement

end Rati.LogicalInduction.Compact
