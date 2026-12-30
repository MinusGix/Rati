/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCoverageStatic

/-!
# A geometric condition for a positive stake

Every positive price cap on a solvent affine portfolio must
cover the same fraction of its payoff in every live world.
Different portfolios may use different parts of the menu. No
compactness or bound on prices is needed for necessity.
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

namespace Coverage

open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)

variable {A B : Set (Φ → ℚ)} {z : Strategy Φ} {f : Family Φ}
  {L : Request Φ} {q : Portfolio Φ ℚ} {r : Φ → ℚ}

def Depth (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) (c : ℚ) :=
  ∀ a : Gamble Φ ℚ, (∀ w ∈ s, 0 ≤ value a (eval w)) →
    ∀ K : ℚ, 0 < K → (∀ p ∈ A, value a p ≤ K) →
      ∀ w ∈ s, c * value a (eval w) ≤ K

def Uniform (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  (∀ i, (D i).Nonempty) ∧ (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
    ∃ m c, 0 < c ∧ ∀ i ≥ m, Depth (W.atDay i) eval (D i) c

theorem Depth.less (h : Depth s eval A c) (le : d ≤ c) : Depth s eval A d :=
  fun a low K pos cap w hw =>
    (mul_le_mul_of_nonneg_right le (low w hw)).trans (h a low K pos cap w hw)

theorem Depth.enlarge (h : Depth s eval A c) (more : A ⊆ B) : Depth s eval B c :=
  fun a low K pos cap => h a low K pos (fun p hp => cap p (more hp))

theorem depth_of_safe (pos : 0 < c) (safe : ¬ Within W eval D 1 n (c, 0)) :
    Depth (W.atDay n) eval (D n) c := by
  intro a low K kp cap w hw
  by_contra! high
  let t p := max 1 (value a p / K)
  let x p := (1 / t p) * (c/K)
  have pay r : value a r = a.1 + Universal.value r a.2 := rfl
  have expr : Scalar Φ x := by
    have cost : Scalar Φ (fun r => value a r) := (Scalar.const a.1).add (.cost a.2)
    simpa only [x, t, div_eq_mul_inv] using
      ((cost.mul (.const K⁻¹)).safeInv.mul (.const (c/K)))
  have rule : Bid Φ (fun p => x p • a.2) := (Bid.fixed a.2).scale expr
  have eq p r : value (next (c, 0) p (x p • a.2)) r = c + x p * (value a r - value a p) := by
    rw [mark_next, value_cash, Universal.value_smul, Universal.value_smul, ← mul_sub,
      pay, pay, add_sub_add_left_eq_sub]
  apply safe
  rw [Within]
  refine ⟨_, rule, fun p v hv => ?_, fun p fit => .inl ⟨w, hw, ?_⟩⟩
  · have tp : 0 < t p := zero_lt_one.trans_le (le_max_left ..)
    have xp : 0 < x p := mul_pos (one_div_pos.mpr tp) (div_pos pos kp)
    have bound : value a p ≤ t p * K := (div_le_iff₀ kp).mp (le_max_right ..)
    have spent : x p * (t p * K) = c := by unfold x; field_simp
    rw [eq, mul_sub]
    linarith only [spent, mul_le_mul_of_nonneg_left bound xp.le,
      mul_nonneg xp.le (low v hv)]
  have exactCost : x p = c/K := by
    unfold x t
    rw [max_eq_left ((div_le_one kp).mpr (cap p fit)), div_one, one_mul]
  rw [eq, exactCost, mul_sub]
  have gain : 1 < c/K * value a (eval w) := by
    rw [div_mul_eq_mul_div, one_lt_div kp]
    exact high
  have spent : c/K * value a p ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ kp]
    exact mul_le_mul_of_nonneg_left (cap p fit) pos.le
  linarith only [gain, spent]

theorem uniform_of_individual (ok : Panel.Individual W eval D) : Uniform W eval D := by
  obtain ⟨m, c, pos, safe⟩ := necessary ok
  exact ⟨ok.filled, ok.finiteUpside, m, c, pos, fun _ le => depth_of_safe pos (safe _ le)⟩

/-- Bounds on the values of a solvent book carry from one menu
to the next. This admits, in particular, nested menus and menus
whose successive rows are only limits of earlier ones. -/
def Carries (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) :=
  ∀ i ≥ n, ∀ a, Solvent W eval i a → ∀ K : ℚ, 0 < K →
    (∀ r ∈ D i, value a r ≤ K) → ∀ r ∈ D (i+1), value a r ≤ K

theorem shrinks (h : Antitone D) (n) : Carries W eval D n :=
  fun i _ _ _ _ _ bound r hr => bound r (h (Nat.le_succ i) hr)

/-- Independent of which rows the market actually chose, the
book has a cap at every permitted row. At each turn spend half
the remaining gap to the target on the clearing error. -/
theorem defend (carry : Carries W eval D n)
    (clear : ∀ i ≥ n, Clears (D i) id (D i)) (depth : ∀ i ≥ n, Depth (W.atDay i) eval (D i) c)
    (pos : 0 < d) (lt : d < c) (initial : ∀ p ∈ D n, value a p ≤ d) :
    ¬ Wins W eval D n a := by
  intro win
  apply win (fun i b => n ≤ i → ∀ x : ℚ, 0 < x → x < c →
    (∀ r ∈ D i, value b r ≤ x) → False) _ le_rfl d pos lt initial
  rintro i b ⟨L, bid, low, hit⟩ le x xp room limit
  let ε := (c-x)/2
  have ep : 0 < ε := half_pos (sub_pos.mpr room)
  obtain ⟨p, fit, gain⟩ := clear i le L bid ε ep
  have bound r (hr : r ∈ D i) : value (next b p (L p)) r ≤ x + ε := by
    rw [mark_next]
    exact add_le_add (limit r hr) (gain r hr)
  have enough : x + ε < c := by unfold ε; linarith only [room]
  have cost := add_pos xp ep
  rcases hit p fit with ⟨w, hw, high⟩ | later
  · have final := depth i le _ (low p) _ cost bound w hw
    exact (lt_mul_of_one_lt_right (xp.trans room) high).not_ge (final.trans enough.le)
  exact later (le.trans (Nat.le_succ _)) _ cost enough (carry i le _ (low p) _ cost bound)

theorem uniform_suffices (h : Uniform W eval D)
    (carry : Carries W eval D n) (clear : ∀ i ≥ n, Clears (D i) id (D i)) :
    Panel.Joint W eval D := by
  obtain ⟨full, cap, m, c, pos, depth⟩ := h
  have cm : Carries W eval D (max n m) := fun _ le => carry _ ((le_max_left ..).trans le)
  refine joint_iff.mpr ⟨full, cap, max n m, c/2, half_pos pos, ?_⟩
  exact defend cm (fun _ le => clear _ ((le_max_left ..).trans le))
    (fun _ le => depth _ ((le_max_right ..).trans le)) (half_pos pos) (half_lt_self pos)
    (fun _ _ => by simp)

theorem joint_iff_depth (carry : Carries W eval D n)
    (clear : ∀ i ≥ n, Clears (D i) id (D i)) :
    Panel.Joint W eval D ↔ Uniform W eval D :=
  ⟨fun ok => uniform_of_individual ok.individual, fun h => uniform_suffices h carry clear⟩

theorem individual_iff (carry : Carries W eval D n)
    (clear : ∀ i ≥ n, Clears (D i) id (D i)) :
    Panel.Individual W eval D ↔ Panel.Joint W eval D :=
  ⟨fun ok => uniform_suffices (uniform_of_individual ok) carry clear, Panel.Joint.individual⟩

theorem criterion (shrinking : Antitone D) (bounded : ∀ i, Panel.Bounded (D i) id)
    (convex : ∀ i, Mixtures.hull (D i) id ⊆ Game.numeric (D i)) :
    (Panel.Individual W eval D ↔ Uniform W eval D) ∧
    (Panel.Joint W eval D ↔ Uniform W eval D) := by
  have works (ok : Uniform W eval D) : Panel.Joint W eval D :=
    uniform_suffices ok (shrinks shrinking 0) fun i _ =>
      Mixtures.clears (bounded i) (ok.1 i) (convex i)
  exact ⟨⟨uniform_of_individual, fun ok => (works ok).individual⟩,
    ⟨fun ok => uniform_of_individual ok.individual, works⟩⟩

end Coverage

end Announcement

end Rati.LogicalInduction.Compact
