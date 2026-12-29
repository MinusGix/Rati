/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCoverageBounds

/-!
# Capital up to, but excluding, a specified threshold

Assume only that the payoff of each claim has its own bound
from the starting day. Menus may be unbounded, linked, open and
different at different dates. Their numerical closures must be
nested and closed under finite rational mixtures.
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

variable {E : ℕ → Set (Φ → ℚ)}

def Nested (D : ℕ → Set (Φ → ℚ)) (n : ℕ) :=
  (∀ i ≥ n, closure D (i + 1) ⊆ closure D i) ∧ ∀ i ≥ n, Mixes (closure D i)

def Below (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) (c : ℚ) :=
  ∀ d : ℚ, 0 < d → d < c → ¬ Wins W eval D n (d, 0)

theorem Supports.limit (pos : 0 < c) (all : ∀ d, 0 < d → d < c → Supports s eval A d) :
    Supports s eval A c := by
  intro w hw T low ε ep
  let B := (∑ a ∈ T, |value a (eval w)|) + 1
  have bp : 0 < B := by unfold B; positivity
  let δ := min (c/2) ((ε/2) / B)
  have dp : 0 < δ := lt_min (half_pos pos) (div_pos (half_pos ep) bp)
  have le : δ * B ≤ ε/2 := (le_div_iff₀ bp).mp (min_le_right ..)
  have cheap : δ < c := (min_le_left ..).trans_lt (half_lt_self pos)
  obtain ⟨p, fit, test⟩ := all _ (sub_pos.mpr cheap) (sub_lt_self _ dp)
    w hw T low _ (half_pos ep)
  refine ⟨p, fit, fun a ha => ?_⟩
  have bound : value a (eval w) ≤ B :=
    (le_abs_self _).trans ((single_le_sum (fun b _ => abs_nonneg (value b (eval w))) ha).trans
      (le_add_of_nonneg_right zero_le_one))
  linarith only [test a ha, le, mul_le_mul_of_nonneg_left bound dp.le]

theorem Supports.enlarge (h : Supports s eval A c) (sub : A ⊆ B) : Supports s eval B c := by
  intro w hw T low ε ep
  obtain ⟨p, fit, test⟩ := h w hw T low ε ep
  exact ⟨p, sub fit, test⟩

theorem Below.supports (ok : Below W eval D n c) (pos : 0 < c) (le : n ≤ i) :
    Supports (W.atDay i) eval (D i) c :=
  Supports.limit pos fun d dp lt =>
    supports_of_safe dp (fun hit => start_later (ok d dp lt) dp le hit.wins)

theorem small_defense (S : Set Φ) [Finite S] (live : ∀ i, (W.atDay i).Nonempty)
    (bounded : Panel.Bounded (W.atDay n) eval) (nested : Nested D n)
    (support : ∀ i ≥ n, Supports (W.atDay i) eval (D i) c)
    (dp : 0 < d) (lt : d < c) :
    ¬ Wins W (Sublanguage.pay S eval) (Sublanguage.menus S (closure D)) n (d, 0) := by
  apply bounded_defense (c := c) live _ _ _ _ dp lt
  · exact fun j => bounded j.val
  · exact fun i le => Set.image_mono (nested.1 i le)
  · exact fun i le => (nested.2 i le).image S
  · intro i le
    exact ((support i le).enlarge (includes D i)).affine (Sublanguage.affine (Subtype.val : S → Φ))

theorem Below.of_supports (live : ∀ i, (W.atDay i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (bounded : Panel.Bounded (W.atDay n) eval) (nested : Nested D n)
    (support : ∀ i ≥ n, Supports (W.atDay i) eval (D i) c) :
    Below W eval D n c := by
  intro d dp lt win
  have more : d < (d+c)/2 := by linarith only [lt]
  have less : (d+c)/2 < c := by linarith only [lt]
  obtain ⟨k, cert⟩ := finite_cash cap win more
  obtain ⟨F, _, keep⟩ := Sublanguage.finite_certificate (certificate_closure_iff.mpr cert)
  have hit := keep (F : Set Φ) (Set.Subset.refl _)
  rw [Sublanguage.cut_cash] at hit
  exact small_defense (F : Set Φ) live bounded nested support (dp.trans more) less hit.within.wins

theorem below_iff (live : ∀ i, (W.atDay i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (bounded : Panel.Bounded (W.atDay n) eval) (nested : Nested D n) (pos : 0 < c) :
    Below W eval D n c ↔ ∀ i ≥ n, Supports (W.atDay i) eval (D i) c :=
  ⟨fun ok _ le => ok.supports pos le, Below.of_supports live cap bounded nested⟩

theorem horizon_iff (live : ∀ i, (W.atDay i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (bounded : Panel.Bounded (W.atDay n) eval) (nested : Nested D n) (pos : 0 < c) :
    Below W eval D n c ↔
      ∀ i ≥ n, ∀ d : ℚ, 0 < d → d < c → ¬ Within W eval D 1 i (d, 0) :=
  ⟨fun ok _ le d dp lt hit => start_later (ok d dp lt) dp le hit.wins, fun safe =>
    Below.of_supports live cap bounded nested fun i le => Supports.limit pos fun d dp lt =>
      supports_of_safe dp (safe i le d dp lt)⟩

def Test (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  (∀ i, (D i).Nonempty) ∧ (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
    ∃ m c, 0 < c ∧ ∀ i ≥ m, Supports (W.atDay i) eval (D i) c

theorem test_of_one (full : ∀ i, (D i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) (one : OneDay W eval D) :
    Test W eval D := by
  obtain ⟨m, c, pos, safe⟩ := one
  exact ⟨full, cap, m, c, pos, fun _ le => supports_of_safe pos (safe _ le)⟩

theorem test_of_individual (ok : Panel.Individual W eval D) : Test W eval D :=
  test_of_one ok.filled ok.finiteUpside (necessary ok)

theorem Test.joint (h : Test W eval D) (bounded : Panel.Bounded (W.atDay n) eval)
    (nested : Nested D n) : Panel.Joint W eval D := by
  obtain ⟨full, cap, m, c, pos, support⟩ := h
  by_cases live : ∀ i, (W.atDay i).Nonempty
  case neg =>
    have safe := (Panel.stopped (W := W) (eval := eval) (D := D) live).mpr ⟨full, cap⟩
    exact (safe.select (C := ℕ) (V := Bool)).joint
  have sub : W.atDay (max n m) ⊆ W.atDay n := W.anti (le_max_left ..)
  have bound : Panel.Bounded (W.atDay (max n m)) eval := by
    intro j
    obtain ⟨K, hi⟩ := bounded j
    exact ⟨K, fun w hw => hi w (sub hw)⟩
  have tail : Nested D (max n m) :=
    ⟨fun _ le => nested.1 _ ((le_max_left ..).trans le),
      fun _ le => nested.2 _ ((le_max_left ..).trans le)⟩
  have ok := Below.of_supports live cap bound tail
    (fun i le => support i ((le_max_right ..).trans le))
  exact joint_iff.mpr ⟨full, cap, max n m, c/2, half_pos pos,
    ok _ (half_pos pos) (half_lt_self pos)⟩

theorem nested_iff (bounded : Panel.Bounded (W.atDay n) eval) (nested : Nested D n) :
    (Panel.Individual W eval D ↔ Test W eval D) ∧ (Panel.Joint W eval D ↔ Test W eval D) :=
  ⟨⟨test_of_individual, fun ok => (ok.joint bounded nested).individual⟩,
    ⟨fun ok => test_of_individual ok.individual, fun ok => ok.joint bounded nested⟩⟩

theorem today_iff (full : ∀ i, (D i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (bounded : Panel.Bounded (W.atDay n) eval) (nested : Nested D n) :
    (∃ q : ExprStrategy Φ ℚ, Today q.toTrader ∧ Risk.Backed W eval q ∧ Panel.Forces W eval D q) ↔
      ¬ Panel.Joint W eval D := by
  refine ⟨?_, fun bad => attack fun ok => bad ((test_of_one full cap ok).joint bounded nested)⟩
  rintro ⟨_, _, low, high⟩ ok
  exact ok.individual.reject low high

end Coverage

end Announcement

end Rati.LogicalInduction.Compact
