/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementBranchPurchase

/-!
# An exact test based on finite portfolio trees

On each sufficiently late date, suppose the specified bits can
resolve every bid at every positive tolerance. Then individual
answers to static expressions suffice for joint protection.
A failure has a static witness using a finite record per date,
a deadline and a finite list of possible witnesses for each target.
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

namespace Branch

open Game (capital)
open Game.Replay (Request)
open Chain (Screen Screenable Move)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {A B : Set (Φ → ℚ)} {x y : (Φ → ℚ) → ℚ}
  {H₀ : ℕ → Set ((Φ → ℚ) → ℚ)} {L M : Request Φ} {z u : Strategy Φ} {f : Family Φ}

def Test (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) :=
  (∀ i, (D i).Nonempty) ∧ (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
    ∃ i c, 0 < c ∧ ¬ Tree W eval D H₀ i (D i) (c, 0)

def Attack (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) :=
  ∃ q : ExprStrategy Φ ℚ, Stored D H₀ q.toTrader ∧ Risk.Backed W eval q ∧
    Lists W eval D q.toTrader

def Separate (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) :=
  ∀ q : ExprStrategy Φ ℚ, Stored D H₀ q.toTrader → Risk.Backed W eval q →
    ∃ P, Panel.Fits D P ∧ ¬ ExploitsStream W eval P (q.toTrader P)

theorem Attack.reject (h : Attack W eval D H₀) (ok : Separate W eval D H₀) : False := by
  obtain ⟨q, store, low, high⟩ := h
  obtain ⟨P, fit, safe⟩ := ok q store low
  exact safe ⟨⟨1, low P⟩, high.forces.defeats P fit⟩

theorem bank (trees : ∀ c : ℚ, 0 < c → Tree W eval D H₀ i (D i) (c, 0)) :
    ∃ z, Code z ∧ Reads D H₀ i (fun _ => True) z ∧ Delayed i z ∧ Account W eval D i z := by
  let d : ℚ := (i : ℚ) + 1
  have dp : 0 < d := by unfold d; positivity
  let c := blockRisk i / d / 2
  have cp : 0 < c := half_pos (div_pos (blockRisk_pos i) dp)
  have cost : d * (c+c) = blockRisk i := by
    unfold c
    rw [add_halves, mul_div_cancel₀ _ dp.ne']
  obtain ⟨z, code, seen, off, low, N, U, win⟩ :=
    (trees c cp).plan (fun _ _ => by simpa using cp.le) cp
  let y : Strategy Φ := fun P j => d • z P j
  have eq (P t w) : blockRisk i + worldProfit P eval (y P) w t =
      d * (c + capital eval (c, 0) z P t w) := by
    unfold y capital
    rw [worldProfit_smul, value_cash, ← add_assoc, mul_add, cost]
  obtain ⟨F, good, same⟩ := seen.scale d
  refine ⟨y, code.scale d, ⟨F, good, fun P Q hp hq _ _ => same P Q hp hq (hp _) (hq _)⟩,
    fun P t early => ?_, fun P t w hw => ?_, N, U, fun P fit => ?_⟩
  · simp [y, off P t early]
  · rw [eq]
    apply mul_nonneg dp.le
    rcases lt_or_ge t i with early | late
    · rw [capital, Universal.quiet (off P) early, value_cash, add_zero]
      exact add_nonneg cp.le cp.le
    exact neg_le_iff_add_nonneg'.mp (low P t late w hw)
  obtain ⟨t, le, lt, w, mem, hw, high⟩ := win P fit (fit _)
  refine ⟨_, le, lt, _, mem, hw, ?_⟩
  rw [eq]
  exact lt_mul_of_one_lt_right dp (high.trans (lt_add_of_pos_left _ cp))

theorem attack (all : ∀ i, ∀ c : ℚ, 0 < c → Tree W eval D H₀ i (D i) (c, 0)) :
    Attack W eval D H₀ := by
  choose f code seen off good using fun i => bank (all i)
  obtain ⟨q, eq⟩ := (Code.launch code).compile
  obtain ⟨low, high⟩ := pool_lists off good
  refine ⟨q, ?_⟩
  unfold Risk.Backed
  rw [eq]
  exact ⟨Reads.launch seen, low, high⟩

theorem Separate.test (ok : Separate W eval D H₀) (full : ∀ i, (D i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) : Test W eval D H₀ := by
  refine ⟨full, cap, ?_⟩
  by_contra! all
  exact (attack all).reject ok

theorem test_of_individual (ok : Panel.Individual W eval D) : Test W eval D H₀ :=
  Separate.test (fun q _ => ok q) ok.filled ok.finiteUpside

theorem Tree.wait (h : Tree W eval D H₀ m (D m) a) (sol : Solvent W eval n a) (le : n ≤ m) :
    Tree W eval D H₀ n (D n) a := by
  induction le with
  | refl => exact h
  | @step k early ih =>
    exact ih (.buy (sol.later early) ⟨_, .refl, fun _ _ => le_rfl⟩ h)

theorem Resolves.cash (ok : Resolves W eval D H₀ n) (win : Wins W eval D n (d, 0))
    (lt : d < c) : Tree W eval D H₀ n (D n) (c, 0) := by
  simpa only [Prod.mk_add_mk, add_zero, show d+(c-d) = c by ring] using
    ok.tree win (sub_pos.mpr lt)

theorem Test.joint (h : Test W eval D H₀) (ok : Resolves W eval D H₀ n) :
    Panel.Joint W eval D := by
  obtain ⟨full, cap, i, c, pos, stop⟩ := h
  refine joint_iff.mpr ⟨full, cap, max n i, c/2, half_pos pos, fun win => ?_⟩
  exact stop (((ok.later (le_max_left ..)).cash win (half_lt_self pos)).wait
    (fun _ _ => by simpa using pos.le) (le_max_right ..))

theorem criterion (ok : Resolves W eval D H₀ n) :
    (Panel.Individual W eval D ↔ Test W eval D H₀) ∧
    (Panel.Joint W eval D ↔ Test W eval D H₀) :=
  ⟨⟨test_of_individual, fun h => (h.joint ok).individual⟩,
    ⟨fun h => test_of_individual h.individual, fun h => h.joint ok⟩⟩

theorem stored_iff (ok : Resolves W eval D H₀ n) (full : ∀ i, (D i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    (Separate W eval D H₀ ↔ Panel.Joint W eval D) ∧
    (Attack W eval D H₀ ↔ ¬ Panel.Joint W eval D) := by
  refine ⟨⟨fun h => (h.test full cap).joint ok, fun h q _ => h.individual q⟩,
    ⟨fun hit h => hit.reject fun q _ => h.individual q, fun bad => ?_⟩⟩
  exact attack fun i c pos => of_not_not fun safe =>
    bad (Test.joint ⟨full, cap, i, c, pos, safe⟩ ok)

end Branch

end Announcement

end Rati.LogicalInduction.Compact
