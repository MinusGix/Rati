/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementFinite

/-!
# Replacing an infinite choice of continuations by a finite list

Group the nonwinning rows according to their marks in the
test worlds. Keep one actual continuation per occupied cell.
With six units of slack, one can endow each retained branch
with one unit and still certify the switch by finite comparisons.
A unit here can be any positive rational amount.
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

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

variable {T : Finset World} {B : Finset (Gamble Φ ℚ)} {k l : ℕ}
  {X Y : ℕ → Gamble Φ ℚ → Prop}

def Samples (s : Set World) (eval : World → Φ → ℚ) (T : Finset World)
    (F : Finset Φ) (d : ℚ) :=
  ∀ b : Gamble Φ ℚ, b.2.support ⊆ F → b.2 ∈ bounded s eval →
    (∀ w ∈ T, |value b (eval w)| ≤ 1 + 6*d) →
    ∀ w ∈ s, ∃ v ∈ T, |value b (eval w) - value b (eval v)| ≤ d

variable {F : Finset Φ}

theorem Samples.high (test : Samples (W.atDay n) eval T F d)
    (inside : ∀ w ∈ T, w ∈ W.atDay n)
    (cap : FiniteUpside (W.atDay n) eval Set.univ) (pos : 0 < d)
    (sub : a.2.support ⊆ F) (sol : Solvent W eval n a) (win : High W eval n a) :
    Hit eval T d (a + (6*d, 0)) := by
  by_contra miss
  have small (v) (hv : v ∈ T) : value a (eval v) < 1 - 2*d := by
    by_contra! hi
    exact miss ⟨v, hv, by rw [value_add, value_cash]; linarith only [hi]⟩
  have ok (v) (hv : v ∈ T) : |value a (eval v)| ≤ 1 + 6*d := by
    rw [abs_of_nonneg (sol v (inside v hv))]
    linarith only [small v hv, pos]
  obtain ⟨w, hw, gt⟩ := win
  obtain ⟨v, hv, le⟩ := test a sub (bounded_of_solvent cap sol) ok w hw
  linarith only [small v hv, (abs_le.mp le).2, gt, pos]

theorem Samples.fund (test : Samples (W.atDay n) eval T F d)
    (cap : FiniteUpside (W.atDay n) eval Set.univ) (pos : 0 < d)
    (sa : a.2.support ⊆ F) (sb : b.2.support ⊆ F)
    (lo : Solvent W eval n a) (other : Solvent W eval n b) (gate : Gate eval T d a b) :
    ∀ w ∈ W.atDay n, value b (eval w) + d ≤ value a (eval w) := by
  have ok (v) (hv : v ∈ T) : |value (a-b) (eval v)| ≤ 1 + 6*d := by
    rw [differences]
    obtain ⟨low, high⟩ := gate v hv
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have limited : (a - b).2 ∈ bounded (W.atDay n) eval :=
    (bounded _ _).sub_mem (bounded_of_solvent cap lo) (bounded_of_solvent cap other)
  intro w hw
  obtain ⟨v, hv, le⟩ := test (a-b) (supported_sub sa sb) limited ok w hw
  rw [differences, differences] at le
  linarith only [(gate v hv).1, (abs_le.mp le).1, pos]

theorem neighbors (near : ∀ v ∈ T, |value a (eval v) - value b (eval v)| ≤ d) :
    Gate eval T d (a + (6*d, 0)) (b + (d, 0)) := by
  intro w hw
  rw [value_add, value_cash, value_add, value_cash]
  obtain ⟨lo, hi⟩ := abs_le.mp (near w hw)
  constructor <;> linarith only [lo, hi]

theorem compress (cap : FiniteUpside (W.atDay n) eval Set.univ)
    (turn : Turn W eval D X n a) (pos : 0 < d)
    (ready : ∀ b, X (n + 1) b → Y (n + 1) (b + (d, 0))) :
    Node W eval D Y n (a + (6*d, 0)) := by
  classical
  obtain ⟨L, bid, low, hit⟩ := turn
  obtain ⟨F, small⟩ := stock bid a
  obtain ⟨T, inside, ht⟩ := testing (W.atDay n) eval F (by positivity : 0 ≤ 1 + 6*d) pos
  have test : Samples (W.atDay n) eval T F d := ht
  let out p := next a p (L p)
  let A := {p | p ∈ D n ∧ ¬ High W eval n (out p)}
  have limited (w) (hw : w ∈ T) : Limited A (fun p => value (out p) (eval w)) := by
    refine ⟨1, zero_le_one, fun p hp => ?_⟩
    rw [abs_of_nonneg (low p w (inside w hw))]
    exact le_of_not_gt fun gt => hp.2 ⟨w, inside w hw, gt⟩
  obtain ⟨S, good, cover⟩ := representatives A (fun w p => value (out p) (eval w)) T limited pos
  let branch p := out p + (d, 0)
  have up : 0 ≤ 6*d := by positivity
  refine ⟨L, T, d, S.image branch, bid, ?_, inside, pos, ?_, ?_, ?_⟩
  · intro p
    rw [next_cash]
    exact reserve (low p) up
  · intro b hb
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
    exact ready _ ((hit r (good r hr).1).resolve_left (good r hr).2)
  · intro p b hb
    obtain ⟨r, _, rfl⟩ := mem_image.mp hb
    rw [next_cash]
    exact test.fund cap pos (small p _) (small r _) (reserve (low p) up)
      (reserve (low r) pos.le)
  intro p hp
  rw [next_cash]
  by_cases done : High W eval n (out p)
  · have sub : (out p).2.support ⊆ F := by
      simpa only [Prod.snd_add, add_zero] using small p 0
    exact .inl (test.high inside cap pos sub (low p) done)
  obtain ⟨r, hr, near⟩ := cover p ⟨hp, done⟩
  exact .inr ⟨branch r, mem_image_of_mem _ hr, neighbors near⟩

theorem Node.bound (h : Node W eval D
    (fun i b => ∃ l, Certificate W eval D l i b) n a) :
    ∃ k, Certificate W eval D k n a := by
  classical
  obtain ⟨L, T, d, B, bid, low, live, pos, ready, fund, hit⟩ := h
  choose! depth works using ready
  refine ⟨B.sup depth + 1, ?_⟩
  rw [Certificate]
  exact ⟨L, T, d, B, bid, low, live, pos, fun b hb =>
    (works b hb).later (le_sup hb), fund, hit⟩

theorem Wins.finite (win : Wins W eval D n a)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) (pos : 0 < ε) :
    ∃ k, Certificate W eval D k n (a + (ε, 0)) := by
  apply win (fun i b => ∀ d : ℚ, 0 < d → ∃ k, Certificate W eval D k i (b + (d, 0)))
    _ ε pos
  intro i b turn t tp
  have hp : 0 < t / 6 := by positivity
  have node := compress (Y := fun j c => ∃ k, Certificate W eval D k j c)
    (cap i) turn hp (fun _ h => h _ hp)
  rw [show 6 * (t/6) = t by ring] at node
  exact node.bound

theorem finite_cash (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (win : Wins W eval D n (c, 0)) (le : c < d) :
    ∃ k, Certificate W eval D k n (d, 0) := by
  simpa only [Prod.mk_add_mk, add_sub_cancel, add_sub_cancel_left, add_zero] using
    win.finite cap (sub_pos.mpr le)

theorem viable_iff_certificate :
    Viable W eval D ↔ (∀ n, (D n).Nonempty) ∧
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
      ∃ n c, 0 < c ∧ ∀ k, ¬ Certificate W eval D k n (c, 0) := by
  constructor
  · rintro ⟨full, cap, n, c, pos, no⟩
    exact ⟨full, cap, n, c, pos, fun _ hit => no hit.within.wins⟩
  rintro ⟨full, cap, n, c, pos, no⟩
  refine ⟨full, cap, n, c/2, half_pos pos, fun win => ?_⟩
  obtain ⟨k, hit⟩ := finite_cash cap win (half_lt_self pos)
  exact no k hit

theorem viable_iff_finite :
    Viable W eval D ↔ (∀ n, (D n).Nonempty) ∧
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
      ∃ n c, 0 < c ∧ ∀ k, ¬ Within W eval D k n (c, 0) := by
  constructor
  · rintro ⟨full, cap, n, c, pos, no⟩
    exact ⟨full, cap, n, c, pos, fun _ hit => no hit.wins⟩
  rintro ⟨full, cap, n, c, pos, no⟩
  exact viable_iff_certificate.mpr ⟨full, cap, n, c, pos, fun _ hit => no _ hit.within⟩

end Announcement

end Rati.LogicalInduction.Compact
