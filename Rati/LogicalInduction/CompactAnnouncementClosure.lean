/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementEnvelope
import Rati.LogicalInduction.CompactGameNeighborhood

/-!
# Which limits preserve protection?

Adjoin all rational rows whose prices can be approximated on
every finite set. This preserves each finite certificate, the
existence of a defense and the separate and joint answers. It
can change whether a particular critical stake is defensible.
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

variable {A H₀ : Set (Φ → ℚ)} {E G : ℕ → Set (Φ → ℚ)}

open Filter
open Game (Approaches numeric)

variable {v : Ultrafilter (Φ → ℚ)}

def Tracks (v : Ultrafilter (Φ → ℚ)) (p : Φ → ℚ) (x : (Φ → ℚ) → ℚ) :=
  ∀ d : ℚ, 0 < d → ∀ᶠ r in v, |x p - x r| ≤ d

theorem Tracks.mul (l : Tracks v p x) (h : Tracks v p y) :
    Tracks v p (fun r => x r * y r) := by
  intro t pos
  let M := |x p| + |y p| + 1
  have mp : 0 < M := by unfold M; positivity
  let δ := min 1 (t / M)
  have dp : 0 < δ := by unfold δ; positivity
  have small := (le_div_iff₀ mp).mp (min_le_right 1 (t / M))
  refine ((l δ dp).and (h δ dp)).mono fun r pair => ?_
  have cap : |x r| ≤ |x p| + 1 := by
    rw [abs_le]
    obtain ⟨lo, hi⟩ := abs_le.mp (pair.1.trans (min_le_left ..))
    exact ⟨by linarith only [hi, neg_le_abs (x p)], by linarith only [lo, le_abs_self (x p)]⟩
  change |x p * y p - x r * y r| ≤ t
  rw [show x p * y p - x r * y r = (x p - x r) * y p + x r * (y p - y r) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right pair.1 (abs_nonneg _))
    (mul_le_mul cap pair.2 (abs_nonneg _) (by positivity))).trans
  change δ * M ≤ t at small
  unfold M at small
  linarith only [small]

theorem Scalar.tracks (h : Scalar Φ x) (lim : Approaches v p) : Tracks v p x := by
  induction h with
  | const c =>
    intro d pos
    exact Eventually.of_forall fun _ => by simpa using pos.le
  | price j =>
    intro d pos
    simpa only [Universal.value_single, one_mul] using lim.affine (Finsupp.single j 1) pos
  | add _ _ l r =>
    intro d pos
    refine ((l _ (half_pos pos)).and (r _ (half_pos pos))).mono fun q near => ?_
    dsimp only
    rw [add_sub_add_comm]
    exact (abs_add_le ..).trans ((add_le_add near.1 near.2).trans_eq (add_halves d))
  | mul _ _ l r => exact l.mul r
  | max _ _ l r =>
    intro d pos
    exact ((l d pos).and (r d pos)).mono fun _ h =>
      (Existence.abs_max_sub_max_le ..).trans (max_le h.1 h.2)
  | safeInv _ l =>
    intro d pos
    exact (l d pos).mono fun _ h => (Existence.abs_safeInv_sub_le ..).trans h

theorem Constraint.closed (test : Constraint A) (sub : H₀ ⊆ A) : numeric H₀ ⊆ A := by
  intro p mem
  obtain ⟨x, ok, spec⟩ := test
  rw [spec]
  by_contra! gt
  obtain ⟨u, lim, fit⟩ := Game.Reports.price_filter mem
  obtain ⟨r, near, hr⟩ := ((ok.tracks lim _ (half_pos gt)).and fit).exists
  linarith only [gt, (abs_le.mp near).2, (spec r).mp (sub hr)]

def closure (D : ℕ → Set (Φ → ℚ)) (i : ℕ) := numeric (D i)

theorem includes (D : ℕ → Set (Φ → ℚ)) (i) : D i ⊆ closure D i :=
  fun p hp _ _ pos => ⟨p, hp, fun _ _ => by simpa using pos.le⟩

theorem Envelope.closed (ok : Envelope D E) (i) : closure D i ⊆ E i :=
  (ok.2 i).closed (ok.1 i)

theorem certificate_closure_iff :
    Certificate W eval (closure D) k n a ↔ Certificate W eval D k n a := by
  refine ⟨fun h => h.restrict fun i _ _ => includes D i, fun h => ?_⟩
  obtain ⟨E, ok, hit⟩ := h.enlarge
  exact hit.restrict fun i _ _ => ok.closed i

theorem joint_closure_iff :
    Panel.Joint W eval (closure D) ↔ Panel.Joint W eval D := by
  refine ⟨fun h => envelopes_iff.mpr fun E ok => joint_mono h ok.closed,
    fun h => joint_mono h (includes D)⟩

theorem viable_closure_iff : Viable W eval (closure D) ↔ Viable W eval D := by
  rw [← joint_iff, ← joint_iff, joint_closure_iff]

end Announcement

end Rati.LogicalInduction.Compact
