/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.PartialUpdate

/-!
# Partial updating with a warning light

An extra wire may flag a faulty return. A warning gives no mode label.
A flagged one must be inverted because masking can only produce zero.
A flagged zero can have either source. Silence gives no assurance.
-/

namespace Rati.Physics.PartialUpdate

open Embedded SelfLocation Reliability Reconsideration

/-- The light can depend on the physical context. It may miss any faults. -/
abbrev Light := Bool → Bool → Channel → Bool

def Sound (L : Light) : Prop := ∀ z h, L z h .clean = false

variable (d : Prize) (s : ℚ)

/-- For a flagged one the reversed report is certain. For a flagged zero
either report can fail. The offer is assumed nonnegative. -/
def warned (y : Bool) : Reply :=
  if y && decide (s ≤ (d.val : ℚ)) then .reverse else .abstain

def branch (P : Policy) (b : Bool) : Policy :=
  ⟨P.start, fun z y => if b then warned d s y else P.reply z y⟩

/-- The warning appears only on the return wire, after the first command. -/
def withLight (c : Channel) (b : Bool) : Plant Socket (Signal × Bool) Command :=
  ⟨fun x => let o := (plant c).sense x
            (o, match o with | .echo _ => b | _ => false), advance⟩

/-- One fixed device. Its writable register still holds just the baseline. -/
def monitor (P : Policy) : Circuit Bool (Signal × Bool) Command where
  initial := false
  tick m input := (circuit (branch d s P input.2)).tick m input.1

def receipt (P : Policy) (c : Channel) (b z h : Bool) : ℚ :=
  let init := Socket.ready z d h
  let out := output (withLight c b) (monitor d s P) init
  (payout (atTime (withLight c b) (monitor d s P) init 2).plant : ℚ) +
    if out 0 = .probe ∧ out 1 = .probe then s else 0

/-- Evaluating the appropriate branch gives the actual physical receipt.
The installed code has no access to the hidden channel or location. -/
theorem receipt_eq (P : Policy) (c : Channel) (b z h : Bool) :
    receipt d s P c b z h = pay d s (branch d s P b) c z h := by
  rw [← Reconsideration.realized]
  let x := Socket.ready z d h
  have first : output (withLight c b) (monitor d s P) x 0 =
      output (plant c) (circuit (branch d s P b)) x 0 := rfl
  have second : output (withLight c b) (monitor d s P) x 1 =
      output (plant c) (circuit (branch d s P b)) x 1 := by
    let next := advance x (P.start z)
    change ((monitor d s P).tick z ((withLight c b).sense next)).1 =
      ((circuit (branch d s P b)).tick z ((plant c).sense next)).1
    unfold next
    cases P.start z <;> rfl
  unfold receipt collected
  dsimp only
  rw [plant_next, plant_next (plant c), plant_next, plant_next (plant c), first, second]
  rfl

/-- The flagged branch earns at least the offer on any fault, even with no
lower bound on how often the light detects a fault. -/
theorem flagged_floor (P : Policy) (c : Channel) (hc : c ≠ .clean) (z h : Bool)
    (hz : P.start z = .probe) :
    s ≤ pay d s (branch d s P true) c z h := by
  cases c with
  | clean => contradiction
  | masked => simp [pay, branch, hz, probes, transmit, warned, late]
  | inverted =>
    by_cases hs : s ≤ (d.val : ℚ) <;> cases z <;> cases h <;>
      simp [pay, branch, hz, probes, transmit, warned, late, hs, predict, inferLink, selectBest]

def monitoredValue (P : Policy) (L : Light) (w : Profile) : ℚ :=
  average fun z h => (w z h).mean fun c => receipt d s P c (L z h c) z h

/-- Ex ante mass of contexts and channel modes that trigger the light. -/
def warningRate (L : Light) (w : Profile) : ℚ :=
  average fun z h => (w z h).mean fun c => if L z h c then 1 else 0

variable {p : ℚ} {L : Light} {w : Profile}

/-- On the report plan each flagged fault contributes at least the offer
in addition to the original target net of its fault charge. -/
private theorem warning_cover (hl : Sound L) (z h : Bool) (c : Channel) :
    let bonus := if max 2 s < p * d.val then s else 0
    (reserve d s (commit d s p) (price d s p)).target z h ≤
      receipt d s (partialPlan d s p) c (L z h c) z h -
        bonus * (if L z h c then 1 else 0) + charge (price d s p) c := by
  rw [receipt_eq]
  cases light : L z h c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
    exact covers d s (commit d s p) (partialPlan d s p) (price d s p)
      (by unfold price; split <;> simp) rfl (update_fits d s p _ _) z h c
  | true =>
    have hc : c ≠ .clean := by rintro rfl; rw [hl z h] at light; contradiction
    have he (k : ℚ) : charge k c = k := by cases c <;> simp_all [charge]
    simp only [↓reduceIte, mul_one, he]
    apply le_trans (min_le_left _ _)
    by_cases hp : max 2 s < p * d.val
    · have hz : (partialPlan d s p).start z = .probe := by
        change (commit d s p).start z = _
        simp [commit, hp, follow]
      have hv := flagged_floor d s _ c hc z h hz
      have ok : inferLink z (predict z h) = h := (inferLink_iff _ _ _).mpr rfl
      rw [ite_eq_left hp, show price d s p = d.val by simp [price, hp]]
      have clean : pay d s (commit d s p) .clean z h = d.val := by
        simp [commit, hp, pay, follow, probes, transmit, late, ok]
      rw [clean]
      linarith only [hv]
    · rw [ite_eq_right hp, show price d s p = 0 by simp [price, hp], sub_zero, add_zero]
      by_cases hs : 2 < s
      · have hz : (partialPlan d s p).start z = .probe := by
          change (commit d s p).start z = _
          simp [commit, hp, safe, hs]
        have clean : pay d s (commit d s p) .clean z h = s := by
          simp [commit, hp, safe, hs, pay, late]
        rw [clean]
        exact flagged_floor d s _ c hc z h hz
      · simp [pay, branch, partialPlan, update, commit, hp, safe, hs]

/-- No independence or minimum detection rate is assumed. When reporting
was worthwhile, each unit of detected fault mass adds s to the bound. -/
theorem warning_bound (hw : Global p w) (hl : Sound L) :
    max (max 2 s) (p * d.val) +
      (if max 2 s < p * d.val then s else 0) * warningRate L w ≤
    monitoredValue d s (partialPlan d s p) L w := by
  let bonus := if max 2 s < p * d.val then s else 0
  let f := fun z h c => receipt d s (partialPlan d s p) c (L z h c) z h
  let g := fun z h c => if L z h c then (1 : ℚ) else 0
  have hv := budget_bound (R := reserve d s (commit d s p) (price d s p)) hw
    (by simp only [reserve, price]; split <;> simp)
    (fun z h c => f z h c - bonus * g z h c) (warning_cover d s hl)
  rw [exact_reserve] at hv
  rw [← le_sub_iff_add_le]
  refine hv.trans (le_of_eq ?_)
  change _ = (average fun z h => (w z h).mean (f z h)) -
    bonus * (average fun z h => (w z h).mean (g z h))
  unfold average Law.mean
  ring

end Rati.Physics.PartialUpdate
