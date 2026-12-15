/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.Reconsideration

/-!
# Keeping a shared fault allowance while revising replies

Charge a common price for each non-clean sensor mode. A table of targets
then separates the reply decisions. Each decision must cover its targets
after adding the charge. At deployment we subtract the charge for the
global fault allowance once. The price is internal bookkeeping.
-/

namespace Rati.Physics.PartialUpdate

open SelfLocation Reliability Reconsideration

/-- A target for every physical context, with a common price for a fault. -/
structure Reserve where
  price : ℚ
  target : Bool → Bool → ℚ

def Reserve.guarantee (R : Reserve) (p : ℚ) : ℚ :=
  average R.target - (1 - p) * R.price

def charge (k : ℚ) : Channel → ℚ
  | .clean => 0
  | .masked | .inverted => k

variable {p : ℚ} {w : Profile} {R : Reserve}

/-- A lower bound valid for any payoff table, including simultaneous updates
to different records. Only the average clean mass is constrained. -/
theorem budget_bound (hw : Global p w) (hk : 0 ≤ R.price)
    (f : Bool → Bool → Channel → ℚ)
    (cover : ∀ z h c, R.target z h ≤ f z h c + charge R.price c) :
    R.guarantee p ≤ average fun z h => (w z h).mean (f z h) := by
  have point (z h : Bool) :
      R.target z h ≤ (w z h).mean (f z h) + (1 - (w z h).clean) * R.price := by
    have v := hw.valid z h
    have he : 1 - (w z h).clean = (w z h).masked + (w z h).inverted := by
      linarith only [v.unit]
    have hc := mul_le_mul_of_nonneg_left (cover z h .clean) v.clean
    have hm := mul_le_mul_of_nonneg_left (cover z h .masked) v.masked
    have hi := mul_le_mul_of_nonneg_left (cover z h .inverted) v.inverted
    simp only [charge] at hc hm hi
    rw [he, Law.mean]
    linarith only [hc, hm, hi, congrArg (· * R.target z h) v.unit]
  have hr := mul_le_mul_of_nonneg_right hw.reliable hk
  unfold average at hr
  unfold Reserve.guarantee average
  linarith only [hr, point false false, point false true, point true false, point true true]

variable (d : Prize) (s : ℚ)

/-- Compile a reference policy. For a probing baseline, each target depends
on the replies to *both* bits, including the bit the circuit did not see. -/
def reserve (P : Policy) (k : ℚ) : Reserve where
  price := k
  target z h := min (pay d s P .clean z h) (pay d s P .inverted z h + k)

/-- A clean return identifies the ordinary location. An inverted one identifies
its opposite. A mask either preserves the clean bit or produces the inverted bit. -/
def Fits (R : Reserve) (z y : Bool) (a : Reply) : Prop :=
  R.target z (inferLink z y) ≤ late d s true a ∧
  R.target z (!inferLink z y) ≤ late d s false a + R.price

instance (R : Reserve) (z y : Bool) (a : Reply) : Decidable (Fits d s R z y a) := by
  unfold Fits
  infer_instance

/-- An unchanged continuation is always available after a probe. -/
theorem original_fits (P : Policy) (k : ℚ) (z y : Bool) (hz : P.start z = .probe) :
    Fits d s (reserve d s P k) z y (P.reply z y) := by
  unfold Fits
  constructor
  · apply le_trans (min_le_left _ _)
    cases z <;> cases y <;> simp [pay, hz, probes, transmit, predict, inferLink, selectBest]
  · apply le_trans (min_le_right _ _)
    cases z <;> cases y <;>
      simp [reserve, pay, hz, probes, transmit, predict, inferLink, selectBest]

/-- A local test needs just two targets, whatever the hidden wiring. -/
theorem fits_covers (hk : 0 ≤ R.price) (z h : Bool) (c : Channel) (a : Reply)
    (ha : Fits d s R z (probes.run z (c, h)) a) :
    let y := probes.run z (c, h)
    R.target z h ≤ late d s (inferLink z y == h) a + charge R.price c := by
  unfold Fits at ha
  cases c <;> cases z <;> cases h <;>
    simp [probes, predict, transmit, inferLink, selectBest, charge] at ha ⊢ <;>
    linarith

theorem covers (P Q : Policy) (k : ℚ) (hk : 0 ≤ k)
    (start : Q.start = P.start)
    (fits : ∀ z, P.start z = .probe → ∀ y, Fits d s (reserve d s P k) z y (Q.reply z y))
    (z h : Bool) (c : Channel) :
    (reserve d s P k).target z h ≤ pay d s Q c z h + charge k c := by
  simp only [pay, start]
  cases hz : P.start z with
  | probe => exact fits_covers d s (R := reserve d s P k) hk z h c _ (fits z hz _)
  | report b =>
    have hc : 0 ≤ charge k c := by cases c <;> simp [charge, hk]
    exact le_trans (min_le_left _ _) (by simp [pay, hz, hc])

/-- Keeping the first command fixed, all reply entries can be revised
independently without losing the certified bound. -/
theorem preserve (P Q : Policy) (k : ℚ) (hk : 0 ≤ k) (hw : Global p w)
    (start : Q.start = P.start)
    (fits : ∀ z, P.start z = .probe → ∀ y, Fits d s (reserve d s P k) z y (Q.reply z y)) :
    (reserve d s P k).guarantee p ≤ value d s Q w :=
  budget_bound hw hk (fun z h c => pay d s Q c z h) (covers d s P Q k hk start fits)

/-! ## Executable revision -/

/-- Compare conditional guarantees only among replies that meet the stored
targets. Keep the original reply on ties. -/
def choose (p : ℚ) (R : Reserve) (z y : Bool) (old : Reply) : Reply :=
  selectBest (localValue d s p) old
    ([Reply.follow, .reverse, .abstain].filter fun a => decide (Fits d s R z y a))

theorem choose_spec (p : ℚ) (z y : Bool) (old : Reply) (ho : Fits d s R z y old) :
    let a := choose d s p R z y old
    Fits d s R z y a ∧
      ∀ b, Fits d s R z y b → localValue d s p b ≤ localValue d s p a := by
  let menu := [Reply.follow, .reverse, .abstain].filter fun a => decide (Fits d s R z y a)
  have mem (b : Reply) : b ∈ old :: menu ↔ Fits d s R z y b := by
    simp only [menu, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨_, h⟩)
      · exact ho
      · exact h
    · intro h
      exact Or.inr ⟨by cases b <;> simp, h⟩
  obtain ⟨hm, hb⟩ := selectBest_spec (localValue d s p) old menu
  exact ⟨(mem _).mp hm, fun b h => hb b ((mem b).mpr h)⟩

def update (p : ℚ) (P : Policy) (k : ℚ) : Policy :=
  ⟨P.start, fun z y => choose d s p (reserve d s P k) z y (P.reply z y)⟩

theorem update_fits (p : ℚ) (P : Policy) (k : ℚ) (z : Bool) (hz : P.start z = .probe)
    (y : Bool) : Fits d s (reserve d s P k) z y ((update d s p P k).reply z y) :=
  (choose_spec d s p z y _ (original_fits d s P k z y hz)).1

theorem update_bound (P : Policy) (k : ℚ) (hk : 0 ≤ k) (hw : Global p w) :
    (reserve d s P k).guarantee p ≤ value d s (update d s p P k) w := by
  exact preserve d s P (update d s p P k) k hk hw rfl (update_fits d s p P k)

/-- A full late prize covers any missed report. The safe policy needs no
allowance because its payment is independent of the sensor. -/
def price (p : ℚ) : ℚ := if max 2 s < p * d.val then d.val else 0

theorem exact_reserve (p : ℚ) :
    (reserve d s (commit d s p) (price d s p)).guarantee p = max (max 2 s) (p * d.val) := by
  unfold commit price
  by_cases hp : max 2 s < p * d.val
  · rw [ite_eq_left hp, ite_eq_left hp, max_eq_right hp.le]
    have ht (z h : Bool) : (reserve d s follow d.val).target z h = (d.val : ℚ) := by
      cases z <;> cases h <;>
        simp [reserve, pay, follow, late, probes, predict, transmit, inferLink, selectBest]
    simp only [Reserve.guarantee, average, ht]
    change _ - (1 - p) * (d.val : ℚ) = _
    ring
  · rw [ite_eq_right hp, ite_eq_right hp, max_eq_left (le_of_not_gt hp)]
    by_cases hs : 2 < s
    · rw [max_eq_right hs.le]
      simp [Reserve.guarantee, average, reserve, pay, safe, hs, late]
      ring
    · rw [max_eq_left (le_of_not_gt hs)]
      norm_num [Reserve.guarantee, average, reserve, pay, safe, hs, earned]

def partialPlan (p : ℚ) : Policy := update d s p (commit d s p) (price d s p)

/-- The updated implementation attains the optimum over all deterministic
tables. The matching upper bound uses a single allowed profile. -/
theorem optimal (hw : Global p w) :
    max (max 2 s) (p * d.val) ≤ value d s (partialPlan d s p) w := by
  rw [← exact_reserve d s p]
  exact update_bound d s _ _ (by unfold price; split <;> simp) hw

/-- The same strict advantage over unrestricted conditional maximin survives
even though the device now evaluates its replies after seeing the echo. -/
theorem beats_replanning (hp : p ≤ 1) (hs : lower p * d.val < s)
    (hbetter : max 2 s < p * d.val) {Q : Policy} (hq : Replans d s p Q) (hw : Global p w) :
    value d s Q w < value d s (partialPlan d s p) w :=
  lt_of_le_of_lt (replan_cap d s hp hs hq hw)
    (lt_of_lt_of_le hbetter ((le_max_right _ _).trans (optimal d s hw)))

end Rati.Physics.PartialUpdate
