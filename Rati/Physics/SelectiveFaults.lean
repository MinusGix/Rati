/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.Reliability

/-!
# Selective sensor faults

Allow a distinct channel law in each of the four equally weighted contexts.
Keep only a global lower bound on clean mass. This preserves the value of
committing to a circuit but can destroy its conditional guarantees.
-/

namespace Rati.Physics.Reliability

open SelfLocation

abbrev Profile := Bool → Bool → Law

def average (f : Bool → Bool → ℚ) : ℚ :=
  (f false false + f false true + f true false + f true true) / 4

structure Global (p : ℚ) (w : Profile) : Prop where
  valid : ∀ z h, Allowed 0 (w z h)
  reliable : p ≤ average fun z h => (w z h).clean

variable {M : Type} (C : Device M) {p : ℚ} {w : Profile}

def reward (d : Prize) (z h : Bool) (v : Law) : ℚ :=
  v.mean fun c => (paid (receive C c) 2 d z h : ℚ)

def overall (d : Prize) (w : Profile) : ℚ :=
  average fun z h => reward C d z h (w z h)

theorem constant_global {v : Law} (hv : Allowed p v) : Global p (fun _ _ => v) := by
  constructor
  · exact fun _ _ => { hv with reliable := hv.clean }
  · unfold average
    linarith only [hv.reliable]

theorem constant_overall (v : Law) (d : Prize) :
    overall C d (fun _ _ => v) = expected C d v := by
  simp only [overall, reward, average, expected, Law.mean, score, total, pair, Nat.cast_add]
  ring

private theorem probe_floor (d : Prize) (hp : 2 < p * d.val)
    (z h : Bool) {v : Law} (hv : Allowed 0 v) :
    v.clean * d.val ≤ reward (robust p) d z h v := by
  have clean : paid (receive (robust p) .clean) 2 d z h = d.val := by
    cases z <;> cases h <;>
      simp [paid_two, receive, robust, read, predict, transmit, latePay, earned, hp]
  simp only [reward, Law.mean, clean]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hv.masked (Nat.cast_nonneg _)))
    (le_add_of_nonneg_right (mul_nonneg hv.inverted (Nat.cast_nonneg _)))

theorem global_guarantee (d : Prize) (hw : Global p w) :
    max 2 (p * d.val) ≤ overall (robust p) d w := by
  unfold overall average
  by_cases hp : 2 < p * d.val
  · rw [max_eq_right hp.le]
    have hr := mul_le_mul_of_nonneg_right hw.reliable (Nat.cast_nonneg (α := ℚ) d.val)
    unfold average at hr
    have bound := fun z h => probe_floor d hp z h (hw.valid z h)
    linarith only [hr, bound false false, bound false true, bound true false, bound true true]
  · have immediate (z h : Bool) :
        reward (robust p) d z h (w z h) = (earned false h 4 : ℚ) := by
      simp only [reward, Law.mean, paid_two, receive, robust, read, ite_eq_right hp]
      rw [← add_mul, ← add_mul, (hw.valid z h).unit, one_mul]
    rw [max_eq_left (le_of_not_gt hp)]
    norm_num [immediate, earned]

/-- One common profile caps all devices at exactly the guarantee that the
one-bit circuit can still achieve across the enlarged family. -/
theorem global_optimal (hp : p ≤ 1) (d : Prize) :
    ∃ v, Global p v ∧
      (∀ {N : Type} (D : Device N), overall D d v ≤ max 2 (p * d.val)) ∧
      ∀ u, Global p u → max 2 (p * d.val) ≤ overall (robust p) d u := by
  refine ⟨_, constant_global (allowed_leastFavorable hp), ?_, fun _ => global_guarantee d⟩
  intro N D
  rw [constant_overall]
  exact ceiling D hp d

/-! ## The sharp conditional bound -/

private theorem clean_le_one {v : Law} (hv : Allowed 0 v) : v.clean ≤ 1 := by
  linarith only [hv.unit, hv.masked, hv.inverted]

private theorem budget (hw : Global p w) (z h : Bool) :
    4 * p - 2 ≤ (w z h).clean + (w z (!h)).clean := by
  have hr := hw.reliable
  unfold average at hr
  have hu := fun a b => clean_le_one (hw.valid a b)
  cases z <;> cases h <;> simp only [Bool.not_true, Bool.not_false] <;>
    linarith only [hr, hu false false, hu false true, hu true false, hu true true]

private theorem likelihood_bounds {v : Law} (hv : Allowed 0 v) (z y : Bool) :
    let h := inferLink z y
    (v.clean ≤ likelihood v z h y ∧ likelihood v z h y ≤ 1) ∧
      likelihood v z (!h) y ≤ 1 - v.clean := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> cases z <;> cases y <;>
    simp [likelihood, Law.mean, probes, transmit, predict, inferLink, selectBest] <;>
    linarith only [hv.unit, hv.masked, hv.inverted]

private theorem conditional_eq (w : Profile) (z y : Bool) :
    let h := inferLink z y
    let a := likelihood (w z h) z h y
    let b := likelihood (w z (!h)) z (!h) y
    conditional w z y = if 0 < a + b then some (a / (a + b)) else none := by
  unfold conditional
  dsimp only
  cases inferLink z y with
  | false => rfl
  | true => simp only [Bool.not_true, add_comm]

/-- At or above three quarters clean mass, concentrating every fault on a
single context gives the worst possible posterior. -/
theorem conditional_floor (hw : Global p w) (hp : 3 / 4 ≤ p) (hp' : p ≤ 1)
    (z y : Bool) {q : ℚ} (hq : conditional w z y = some q) :
    1 / (5 - 4 * p) ≤ q := by
  let h := inferLink z y
  have ha := (likelihood_bounds (hw.valid z h) z y).1
  have hb := (likelihood_bounds (hw.valid z (!h)) z y).2
  rw [conditional_eq] at hq
  split at hq
  · rename_i hm
    rw [← Option.some.inj hq, div_le_div_iff₀ (by linarith only [hp']) hm]
    have hh := mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ 4 * p - 3 by linarith only [hp])
    linarith only [ha.1, hb, budget hw z h, hh]
  · contradiction

/-- At one baseline, keep the ordinary decoder's location clean with probability
a and invert the other location with probability b. All other runs are clean. -/
def targeted (z y : Bool) (a b : ℚ) : Profile := fun x h =>
  if x = z then
    if h = inferLink z y then ⟨a, 0, 1 - a⟩ else ⟨1 - b, 0, b⟩
  else ⟨1, 0, 0⟩

private theorem targeted_global (z y : Bool) {a b : ℚ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hr : 4 * p ≤ 3 + a - b) : Global p (targeted z y a b) := by
  constructor
  · intro x h
    unfold targeted
    split_ifs <;> constructor <;> dsimp <;> linarith
  · unfold average targeted
    cases z <;> cases inferLink _ y <;> simp <;> linarith

theorem targeted_confidence (z y : Bool) (a b : ℚ) :
    conditional (targeted z y a b) z y =
      if 0 < a + b then some (a / (a + b)) else none := by
  rw [conditional_eq]
  cases z <;> cases y <;>
    simp [targeted, likelihood, Law.mean, probes, predict, transmit, inferLink, selectBest]

theorem floor_attained (hp : 3 / 4 ≤ p) (hp' : p ≤ 1) (z y : Bool) :
    ∃ v, Global p v ∧ conditional v z y = some (1 / (5 - 4 * p)) := by
  refine ⟨targeted z y 1 (4 - 4 * p), targeted_global z y (by norm_num) le_rfl
    (by linarith) (by linarith) (by linarith), ?_⟩
  rw [targeted_confidence, ite_eq_left (by linarith), show 1 + (4 - 4 * p) = 5 - 4 * p by ring]

/-- Below three quarters, erase all correct occurrences of the selected
record. A positive mass of false occurrences can still be manufactured. -/
theorem zero_attained (hp : p < 3 / 4) (z y : Bool) :
    ∃ v, Global p v ∧ conditional v z y = some 0 := by
  let b := min 1 (3 - 4 * p)
  have hb : 0 < b := lt_min (by norm_num) (by linarith)
  have hr : b ≤ 3 - 4 * p := min_le_right _ _
  refine ⟨targeted z y 0 b, targeted_global z y le_rfl (by norm_num) hb.le
    (min_le_left _ _) (by linarith), ?_⟩
  simp [targeted_confidence, hb]

/-- Exact minimum over the laws that actually produce the specified record. -/
theorem sharp_lower (hp : p ≤ 1) (z y : Bool) :
    IsLeast {q | ∃ v, Global p v ∧ conditional v z y = some q}
      (if p < 3 / 4 then 0 else 1 / (5 - 4 * p)) := by
  split
  · rename_i hlo
    refine ⟨zero_attained hlo z y, ?_⟩
    rintro q ⟨v, hv, hq⟩
    rw [conditional_eq] at hq
    split at hq
    · rename_i hm
      have valid := hv.valid z (inferLink z y)
      rw [← Option.some.inj hq]
      exact div_nonneg (valid.clean.trans (likelihood_bounds valid z y).1.1) hm.le
    · contradiction
  · rename_i hhi
    refine ⟨floor_attained (le_of_not_gt hhi) hp z y, ?_⟩
    rintro q ⟨v, hv, hq⟩
    exact conditional_floor hv (le_of_not_gt hhi) hp z y hq

end Rati.Physics.Reliability
