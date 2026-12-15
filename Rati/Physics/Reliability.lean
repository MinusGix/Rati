/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.SelfLocation

/-!
# Self-location with an unreliable return wire

The same device can be installed behind three different sensors. The hidden mode
affects only the echo. The socket, payout, and initial reading stay fixed.
-/

namespace Rati.Physics.Reliability

open Embedded SelfLocation

inductive Channel where
  | clean
  | masked
  | inverted
  deriving DecidableEq, Repr

def transmit : Channel → Bool → Bool
  | .clean, y => y
  | .masked, _ => false
  | .inverted, y => !y

def read (c : Channel) : Signal → Signal
  | .echo y => .echo (transmit c y)
  | s => s

def plant (c : Channel) : Plant Socket Signal Command :=
  ⟨read c ∘ sense, advance⟩

theorem clean_eq : plant .clean = socket := by
  unfold plant socket
  congr 1
  funext s
  cases s <;> rfl

theorem masked_eq : plant .masked = covered := rfl

/-- Reset with a chosen baseline while holding the sensor and socket fixed. -/
def probes : Experiment Bool (Channel × Bool) Bool :=
  ⟨fun z (c, h) => transmit c (predict z h)⟩

variable {M : Type} (C : Device M)

/-- The abstract experiment reads exactly the bit that reaches a probing device. -/
theorem probe_record (c : Channel) (z h : Bool) (d : Prize)
    (hp : (C.tick C.initial (.start z d)).1 = .probe) :
    localState (plant c) C (.ready z d h) 1 =
      ((C.tick C.initial (.start z d)).2, .echo (probes.run z (c, h))) := by
  change (_, read c (sense (advance (.ready z d h) (C.tick C.initial (.start z d)).1))) = _
  rw [hp]
  simp only [probes, model_correct]
  rfl

/-- Even adaptive choices of fresh baselines cannot separate an inverted
reading here from an honest reading at the opposite location. -/
theorem inverted_indistinguishable {A : Type} (h : Bool) (t : Experiment.Test Bool Bool A) :
    probes.conduct (.inverted, h) t = probes.conduct (.clean, !h) t := by
  apply probes.conduct_eq
  funext z
  cases h <;> cases z <;> rfl

/-- Possible locations when the baseline is remembered and a probe was sent. -/
def compatible (modes : List Channel) (z y : Bool) : List Bool :=
  [false, true].filter fun h => modes.any fun c => probes.run z (c, h) == y

theorem mem_compatible (modes : List Channel) (z y h : Bool) :
    h ∈ compatible modes z y ↔ ∃ c ∈ modes, probes.run z (c, h) = y := by
  cases h <;> simp [compatible]

theorem masking_evidence (z y : Bool) :
    compatible [.clean, .masked] z y = if y then [!z] else [false, true] := by
  cases z <;> cases y <;> decide

theorem inversion_evidence (z y : Bool) :
    compatible [.clean, .inverted] z y = [false, true] := by
  cases z <;> cases y <;> decide

/-! ## Scoring an installation -/

/-- Move the sensor to the input side of the circuit to reuse the socket bounds. -/
def receive (c : Channel) : Device M :=
  ⟨C.initial, fun m s => C.tick m (read c s)⟩

theorem receive_paid (c : Channel) (d : Prize) (z h : Bool) :
    paid (receive C c) 2 d z h = payout (atTime (plant c) C (.ready z d h) 2).plant := rfl

/-- With a fixed baseline, each possible echo occurs at opposite locations in
the two installations. Their two payments for that echo sum to at most d. -/
theorem paired_bound (d : Prize) (z : Bool)
    (hp : (C.tick C.initial (.start z d)).1 = .probe) :
    pair (receive C .clean) 2 d z + pair (receive C .inverted) 2 d z ≤ 2 * d.val := by
  let reply := fun y => (C.tick (C.tick C.initial (.start z d)).2 (.echo y)).1
  unfold pair
  rw [paid_probe (receive C .clean) d z false hp, paid_probe (receive C .clean) d z true hp,
      paid_probe (receive C .inverted) d z false hp, paid_probe (receive C .inverted) d z true hp]
  change latePay d false (reply z) + latePay d true (reply (!z)) +
    (latePay d false (reply (!z)) + latePay d true (reply (!!z))) ≤ _
  rw [Bool.not_not]
  have h₀ := latePay_sum d (reply z)
  have h₁ := latePay_sum d (reply (!z))
  omega

/-! ## A family of possible sensor laws -/

/-- Channel weights, independent of the uniform baseline and location. -/
structure Law where
  clean : ℚ
  masked : ℚ
  inverted : ℚ
  deriving Repr

structure Allowed (p : ℚ) (w : Law) : Prop where
  clean : 0 ≤ w.clean
  masked : 0 ≤ w.masked
  inverted : 0 ≤ w.inverted
  unit : w.clean + w.masked + w.inverted = 1
  reliable : p ≤ w.clean

def Law.mean (w : Law) (f : Channel → ℚ) : ℚ :=
  w.clean * f .clean + w.masked * f .masked + w.inverted * f .inverted

/-! ## What can a particular reading justify? -/

/-- Likelihood of an echo at a specified location, after probing at baseline z. -/
def likelihood (w : Law) (z h y : Bool) : ℚ :=
  w.mean fun c => if probes.run z (c, h) = y then 1 else 0

/-- Probability that the ordinary decoder is correct given the remembered
baseline and the echo. Equal prior weights on the two locations cancel.
An impossible record has no conditional probability. -/
def conditional (w : Bool → Bool → Law) (z y : Bool) : Option ℚ :=
  let mass := likelihood (w z false) z false y + likelihood (w z true) z true y
  let h := inferLink z y
  if 0 < mass then some (likelihood (w z h) z h y / mass) else none

/-- Specialize to one law shared by all physical contexts. -/
def confidence (w : Law) : Bool → Bool → Option ℚ := conditional fun _ _ => w

theorem confidence_eq {p : ℚ} {w : Law} (hw : Allowed p w) (z y : Bool) :
    confidence w z y =
      if y then
        if 0 < 1 - w.masked then some (w.clean / (1 - w.masked)) else none
      else some ((w.clean + w.masked) / (1 + w.masked)) := by
  have he : likelihood w z false y + likelihood w z true y =
      if y then 1 - w.masked else 1 + w.masked := by
    cases z <;> cases y <;> simp [likelihood, Law.mean, probes, predict, transmit] <;>
      linarith only [hw.unit]
  have hc : likelihood w z (inferLink z y) y =
      if y then w.clean else w.clean + w.masked := by
    cases z <;> cases y <;> simp [likelihood, Law.mean, probes, predict, transmit,
      inferLink, selectBest]
  have hm : 0 < 1 + w.masked := by linarith only [hw.masked]
  unfold confidence conditional
  dsimp only
  rw [he, hc]
  cases y <;> simp [hm]

/-- The exact posterior range for every echo. Every rational in the interval
is attained even by a law that gives no mass to masking. -/
theorem confidence_range {p : ℚ} (hp : 0 ≤ p) (z y : Bool) (q : ℚ) :
    (∃ w, Allowed p w ∧ confidence w z y = some q) ↔ p ≤ q ∧ q ≤ 1 := by
  constructor
  · rintro ⟨w, hw, he⟩
    have hp1 : p ≤ 1 := by linarith only [hw.unit, hw.reliable, hw.masked, hw.inverted]
    rw [confidence_eq hw] at he
    cases y with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he
      have hm : 0 < 1 + w.masked := by linarith only [hw.masked]
      rw [← he, le_div_iff₀ hm, div_le_iff₀ hm]
      constructor <;> linarith only [hw.reliable, hw.unit, hw.masked, hw.inverted,
        mul_le_mul_of_nonneg_right hp1 hw.masked]
    | true =>
      simp only [↓reduceIte] at he
      split at he
      · rename_i hm
        rw [← Option.some.inj he, le_div_iff₀ hm, div_le_iff₀ hm]
        constructor <;> linarith only [hw.unit, hw.reliable, hw.inverted, mul_nonneg hp hw.masked]
      · contradiction
  · rintro ⟨hlo, hhi⟩
    let w : Law := ⟨q, 0, 1 - q⟩
    have hw : Allowed p w := ⟨hp.trans hlo, le_rfl, sub_nonneg.mpr hhi, by simp [w], hlo⟩
    exact ⟨w, hw, by rw [confidence_eq hw]; simp [w]⟩

/-! ## Decisions under sensor uncertainty -/

def score (d : Prize) (c : Channel) : ℚ := (total (receive C c) 2 d : ℚ) / 4

def expected (d : Prize) (w : Law) : ℚ := w.mean (score C d)

/-- A design parameter fixes the threshold before installation. The device
stores only the initial bit and reports a change on the return wire. -/
def robust (p : ℚ) : Device Bool where
  initial := false
  tick m
    | .start z d => (if 2 < p * d.val then .probe else .report false, z)
    | .echo y => (.report (m != y), m)
    | .off => (.report false, m)

theorem fully_trusted : robust 1 = reasoner := by
  rw [← compiled_eq]
  unfold robust compiled
  congr 1
  funext m s
  cases s <;> simp

theorem robust_scores (p : ℚ) (d : Prize) (c : Channel) :
    score (robust p) d c =
      if 2 < p * d.val then
        match c with
        | .clean => (d.val : ℚ)
        | .masked => (d.val : ℚ) / 2
        | .inverted => 0
      else 2 := by
  by_cases hp : 2 < p * d.val <;> cases c <;>
    simp [score, total, pair, paid_two, receive, robust, read, transmit, predict,
      latePay, earned, hp] <;> ring

/-- The one-bit circuit guarantees the larger of a blind guess and the
guaranteed clean contribution of a probe. -/
theorem guarantee {p : ℚ} (d : Prize) {w : Law} (hw : Allowed p w) :
    max 2 (p * d.val) ≤ expected (robust p) d w := by
  have hd : (0 : ℚ) ≤ d.val := Nat.cast_nonneg _
  unfold expected Law.mean
  by_cases hp : 2 < p * d.val
  · simp only [robust_scores, ite_eq_left hp, max_eq_right hp.le]
    linarith [mul_le_mul_of_nonneg_right hw.reliable hd, mul_nonneg hw.masked hd]
  · simp only [robust_scores, ite_eq_right hp, max_eq_left (le_of_not_gt hp)]
    linarith [hw.unit]

/-- A single law for which *every* transition table faces the upper bound.
When p is below one half, a fair mixture erases the information in the echo. -/
def leastFavorable (p : ℚ) : Law :=
  let r := max (1 / 2 : ℚ) p
  ⟨r, 0, 1 - r⟩

theorem allowed_leastFavorable {p : ℚ} (hp : p ≤ 1) : Allowed p (leastFavorable p) := by
  unfold leastFavorable
  constructor <;> dsimp
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_rfl
  · exact sub_nonneg.mpr (max_le (by norm_num) hp)
  · ring
  · exact le_max_right _ _

private theorem pair_ceiling {p : ℚ} (hp : p ≤ 1) (d : Prize) (z : Bool) :
    let r := max (1 / 2 : ℚ) p
    r * (pair (receive C .clean) 2 d z : ℚ) +
      (1 - r) * (pair (receive C .inverted) 2 d z : ℚ) ≤ 2 * max 2 (p * d.val) := by
  let r := max (1 / 2 : ℚ) p
  have hr : 1 / 2 ≤ r := le_max_left _ _
  have hr' : r ≤ 1 := max_le (by norm_num) hp
  cases hs : (C.tick C.initial (.start z d)).1 with
  | report b =>
    rw [report_pair (receive C .clean) d z b hs, report_pair (receive C .inverted) d z b hs]
    push_cast
    linarith only [le_max_left (2 : ℚ) (p * d.val)]
  | probe =>
    have ha : (pair (receive C .clean) 2 d z : ℚ) ≤ 2 * d.val := by
      exact_mod_cast probe_bound (receive C .clean) d z hs
    have hab : (pair (receive C .clean) 2 d z : ℚ) + pair (receive C .inverted) 2 d z ≤
        2 * (d.val : ℚ) := by exact_mod_cast paired_bound C d z hs
    have limit : r * d.val ≤ max 2 (p * d.val) := by
      rcases le_total (1 / 2 : ℚ) p with h | h
      · rw [show r = p from max_eq_right h]
        exact le_max_right _ _
      · rw [show r = 1 / 2 from max_eq_left h]
        have hd : (d.val : ℚ) ≤ 4 := by exact_mod_cast (show d.val ≤ 4 by omega)
        exact le_trans (by linarith only [hd]) (le_max_left _ _)
    -- r a + (1-r) b = (2r-1) a + (1-r) (a+b), with nonnegative coefficients.
    exact le_trans (b := 2 * (r * d.val)) (by
      linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * r - 1 by linarith),
        mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hr')]) (by linarith only [limit])

/-- The same sensor law works for both baselines, including devices that probe
selectively. No bound on the size of the memory is needed. -/
theorem ceiling {p : ℚ} (hp : p ≤ 1) (d : Prize) :
    expected C d (leastFavorable p) ≤ max 2 (p * d.val) := by
  simp only [expected, Law.mean, leastFavorable, score, total, Nat.cast_add, zero_mul, add_zero]
  linarith only [pair_ceiling C hp d false, pair_ceiling C hp d true]

/-- A saddle point. The left inequality compares arbitrary devices under one
law. The right compares all admissible laws for the one-bit device. -/
theorem saddle {p : ℚ} (hp : p ≤ 1) (d : Prize) {w : Law} (hw : Allowed p w) :
    expected C d (leastFavorable p) ≤ expected (robust p) d (leastFavorable p) ∧
    expected (robust p) d (leastFavorable p) = max 2 (p * d.val) ∧
    expected (robust p) d (leastFavorable p) ≤ expected (robust p) d w := by
  have hv := le_antisymm (ceiling (robust p) hp d) (guarantee d (allowed_leastFavorable hp))
  rw [hv]
  exact ⟨ceiling C hp d, rfl, guarantee d hw⟩

end Rati.Physics.Reliability
