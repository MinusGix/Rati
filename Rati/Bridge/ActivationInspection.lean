/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Activation

/-!
# Buying a binary inspection before activation

A deterministic policy sees the cheap signal `j`, then chooses whether to
inspect. Only inspection reveals the bit. The policy must implement its
trigger on both possible replies, even if the trace happens to show just
one. It has no other information about this request.

The price `d j` totals the cost of inspecting every occurrence of `j`.
It can include frequency and probability weights. The original setup
fees are still paid once per activated block. Each cheap signal adds one
virtual block to the ordinary activation problem.
-/

namespace Rati.Bridge.ActivationInspection

open Finset Activation

variable {B J : Type} [DecidableEq J]

/-- A trigger needs the bit exactly where its two decisions differ. -/
def requests (T : Finset (J × Bool)) (j : J) : Bool :=
  decide ((j, false) ∈ T) != decide ((j, true) ∈ T)

/-- Inspection schedule `q` is chosen before the reply. The final decision
sees `none` if the inspector was skipped. -/
def Implements (T : Finset (J × Bool)) (q : J → Bool) : Prop :=
  ∃ act : J → Option Bool → Bool, ∀ j b,
    act j (if q j then some b else none) = decide ((j, b) ∈ T)

/-- Every split must be inspected, and these inspections suffice. -/
theorem implements_iff (T : Finset (J × Bool)) (q : J → Bool) :
    Implements T q ↔ ∀ j, requests T j = true → q j = true := by
  constructor
  · rintro ⟨act, ok⟩ j split
    by_contra skip
    have eq : decide ((j, false) ∈ T) = decide ((j, true) ∈ T) := by
      rw [← ok, ← ok, ite_eq_right skip, ite_eq_right skip]
    simp [requests, eq] at split
  · intro covers
    refine ⟨fun j reply => decide ((j, reply.getD false) ∈ T), fun j b => ?_⟩
    by_cases h : q j = true
    · simp [h]
    · have same := mt (covers j) h
      simp [requests] at same
      cases b <;> simp [h, same]

theorem implements_requests (T : Finset (J × Bool)) : Implements T (requests T) :=
  (implements_iff T _).mpr fun _ h => h

/-- If the trigger grows with proof credit, the prices requiring a given
inspection form an interval. The need to inspect may eventually disappear
when both answers warrant the purchase. -/
theorem requests_interval {T U V : Finset (J × Bool)} {j : J}
    (tu : T ⊆ U) (uv : U ⊆ V) (lo : requests T j = true) (hi : requests V j = true) :
    requests U j = true := by
  have f := @tu (j, false)
  have g := @tu (j, true)
  have h := @uv (j, false)
  have i := @uv (j, true)
  simp only [requests, bne_iff_ne] at lo hi ⊢
  grind

variable [Fintype J] [Fintype B] (seen : B → Finset (J × Bool))
    (p : J × Bool → ℚ) (cost : B → ℚ) (d : J → ℚ)

def expense (q : J → Bool) := ∑ j, if q j then d j else 0

def value (T : Finset (J × Bool)) := net seen p cost T - expense d (requests T)

/-- The canonical implementation attains the trigger's best possible value. -/
theorem implementation_le (hd : ∀ j, 0 ≤ d j) (T : Finset (J × Bool)) (q : J → Bool)
    (ok : Implements T q) : net seen p cost T - expense d q ≤ value seen p cost d T := by
  apply sub_le_sub_left
  apply sum_le_sum
  intro j _
  by_cases h : requests T j = true
  · simp [h, (implements_iff T q).mp ok j h]
  · rw [ite_eq_right h]
    split
    · exact hd j
    · exact le_rfl

/-- Keep each original block and add one two-signal block per cheap bin. -/
def augmentedSeen : B ⊕ J → Finset (J × Bool)
  | .inl b => seen b
  | .inr j => {(j, false), (j, true)}

def augmentedGross (s : J × Bool) := p s + d s.1

def augmentedCost : B ⊕ J → ℚ
  | .inl b => cost b
  | .inr j => 2 * d j

omit [Fintype J] [Fintype B] in
private theorem virtual_fee (T : Finset (J × Bool)) (j : J) :
    (if ∃ s ∈ T, s ∈ augmentedSeen seen (.inr j) then augmentedCost cost d (.inr j) else 0) =
    ((if (j, true) ∈ T then d j else 0) + (if (j, false) ∈ T then d j else 0)) +
      (if requests T j then d j else 0) := by
  have hit : (∃ s ∈ T, s ∈ augmentedSeen seen (.inr j)) ↔
      (j, false) ∈ T ∨ (j, true) ∈ T := by
    simp only [augmentedSeen, mem_insert, mem_singleton]
    grind
  rw [if_congr hit rfl rfl]
  by_cases f : (j, false) ∈ T <;> by_cases t : (j, true) ∈ T <;>
    simp [f, t, requests, augmentedCost, two_mul]

/-- Both selections recover the whole virtual fee, one selection recovers
half, and neither selection activates that block. The identity holds even
with signed prices. -/
theorem net_eq_value (T : Finset (J × Bool)) :
    net (augmentedSeen seen) (augmentedGross p d) (augmentedCost cost d) T =
      value seen p cost d T := by
  have extra : ∑ s ∈ T, d s.1 =
      ∑ j, ((if (j, true) ∈ T then d j else 0) + (if (j, false) ∈ T then d j else 0)) := by
    have eq : univ.filter (fun s => s ∈ T) = T := by ext; simp
    conv_lhs => rw [← eq, sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
  have fees : ∑ b ∈ active (augmentedSeen seen) T, augmentedCost cost d b =
      (∑ b ∈ active seen T, cost b) + ((∑ s ∈ T, d s.1) + expense d (requests T)) := by
    rw [active, active, sum_filter, sum_filter, Fintype.sum_sum_type, extra, expense,
      ← sum_add_distrib]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => virtual_fee seen cost d T j)
  unfold value net augmentedGross
  rw [sum_add_distrib, fees]
  ring

/-- The usual fractional certificate on augmented blocks can be checked
without enumerating triggers or inspection schedules. -/
def check (T : Finset (J × Bool)) (x : B ⊕ J → J × Bool → ℚ) :=
  Activation.check (augmentedSeen seen) (augmentedGross p d) (augmentedCost cost d) T x

theorem check_sound (T : Finset (J × Bool)) (x : B ⊕ J → J × Bool → ℚ)
    (ok : check seen p cost d T x = true) :
    ∀ U, value seen p cost d U ≤ value seen p cost d T := by
  intro U
  rw [← net_eq_value, ← net_eq_value]
  exact Activation.check_sound _ _ _ T x ok U

theorem optimal_iff (hc : ∀ b, 0 ≤ cost b) (hd : ∀ j, 0 ≤ d j) (T : Finset (J × Bool)) :
    (∀ U, value seen p cost d U ≤ value seen p cost d T) ↔
      ∃ x, check seen p cost d T x = true := by
  constructor
  · intro best
    apply Activation.check_complete
    · rintro (b | j)
      · exact hc b
      · exact mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) (hd j)
    · intro U
      rw [net_eq_value, net_eq_value]
      exact best U
  · rintro ⟨x, ok⟩
    exact check_sound seen p cost d T x ok

/-- Optimality holds against every implementable inspection schedule,
including schedules that call the inspector on additional cheap signals. -/
theorem optimal_implementations_iff (hc : ∀ b, 0 ≤ cost b) (hd : ∀ j, 0 ≤ d j)
    (T : Finset (J × Bool)) :
    (∀ U q, Implements U q → net seen p cost U - expense d q ≤ value seen p cost d T) ↔
      ∃ x, check seen p cost d T x = true := by
  rw [← optimal_iff seen p cost d hc hd T]
  exact ⟨fun best U => best U _ (implements_requests U),
    fun best U q ok => (implementation_le seen p cost d hd U q ok).trans (best U)⟩

/-- Forget the inspection replies while retaining the original blocks. -/
def cheapSeen (b : B) := (seen b).image Prod.fst

def cheapGross (j : J) := p (j, false) + p (j, true)

def unsplit (U : Finset J) := U ×ˢ (univ : Finset Bool)

/-- Every cheap-only trigger is available at exactly its old value. -/
theorem value_unsplit (U : Finset J) :
    value seen p cost d (unsplit U) = net (cheapSeen seen) (cheapGross p) cost U := by
  have setup : active seen (unsplit U) = active (cheapSeen seen) U := by
    ext b
    simp only [mem_active, unsplit, mem_product, mem_univ, and_true, cheapSeen, mem_image]
    constructor
    · rintro ⟨s, hs, hit⟩
      exact ⟨s.1, hs, s, hit, rfl⟩
    · rintro ⟨_, hs, s, hit, rfl⟩
      exact ⟨s, hs, hit⟩
  have free : expense d (requests (unsplit U)) = 0 := by
    simp [expense, requests, unsplit]
  rw [value, free, sub_zero, net, setup, net, unsplit, sum_product]
  simp only [Fintype.sum_bool, cheapGross, add_comm]

/-- An optimum with optional inspection dominates every cheap-only rule,
even when every inspection is prohibitively expensive. -/
theorem cheap_le (T : Finset (J × Bool))
    (best : ∀ V, value seen p cost d V ≤ value seen p cost d T) (U : Finset J) :
    net (cheapSeen seen) (cheapGross p) cost U ≤ value seen p cost d T := by
  rw [← value_unsplit seen p cost d U]
  exact best _

end Rati.Bridge.ActivationInspection
