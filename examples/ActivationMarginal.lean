import Rati.Bridge.ActivationMarginal

/-!
# One observed pair price resolves a purchase

The data are raw heartbeats from the pilot, rebuilt by `activation_overlap.py`.
Work within the blocks where the helper is a biconditional. Keep the
gross gains fixed. Signals 7 and 15 are already selected. Should we also
activate 6? We vary fee weights, without claiming that the modified table
comes from an actual Lean run.
-/

open Finset Rati.Bridge.Activation Rati.Bridge.ActivationMarginal

namespace ActivationMarginalExamples

structure Inputs where
  gain : ℚ
  solo : ℚ
  left : ℚ
  right : ℚ
  total : ℚ
  both : ℚ
  leftOnly : ℚ
  rightOnly : ℚ
  neither : ℚ
  together : ℚ
  move : ℚ

def pilot : Inputs := ⟨944479, 2172918, 1830735, 1582733, 3184465, 988465,
  663033, 399035, 759462, 167949, 200000⟩

def cutoff := pilot.gain + pilot.left + pilot.right - pilot.total

theorem cutoff_eq : cutoff = 1173482 := by decide +kernel

variable {B : Type} [Fintype B] (seen : B → Finset ℕ)
  (p : ℕ → ℚ) (c : B → ℚ)

/-- Allows arbitrary higher-order co-occurrences consistent with the inputs. -/
theorem strict_iff (hc : ∀ b, 0 ≤ c b) (a : fee seen c {6} = pilot.solo)
    (g : p 6 = pilot.gain) (total : ∑ b, c b = pilot.total)
    (l : fee seen c {7} = pilot.left) (r : fee seen c {15} = pilot.right) :
    (∀ w, Share c (fee seen c {6}) w →
      net (splitSeen seen 6) p (splitFee c w) {7, 15} <
      net (splitSeen seen 6) p (splitFee c w) {6, 7, 15}) ↔
    (∑ b with 7 ∈ seen b ∧ 15 ∈ seen b, c b) < cutoff := by
  rw [robust_iff seen p c hc {7,15} 6 (by decide), pair seen c 7 15, g, a, l, r, total]
  have solo : ¬pilot.solo < pilot.gain := by decide +kernel
  rw [min_lt_iff, or_iff_right solo]
  unfold cutoff
  constructor <;> intro <;> linarith

def worst (joint : ℚ) :=
  pilot.gain - min pilot.solo (pilot.total - (pilot.left + pilot.right - joint))

theorem margins :
    worst pilot.both = 185017 ∧ worst (pilot.both + pilot.move) = -14983 := by
  decide +kernel

/-- The four affected masks all contain 6 and 14. -/
def masks : Bool × Bool → Finset ℕ
  | (true, false) => {6,7,14}
  | (false, true) => {6,14,15}
  | (false, false) => {6,14}
  | (true, true) => {6,7,14,15}

def mass (d : ℚ) : Bool × Bool → ℚ
  | (true, false) => pilot.leftOnly - d
  | (false, true) => pilot.rightOnly - d
  | (false, false) => pilot.neither + d
  | (true, true) => pilot.together + d

theorem legal : (∀ i, 0 < mass 0 i ∧ 0 < mass pilot.move i) ∧
    (∑ i, mass 0 i) = ∑ i, mass pilot.move i := by decide +kernel

/-- All other fees are unchanged. This is the *entire* effect on the net
value of any trigger T, including those with arbitrary additional signals. -/
theorem effect (T : Finset ℕ) (d : ℚ) :
    fee masks (mass 0) T - fee masks (mass d) T =
      if 7 ∈ T ∧ 15 ∈ T ∧ 6 ∉ T ∧ 14 ∉ T then d else 0 := by
  simp only [fee, active, sum_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, masks, mass, mem_insert,
    mem_singleton, and_or_left, exists_or, exists_eq_right]
  by_cases h6 : 6 ∈ T <;> by_cases h7 : 7 ∈ T <;>
    by_cases h14 : 14 ∈ T <;> by_cases h15 : 15 ∈ T <;>
    simp [h6, h7, h14, h15]

theorem singletons (i : ℕ) (d : ℚ) :
    fee masks (mass 0) {i} = fee masks (mass d) {i} := by
  rw [← sub_eq_zero, effect]
  simp only [mem_singleton]
  split <;> grind

theorem other_pairs (i j : ℕ) (d : ℚ) (h : ({i, j} : Finset ℕ) ≠ {7, 15}) :
    fee masks (mass 0) {i, j} = fee masks (mass d) {i, j} := by
  rw [← sub_eq_zero, effect]
  split
  · exfalso
    apply h
    ext k
    simp only [mem_insert, mem_singleton] at *
    grind
  · rfl

end ActivationMarginalExamples
