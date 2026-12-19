import Rati.Bridge.FadingMemory

/-! Run with `lake build examples/ApproximateMemory.lean`. -/

open Rati.Bridge.ApproximateMemory Rati.Bridge.TemporalCompression

namespace ApproximateMemoryExamples

-- At a tolerance of one tenth, five states suffice and four fail.
example : ∃ store : List Bool → Fin 5,
    Updatable store ∧ Within (offer (uses marginal)) (1/10) store :=
  (marginal_iff _ 4).mpr (by norm_num [marginal])

example : ¬ ∃ store : List Bool → Fin 4,
    Updatable store ∧ Within (offer (uses marginal)) (1/10) store :=
  mt (marginal_iff _ 3).mp (by norm_num [marginal])

-- Regardless of the register size, exposing the same opportunity
-- repeatedly between uses can make total loss grow linearly.
example (n : ℕ) (store : List Bool → Fin (n + 1)) (u : Updatable store) :
    ∃ h k p, ∃ c : ℚ, 0 < c ∧ ∀ (read : Fin (n + 1) → ℚ → Bool) (t : ℕ),
      c * t ≤ repeatedLoss (offer (uses marginal)) store read false p h t ∨
      c * t ≤ repeatedLoss (offer (uses marginal)) store read false p k t := by
  apply linear_loss u
  · simp [offer, uses]
  · intro ok
    have impossible := (marginal_iff 0 n).mp ⟨store, u, ok⟩
    rw [mul_zero] at impossible
    exact (not_lt_of_ge impossible) (by unfold marginal; positivity)

-- One hundred increments of 0.01. Round to the nearest tenth at each step.
def ticks : List Duration := List.replicate 100 ⟨1/100, by norm_num⟩
def rounded : ℚ := ticks.foldl (fun s x => (⌊10 * (s + x.val) + 1/2⌋₊ : ℚ) / 10) 0

#eval (exposure ticks, rounded)
#guard exposure ticks = 1
#guard rounded = 0

example : (delayed (offer exposure) (1/10)).FitsIn 6 := by
  have bins : ⌊(1 : ℚ) / (2 * (1/10))⌋₊ = 5 := by
    rw [show (1 : ℚ) / (2 * (1/10)) = ↑(5 : ℕ) by norm_num, Nat.floor_natCast]
  rw [show 6 = ⌊(1 : ℚ) / (2 * (1/10))⌋₊ + 1 by rw [bins]]
  exact exposure_once (ε := 1/10) (by norm_num)

example (n : ℕ) : ¬ ∃ store : List Duration → Fin (n + 1),
    Updatable store ∧ Within (offer exposure) (1/10) store :=
  mt (exposure_online_iff _ n).mp (by norm_num)

-- Charging a fee makes the audit strictly bad at zero balance.
def auditGap (h : List Bool) (_ : Unit) : ℚ := if Balance.balanced h then -1 else 1

example (n : ℕ) (ε : ℚ) (small : ε < 1) : ¬ ∃ store : List Bool → Fin (n + 1),
    Updatable store ∧ Within auditGap ε store := by
  rintro ⟨store, u, ok⟩
  obtain ⟨i, hi, same⟩ := short_history u true (n + 1)
  have diff : n + 1 ≠ i := by omega
  have bad := (within_iff u _ _).mp ok _ _ same.symm (List.replicate i false) ()
  simp [auditGap, Balance.balanced, List.count_append, List.count_replicate, diff, small] at bad
  linarith

end ApproximateMemoryExamples
