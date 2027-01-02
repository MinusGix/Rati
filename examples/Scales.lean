import Rati.Market.Scales

/-! Run with `lake env lean examples/Scales.lean` after building the library.

Two quantities with three levels each. Does the outcome rise with the sum of what each of them does,
on some scale that nobody knows? -/

open Rati.Market Rati.Market.Experiment

namespace ScaleExamples

/-- A setting: the level of the first and of the second quantity. -/
abbrev Cell := Fin 3 × Fin 3

/-- What each level of the first and of the second quantity counts for. -/
def adds (f g : Fin 3 → ℤ) (a : Cell) : ℝ := ((f a.1 + g a.2 : ℤ) : ℝ)

/-- What really happens in this world, from the lowest to the highest setting. It is almost a sum:
with the steps `0, 10, 30` for both quantities, three pairs of settings would give the same. Here
the first one of each pair gives a little more. -/
def real (a : Cell) : ℤ := ![![0, 11, 30], ![10, 20, 41], ![31, 40, 60]] a.1 a.2

def high : Fin 3 → Cell := ![(0, 1), (1, 2), (2, 0)]
def low : Fin 3 → Cell := ![(1, 0), (2, 1), (0, 2)]

/-- **Double Cancellation**: no scale gets these three comparisons right. Both sides use each level
once. -/
theorem no_scale (f g : Fin 3 → ℝ) :
    ¬ ∀ i, f (low i).1 + g (low i).2 < f (high i).1 + g (high i).2 := by
  intro h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [low, high] at h0 h1 h2
  linarith

/-- Three sums. Each of them gets everything right but one of the three comparisons. -/
def almost : Fin 3 → Fin 3 → ℤ := ![![0, 102, 301], ![2, 101, 303], ![2, 101, 300]]

theorem one_wrong (i : Fin 3) : OnlyWrong (fun a => (real a : ℝ))
    (adds (almost i) ![0, 100, 300]) (high i) (low i) where
  right := Int.cast_le.mpr (by revert i; decide)
  wrong := Int.cast_le.mpr (by revert i; decide)
  only a b h := by
    have h1 := Int.cast_le.mp h
    clear h
    rw [Int.cast_le]
    revert i a b
    decide

/-- **Three Times as Dear**: so nobody can refute "it is a sum on some scale" faster than by one
bit in three rounds in this world. -/
theorem three_rounds_for_a_bit {Y : Type*} [Fintype Y] [LinearOrder Y] {coin : Coin Cell Y}
    {world : World Cell Y} (hs : Sound coin world)
    {draw : (t : ℕ) → Past Cell Y t → (Cell → Y) → ℝ}
    (hL : Obeys world (fun _ _ => Rising fun a => (real a : ℝ)) draw) {δ : ℝ} {T : ℕ}
    (R : Finset (Past Cell Y T)) (hR : ∀ f g world' draw', Sound coin world' →
      Obeys world' (fun _ _ => Rising (adds f g)) draw' →
        ∑ h ∈ R, probability (run coin world') T h ≤ δ) :
    ∑ h ∈ R, probability (run coin world) T h ≤ 2 ^ ((T : ℝ) / 3) * δ := by
  have := price_of_a_scale hs hL three_pos (by decide) one_wrong R
    fun i world' draw' => hR _ _ world' draw'
  exact_mod_cast this

/-- info: 'Rati.Market.Experiment.price_with_noise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms price_with_noise

/-- info: 'Rati.Market.Experiment.few_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms few_comparisons

/-- info: 'Rati.Market.Experiment.proposed_lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposed_lists

end ScaleExamples
