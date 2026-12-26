/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordThreshold

/-!
# The same entropy test for a word and its private masks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak
variable (n : Noise) {k : ℕ} {U V : Type} [Fintype U] [Fintype V]
  (α : Law U) (β : Law V)

/-- One independent private mask per word, possibly a whole
word of masks. The law can be different at every length. -/
def value (k : ℕ) :=
  (((square n).iid k).prod (α.prod β)).bestExcess (masked (words k read))

theorem masked_quiet {m : ℝ} (p : m ∈ Ioo (0 : ℝ) 1)
    (left : ∀ u, m ≤ wordMass k * α.p u) (right : ∀ v, m ≤ wordMass k * β.p v)
    (q : Quiet n k m) : value n α β k = k * information n := by
  let ρ := ((square n).iid k).prod (α.prod β)
  let x := masked (U := U) (V := V) (words k read)
  have h : ρ.DensityBound (x false) (x true) (spread n k) :=
    Law.DensityBound.mask α β (r := words k read) (density n k) (zero_le_one.trans (spread_one n k))
  have le (i : Bool) (e) : m ≤ ρ.mass (x i) (x i e) := by
    unfold ρ x
    rw [Law.masked_mass,word_mass]
    cases i
    · exact left _
    exact right _
  have t : info ρ x = k * information n := (info_masked _ _ _ _).trans (price n k)
  exact (best_eq_info ρ x h (spread_one n k) p le
    (by rw [t]; exact q)).trans t

theorem masked_no_gain (hk : 0 < k) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (left : ∀ u, a ≤ α.p u) (right : ∀ v, a ≤ β.p v)
    (cheap : k * information n <
      (1 - slack k (wordMass k * a)) * binEntropy (wordMass k * a)) :
    value n α β k = k * information n := by
  have r := mass_range hk
  have p : wordMass k * a ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos r.1 ha.1,
    (mul_le_of_le_one_right r.1.le ha.2).trans_lt r.2⟩
  exact masked_quiet n α β p
    (fun u => mul_le_mul_of_nonneg_left (left u) r.1.le)
    (fun v => mul_le_mul_of_nonneg_left (right v) r.1.le)
    (quiet_of_slack n p cheap)

/-- A mask atom at either reader may be paired with a single word.
A small enough atom on just one side beats silence. -/
theorem masked_gain (hk : 0 < k) (u : U) (v : V) (i : Bool)
    (cheap : binEntropy (wordMass k * (if i then β.p v else α.p u)) ≤ k * information n) :
    value n α β k < k * information n := by
  let w := (zeros k,u,v)
  let ρ := ((square n).iid k).prod (α.prod β)
  let x := masked (U := U) (V := V) (words k read)
  have t : info ρ x = k * information n := (info_masked _ _ _ _).trans (price n k)
  refine lt_of_lt_of_eq (best_lt_info_of_report (i := i) (e := w) ?_ ?_) t
  · rw [t,Law.masked_mass,word_mass]
    exact cheap
  rw [Law.masked_pair_mass,Law.masked_mass,Law.masked_mass,word_mass,word_mass]
  unfold w
  rw [density_at_zeros]
  have a : 0 < Law.maskAtom α β i (zeros k,u,v) := by
    cases i
    · exact α.pos u
    exact β.pos v
  have b : 0 < Law.maskAtom α β (!i) (zeros k,u,v) := by
    cases i
    · exact β.pos v
    exact α.pos u
  have g := mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left
    (mass_range hk).1 (spread_gt n hk)) (mass_range hk).1
  exact ne_of_gt (by linarith only [mul_lt_mul_of_pos_right g (mul_pos a b)])

end Rati.Condensation.NoisyParity.Words.Silence
