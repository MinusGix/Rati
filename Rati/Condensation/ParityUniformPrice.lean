/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUnitPrice
import Rati.Condensation.ParityUniformClip

/-!
# Singleton cost of an almost complete mark

Clipping at the exact chance of the opposite report keeps the
information term. The entropy is charged at the chord on shortfalls
and retained in full on marked rows.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E] {n : Noise}

namespace UniformModel
variable (T : UniformModel n U E S)

omit [Fintype U] [Nonempty U] [Fintype E] in
private theorem chord {d c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) (hd : d ∈ Icc (0 : ℝ) c) :
    d * binEntropy c ≤ c * binEntropy d := by
  have t := (div_le_one hc.1).mpr hd.2
  have h := strictConcave_binEntropy.concaveOn.2
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    (show c ∈ Icc (0:ℝ) 1 from ⟨hc.1.le,by linarith only [hc.2]⟩)
    (sub_nonneg.mpr t) (div_nonneg hd.1 hc.1.le) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,binEntropy_zero,div_mul_cancel₀ _ hc.1.ne'] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ hc.1] at h
  exact h.trans_eq (mul_comm _ _)

omit [Fintype U] [Nonempty U] [Fintype E] in
private theorem shortfall {d c b : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2))
    (hd : d ∈ Icc (0 : ℝ) (1 / 2)) (le : binEntropy c ≤ c * b) :
    binEntropy c ≤ binEntropy d + (c - min d c) * b := by
  rcases le_total c d with up | down
  · rw [min_eq_right up,sub_self,zero_mul,add_zero]
    exact binEntropy_strictMonoOn.monotoneOn
      ⟨hc.1.le,by simpa using hc.2⟩ ⟨hd.1,by simpa using hd.2⟩ up
  rw [min_eq_left down]
  apply le_of_mul_le_mul_left _ hc.1
  linarith only [chord hc ⟨hd.1,down⟩,mul_le_mul_of_nonneg_left le (sub_nonneg.mpr down)]

/-- Chance of seeing one particular opposite report. -/
def chance (n : Noise) (j i : Bool × U) := reportMass U * density (n := n) j i

theorem chance_test {j} (k : T.swap.Single j) (f : Bool × U → ℝ) :
    T.P.expect (fun e => f (T.row e) * T.swap.active e) =
      T.P.expect (fun e => f (T.row e) * chance n j (T.row e)) := by
  unfold active
  rw [T.average_pair (fun i t => f i * T.swap.mark t),T.average (fun i => f i * chance n j i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · have eq : density (n := n) i j = density (n := n) j i := by simp [density,cell,eq_comm]
    rw [k.1,eq,chance]
    ring
  · intro t _ ne
    simp [k.2 t ne]
  simp

theorem chance_entropy (j : Bool × U) :
    T.P.expect (fun e => binEntropy (chance n j (T.row e))) = side n.p (2 * reportMass U) := by
  rw [T.average (fun i => binEntropy (chance n j i)),side_pair]
  exact fair_row j (fun r => binEntropy (reportMass U * r))

theorem shortfall_le {j} (k : T.swap.Single j) :
    T.P.expect (fun e => chance n j (T.row e) - min (T.freq (T.row e)) (chance n j (T.row e))) ≤
      T.swap.miss := by
  have p := T.chance_test k (fun _ => 1)
  simp only [one_mul] at p
  rw [ProbDist.expect_sub,← p]
  have u := T.clipped (c := chance n j) (fun f _ => (T.chance_test k f).le)
  change T.swap.size - _ ≤ _
  exact sub_le_comm.mp u

/-- Original singleton entropy at marked reports. -/
def markedCost := T.P.expect (fun e => T.active e * binEntropy (T.freq (T.row e)))

private theorem local_price (h : MarkRange n (reportMass U)) (j : Bool × U) (e : E) :
    binEntropy (chance n j (T.row e)) + T.active e * binEntropy (T.freq (T.row e)) ≤
      binEntropy (T.freq (T.row e)) +
        T.active e * (reportMass U * (unitPrice (reportMass U) + 0.44))
        + (chance n j (T.row e) - min (T.freq (T.row e)) (chance n j (T.row e))) *
          (unitPrice (reportMass U) + 1 / 30) := by
  obtain ⟨hc,b,c⟩ := h.cond (density_mem j (T.row e))
  unfold chance
  rcases T.active_binary e with zero|one
  · simp only [zero,zero_mul,add_zero]
    exact shortfall hc ⟨(T.freq_mem _).1,T.off zero⟩ b
  rw [one,one_mul,one_mul,add_comm (binEntropy (_ * _))]
  exact le_trans (add_le_add le_rfl c) (le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (min_le_right _ _)) (by linarith only [h.deep])))

/-- Each marked column charges the full one-atom price to the row reader,
less misses in that column and a possible collision with a marked row. -/
theorem price_le (h : MarkRange n (reportMass U)) {j} (k : T.swap.Single j) :
    side n.p (2 * reportMass U) + T.markedCost ≤
      T.ρ.given T.s T.row + T.size * (reportMass U * (unitPrice (reportMass U) + 0.44)) +
        T.swap.miss * (unitPrice (reportMass U) + 1 / 30) := by
  have b := T.P.expect_mono (T.local_price h j)
  simp only [ProbDist.expect_add,ProbDist.expect_mul_const,T.chance_entropy] at b
  exact b.trans (add_le_add (add_le_add T.entropy_lower le_rfl)
    (mul_le_mul_of_nonneg_right (T.shortfall_le k) (by linarith only [h.deep])))

end UniformModel
end Rati.Condensation.NoisyParity.Masks.Weak
