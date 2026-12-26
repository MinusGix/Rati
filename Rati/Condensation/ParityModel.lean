/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityValue
import Rati.Condensation.TwoReader

/-! # An approximate condensation with a single nonzero block error -/

noncomputable section
namespace Rati.Condensation.NoisyParity
open Rati.Learning TwoReader

/-- The shared slot names the original parity. Private slots retain the
raw reports. The conditioned charges remove duplicated information. -/
def slots (B : Finset Bool) (w : World) : Report :=
  if B = Finset.univ then (left w, false)
  else if true ∈ B then w.2 else w.1

private theorem slot_left (w : World) : slots {false} w = w.1 := by
  simp [-Fintype.univ_bool, slots, show ({false} : Finset Bool) ≠ Finset.univ by decide]

private theorem slot_right (w : World) : slots {true} w = w.2 := by
  simp [-Fintype.univ_bool, slots, show ({true} : Finset Bool) ≠ Finset.univ by decide]

theorem decodes : Decodes obs slots := by
  intro i x y e
  have h := (block_eq slots).mp e {i} (mem_cone.mpr (Finset.Subset.refl _))
  cases i <;> simpa [obs, slot_left, slot_right] using h

private theorem bundle (i : Bool) (x y : World) :
    block slots (cone {i}) x = block slots (cone {i}) y ↔
      (left x, obs i x) = (left y, obs i y) := by
  have he (w : World) : slots {i} w = obs i w := by
    cases i <;> simp [obs, slot_left, slot_right]
  have top (w : World) : slots Finset.univ w = (left w, false) := by simp [slots]
  rw [pair, block_eq, Prod.mk.injEq]
  simp [-Fintype.univ_bool, he, top, and_comm]

private theorem singleton_score (μ : Law World) (i : Bool) :
    μ.score slots {i} = μ.H (fun w => (left w, obs i w)) := by
  rw [single]
  exact μ.H_congr (bundle i)

theorem score_left (μ : Law World) : μ.score slots {false} = μ.H Prod.fst := by
  rw [singleton_score]
  exact μ.H_congr fun _ _ => ⟨fun e => congrArg Prod.snd e,
    fun h => Prod.ext (congrArg bit h) h⟩

namespace Noise
variable (n : Noise)

theorem score_right :
    n.law.score slots {true} - n.law.H Prod.snd = n.binaryEntropy := by
  rw [singleton_score]
  exact n.entropy

theorem shared_entropy : n.law.H (slots Finset.univ) = Real.log 2 := by
  have equal : n.law.H (slots Finset.univ) = n.law.H left := by
    apply Law.H_congr
    simp [slots]
  have m (b : Bool) : n.law.mass left b = 1 / 2 := by
    cases b <;> norm_num [Law.mass, law, weight, left, right, bit,
      Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  rw [equal, Law.H]
  simp only [m, ← Finset.sum_mul, n.law.p.sum_eq_one, one_mul]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
  ring

theorem total_entropy :
    n.law.joint obs Finset.univ = Real.log 8 + n.binaryEntropy := by
  have e : n.law.joint obs Finset.univ = n.law.H id := by
    apply Law.H_congr
    intro x y
    rw [block_eq]
    exact ⟨fun h => Prod.ext (h false (Finset.mem_univ _)) (h true (Finset.mem_univ _)),
      fun h i _ => congrArg (obs i) h⟩
  rw [e]
  calc
    _ = n.law.p.expect (fun w => if left w = right w then -Real.log ((1 - n.p) / 8)
        else -Real.log (n.p / 8)) := by
      apply ProbDist.expect_congr
      intro w
      rw [id_eq, show n.law.mass id w = n.law.p w from n.law.push_id w]
      change -Real.log (n.weight w) = _
      unfold weight
      split <;> rfl
    _ = _ := by
      rw [expect_flip, binaryEntropy, Real.log_div (by linarith [n.small]) (by norm_num),
        Real.log_div n.pos.ne' (by norm_num)]
      ring

theorem score_total : n.law.score slots Finset.univ = n.law.joint obs Finset.univ := by
  have cost := accounting n.law slots
  rw [n.shared_entropy] at cost
  have l : n.law.H Prod.fst = -Real.log (1 / 4) := by
    simp [Law.H, n.left_mass, ← Finset.sum_mul, n.law.p.sum_eq_one]
  have r : n.law.H Prod.snd = -Real.log (1 / 4) := by
    simp [Law.H, n.right_mass, ← Finset.sum_mul, n.law.p.sum_eq_one]
  have logs : 2 * (-Real.log (1 / 4)) = Real.log 8 + Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, ← Real.log_mul
      (by norm_num : (8:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), neg_sub, sub_zero,
      show (8:ℝ) * 2 = 4 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [total_entropy]
  linarith only [cost, logs, l, r, score_left n.law, n.score_right]


/-- The canonical test is discontinuous. On the positive side it pays
the mutual information of the reports as a full-block excess. -/
theorem canonical_excess :
    n.law.score (part obs) Finset.univ - n.law.joint obs Finset.univ =
      Real.log 2 - n.binaryEntropy := by
  have zero : n.law.H (part obs Finset.univ) = 0 := by
    rw [← n.law.H_const ()]
    exact n.law.H_congr fun x y => ⟨fun _ => rfl, fun _ => connected x y⟩
  have cost := accounting n.law (part obs)
  rw [zero, canonical_single, canonical_single] at cost
  change n.law.score (part obs) Finset.univ + 0 =
    n.law.H Prod.fst + n.law.H Prod.snd at cost
  linarith only [accounting n.law slots, n.shared_entropy, n.score_total,
    score_left n.law, n.score_right, cost]

open Filter Topology in
/-- Along every family of strictly positive flip rates approaching zero,
the explicit model's only excess vanishes while the canonical excess tends to one bit. -/
theorem vanishing_noise {ι : Type} {l : Filter ι} {q : ι → Noise}
    (hp : Tendsto (fun i => (q i).p) l (𝓝 0)) :
    Tendsto (fun i => (q i).law.score slots {true} - (q i).law.H Prod.snd) l (𝓝 0) ∧
    Tendsto (fun i => (q i).law.score (part obs) Finset.univ -
      (q i).law.joint obs Finset.univ) l (𝓝 (Real.log 2)) := by
  have h : Tendsto (fun i => (q i).binaryEntropy) l (𝓝 0) := by
    have a := (Real.continuous_negMulLog.tendsto _).comp
      ((tendsto_const_nhds (x := (1:ℝ))).sub hp)
    have b := (Real.continuous_negMulLog.tendsto _).comp hp
    simpa [Function.comp_def, Real.negMulLog, binaryEntropy, sub_eq_add_neg, neg_mul]
      using a.add b
  simp only [score_right, canonical_excess]
  exact ⟨h, by simpa using (tendsto_const_nhds (x := Real.log 2)).sub h⟩

end Noise
end Rati.Condensation.NoisyParity
