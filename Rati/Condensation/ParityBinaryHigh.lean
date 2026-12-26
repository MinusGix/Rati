/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryFit
import Rati.Condensation.ParityBinaryPeak

/-!
# Exact common binary optimum at high noise

The equal-mark answer for ordered tests holds over every finite
extension, with no assumption on the number of shared labels.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool}

theorem after (h : High n) : crossing.p < n.p := by
  have b := h.bound
  unfold corr at b
  linarith only [b,Anchor.narrow.2]

theorem center_mem (h : High n) : bias n / 2 ∈ Ioc (0 : ℝ) (1 / 58) := by
  have v : value n < Weak.information n := value_lt_info n
  have k : value n ≤ side n.p (2 * (1 / 58)) := by
    refine le_trans ?_ (h.side_floor (x := 1/58) (by norm_num))
    linarith only [v,h.cap,log_pinMass_cap]
  rw [← first_le_iff n (mem n) (by norm_num : (2 * (1/58) : ℝ) ∈ Icc 0 1),← bias] at k
  exact ⟨half_pos (bias_mem n).1,by linarith only [k]⟩

theorem Channel.diagonal {S : Type} [Fintype S]
    {T : Channel n (Bool × Bool) (Bool × Bool) S} (h : High n)
    (l : T.x = Axis.ofMask μ) (r : T.y = Axis.ofMask μ) (m : T.mass ≤ 2 * Weak.information n)
    (cheap : max (max T.cost T.swap.cost) T.joint ≤ value n) :
    (∃ b, μ.p b = bias n) ∧ max (max T.cost T.swap.cost) T.joint = value n := by
  obtain ⟨⟨b,c⟩,d⟩ := (max_le_iff.mp cheap).imp_left max_le_iff.mp
  have e : 2 * (bias n / 2) = bias n := by ring
  have a : T.Contender (bias n / 2) := by
    have v : value n < Weak.information n := value_lt_info n
    refine ⟨h,center_mem h,?_,?_,?_,?_,T.sum_cap h m (b.trans v.le) (c.trans v.le)⟩
    all_goals rw [e,side_bias]
    · exact joint_bias n (after h).le
    · exact b
    · exact c
    exact d
  have f := a.fit l r
  rw [e,side_bias] at f
  exact ⟨f.1,le_antisymm cheap (f.2.symm.trans_le (le_max_right _ _))⟩

theorem high_fit {E S : Type} [Fintype E] {ρ : Law E} {proj : E → World Bool Bool}
    (h : High n) (push : ρ.Push (law n μ μ) proj) {s : E → S}
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ value n) :
    (∃ b, μ.p b = bias n) ∧ objective ρ (fun i => obs i ∘ proj) s = value n := by
  let r := Set.rangeFactorization s
  let := Fintype.ofFinite (Set.range s)
  have part (a b : E) : s a = s b ↔ r a = r b := by simp [r,Set.rangeFactorization]
  have eq : objective ρ (fun i => obs i ∘ proj) s = objective ρ (fun i => obs i ∘ proj) r := by
    have c {X : Type} (f : E → X) : ρ.given s f = ρ.given r f :=
      congrArg (· - ρ.H f) (ρ.H_congr (by simp [part]))
    rw [objective,objective,c,c,ρ.H_congr part]
  rw [eq] at cheap ⊢
  have b : 2 * Weak.information n ≤ binEntropy n.p := by
    have c := h.cap
    unfold Weak.information at c ⊢
    linarith only [c,ln_two.1]
  have v : value n < Weak.information n := value_lt_info n
  obtain ⟨w,low⟩ := common_label_of_le push r b (by
    rw [objective,max_le_iff,max_le_iff] at cheap
    linarith only [v,cheap.1.1,cheap.1.2])
  obtain ⟨T,l,u,e,m,c⟩ := as_channel push r (r w)
  rw [← c] at cheap ⊢
  refine Channel.diagonal h l u ?_ cheap
  rw [Channel.mass,e,m.total]
  linarith only [low,log_le_sub_one_of_pos (ρ.mass_pos r w)]

end Rati.Condensation.NoisyParity.Masks.Binary

namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool}

private theorem high_noise (h : 0.3 ≤ n.p) : Weak.High n := by
  unfold Weak.High Weak.corr
  linarith only [h]

/-- All finite extensions and all records for two independent copies
of a common binary mask have the ordered minimum at high noise. -/
theorem binary_value_high (h : 0.3 ≤ n.p) : commonValue Bool n.p = value n := by
  obtain ⟨ν,e,_⟩ := common_minimum n Bool
  obtain ⟨_,_,_,_,_,s,_,push,_,eq⟩ := fixed_minimum n ν ν
  rw [raw_worst,e] at eq
  exact eq.symm.trans (Binary.high_fit (high_noise h) push
    (eq.trans_le (common_le_diagonal n))).2

/-- Up to exchanging the coin faces, the minimizing law is unique. -/
theorem binary_optimal_high_iff (h : 0.3 ≤ n.p) :
    fixedValue n μ μ = commonValue Bool n.p ↔ ∃ b, μ.p b = bias n := by
  constructor
  · intro e
    obtain ⟨_,_,_,_,_,_,_,push,_,eq⟩ := fixed_minimum n μ μ
    rw [raw_worst,e,binary_value_high h] at eq
    exact (Binary.high_fit (high_noise h) push eq.le).1
  rintro ⟨b,hb⟩
  obtain ⟨_,_,low⟩ := common_minimum n Bool
  obtain ⟨u,hu⟩ := atom_hasEvent μ b
  refine le_antisymm ((fixed_le (law n μ μ).push_id (raw_decodes obs (priority u u))).trans_eq ?_)
    (low Bool μ le_rfl)
  change worst (law n μ μ) obs (raw obs (priority u u)) = _
  rw [Priority.worst_eq,hu,hb,binary_value_high h]
  exact (Diagonal.optimal_iff n (Binary.after (high_noise h)).le
    (Ioo_subset_Icc_self (bias_mem n))).mpr rfl

end Rati.Condensation.NoisyParity.Masks
