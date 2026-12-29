/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EntropyContinuity
import Rati.Learning.Deficiency

/-! # Information under approximate Blackwell dominance

Simulation error controls the possible gain of information. When
the two information values are close, simulation can be reversed.
All bounds are independent of the observation alphabet sizes.
-/

noncomputable section
namespace Rati.Learning.Channel
open Real (log)

variable {Θ X Y Z A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {G : Channel Y Z ℝ}
  {p q : ProbDist Y ℝ} {π : ProbDist Θ ℝ}
open Set
variable {ρ : ProbDist Θ ℝ} {ε : ℝ} {H : Channel Θ Y ℝ}
open Qary
open Real (qaryEntropy)
variable [Nonempty Θ] {c : ℝ}

theorem Simulates.info (h : K.Simulates L ε) (π : ProbDist Θ ℝ) :
    mutualInfo π L - mutualInfo π K ≤ infoModulus (Fintype.card Θ) ε := by
  obtain ⟨G, hg⟩ := h
  exact (sub_le_sub_left (mutualInfo_comp_le π K G) _).trans
    (abs_le.mp (info_continuity_rows π hg)).2

theorem info_le_deficiency [Nonempty Z] (π : ProbDist Θ ℝ)
    (K : Channel Θ Y ℝ) (L : Channel Θ Z ℝ) :
    mutualInfo π L - mutualInfo π K ≤ infoModulus (Fintype.card Θ) (K.deficiency L) :=
  (show K.Simulates L _ from (best_simulation K L).1).info π

theorem info_le_meanError (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (L : Channel Θ Z ℝ)
    (G : Channel Y Z ℝ) (h : K.meanError L G π ≤ ε) :
    mutualInfo π L - mutualInfo π K ≤ infoModulus (Fintype.card Θ) ε := by
  have ht : tvDist (L.joint π) ((G.comp K).joint π) ≤ ε := by
    rw [tvDist_joint_rows]
    exact h
  exact (sub_le_sub_left (mutualInfo_comp_le π K G) _).trans
    (abs_le.mp (info_continuity ht)).2

omit [Nonempty Θ] in
theorem BlackwellDominates.reverse (h : K.BlackwellDominates L) (hc : 0 < c)
    (hp : ∀ θ, c ≤ π θ) :
    L.Simulates K (√((mutualInfo π K - mutualInfo π L) / (2 * c))) := by
  have ha (θ) := hc.trans_le (hp θ)
  have h₂ := mul_pos two_pos hc
  have hn := sub_nonneg.mpr (mutualInfo_le_of_blackwellDominates π h)
  apply (h.simulatesKL ha).uniform ha (Real.sqrt_nonneg _)
  intro θ
  rw [Real.sq_sqrt (div_nonneg hn h₂.le)]
  exact (mul_div_cancel₀ _ h₂.ne').symm.trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp θ) zero_le_two)
      (div_nonneg hn h₂.le))

omit [Fintype Θ] [Nonempty Θ] in
theorem simulates_of_rows (h : ∀ θ, tvDist (K θ) (H θ) ≤ ε) :
    H.Simulates K ε := by
  classical
  exact ⟨Channel.id, by rwa [Channel.id_comp]⟩

/-- Reverse a simulator using a single reference prior. -/
theorem Simulates.reverse (h : K.Simulates L ε) (hc : 0 < c)
    (hp : ∀ θ, c ≤ π θ) :
    L.Simulates K (ε + √((mutualInfo π K - mutualInfo π L +
      infoModulus (Fintype.card Θ) ε) / (2 * c))) := by
  obtain ⟨G, hg⟩ := h
  have h₁ : L.Simulates (G.comp K) ε :=
    simulates_of_rows fun θ => by rw [tvDist_symm]; exact hg θ
  have ha : K.BlackwellDominates (G.comp K) := ⟨G, rfl⟩
  obtain ⟨F, hf⟩ := ha.reverse hc hp
  have hi := (abs_le.mp (info_continuity_rows π hg)).2
  apply Simulates.trans h₁
  exact ⟨F, fun θ => (hf θ).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (by linarith only [hi]) (mul_pos two_pos hc).le))⟩

theorem Simulates.reverse_bayes [Nonempty A] (h : K.Simulates L ε) (π : ProbDist Θ ℝ)
    {u : Θ → A → ℝ} (hu : UnitPayoff u) :
    K.bayesValue π u ≤ L.bayesValue π u + ε +
      √((mutualInfo π K - mutualInfo π L + infoModulus (Fintype.card Θ) ε) / 2) := by
  obtain ⟨G, hg⟩ := h
  have h₁ : L.Simulates (G.comp K) ε :=
    simulates_of_rows fun θ => by rw [tvDist_symm]; exact hg θ
  have ha : K.BlackwellDominates (G.comp K) := ⟨G, rfl⟩
  have hi := (abs_le.mp (info_continuity_rows π hg)).2
  have he := (tvDist_nonneg _ _).trans (hg (Classical.arbitrary Θ))
  exact (ha.bayes_le_info π hu).trans (add_le_add (h₁.bayes he π hu)
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith only [hi]) zero_le_two)))

theorem reverse_deficiency [Nonempty Y] [Nonempty Z] (hc : 0 < c) (hp : ∀ θ, c ≤ π θ) :
    L.deficiency K ≤ K.deficiency L + √((mutualInfo π K - mutualInfo π L +
      infoModulus (Fintype.card Θ) (K.deficiency L)) / (2 * c)) :=
  simulates_iff_deficiency.mp
    ((show K.Simulates L _ from (best_simulation K L).1).reverse hc hp)

/-- Tightness for every alphabet and every radius, including radii
above the chance error. The noiseless target is the identity. -/
theorem infoModulus_attained {S : Type} [Fintype S] [Nonempty S] [DecidableEq S]
    (m : 2 ≤ Fintype.card S) (he : 0 ≤ ε) :
    ∃ F : Channel S S ℝ, F.Simulates Channel.id ε ∧
      mutualInfo ProbDist.uniform (Channel.id (Θ := S)) - mutualInfo ProbDist.uniform F =
        infoModulus (Fintype.card S) ε := by
  let r := min ε (chance (Fintype.card S))
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min he (chance_mem m).1, (min_le_right _ _).trans (chance_mem m).2⟩
  refine ⟨symmetric m hr, ?_, ?_⟩
  · apply simulates_of_rows
    have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hid : Channel.id = symmetric m h₀ := by
      ext i j
      simp [Channel.id, entry]
    intro i
    rw [hid, distance, zero_sub, abs_neg, abs_of_nonneg hr.1]
    exact min_le_left _ _
  rw [Channel.id, mutualInfo_ofDet_injective _ Function.injective_id, entropy_uniform,
    information, sub_sub_cancel]
  rfl

end Rati.Learning.Channel
