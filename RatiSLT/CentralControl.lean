/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CentralScores
import RatiSLT.EmpiricalBounds

/-! # Combining a score envelope with a central condition

Put the mixture over score representatives and the exponential of the
squared score on one common scale. This permits spending arbitrarily
little of the central exponent to obtain strict decay in the population
loss. The lower comparison needs only the score.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Filter

variable {ι W Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  {S : Set W} {K : W → ℝ} {L : ℕ → Ω → W → ℝ} {p η δ θ β q : ℝ}

theorem HasLinearScores.control (hl : HasLinearScores ι P S K L p)
    (hc : HasCentralBound P S L η) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ D E : ℕ → Ω → ℝ, BoundedExpMoment P E 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, 0 ≤ D n ω ∧ p * D n ω ≤ E n ω ∧
        ∀ w ∈ S, (n * L n ω w - n * K w) ^ 2 ≤ D n ω * (n * K w) ∧
          η * -(n * L n ω w) ≤ E n ω + δ * (n * K w + D n ω) := by
  obtain ⟨a, z, hd, he⟩ := hl
  let D (n : ℕ) (ω : Ω) := ∑ i, z n ω i ^ 2
  let C := ScoreCover.cost (Fintype.card ι) η δ
  have hp : 0 ≤ C := ScoreCover.cost_nonneg _ _ _
  let pays (n : ℕ) (R : Ω → ℝ) := (∀ ω, 0 ≤ R ω) ∧ Integrable R P ∧
    (∫ ω, R ω ∂P) ≤ C ∧
    ∀ᵐ ω ∂P, ∀ w ∈ S, Real.exp (η * -(n * L n ω w) - δ * (n * K w + D n ω)) ≤ R ω
  let R (n : ℕ) := Classical.epsilon (pays n)
  have hm : ∀ᶠ n in atTop, pays n (R n) := by
    filter_upwards [he, hc] with n hn hcn
    exact Classical.epsilon_spec (p := pays n)
      (ScoreCover.dominate (Y := fun ω w => -(n * L n ω w)) hη hδ
        (a n) (z n) hn.1 hn.2 hcn)
  let E (n : ℕ) (ω : Ω) := Real.log (R n ω + Real.exp (p * D n ω))
  have hpos (n : ℕ) (hn : pays n (R n)) (ω : Ω) : 0 < R n ω + Real.exp (p * D n ω) :=
    add_pos_of_nonneg_of_pos (hn.1 ω) (Real.exp_pos _)
  refine ⟨D, E, ⟨zero_lt_one, ?_⟩, ?_⟩
  · obtain ⟨M, hM, ht⟩ := hd.bound
    refine ⟨C + M, by positivity, ?_⟩
    filter_upwards [ht, hm] with n hn hr
    simp only [E, one_mul, Real.exp_log (hpos n hr _)]
    refine ⟨hr.2.1.add hn.1, ?_⟩
    rw [integral_add hr.2.1 hn.1]
    exact add_le_add hr.2.2.1 hn.2
  filter_upwards [he, hm] with n hn hr
  filter_upwards [hn.2, hr.2.2.2] with ω hrep hR
  refine ⟨by unfold D; positivity, (Real.le_log_iff_exp_le (hpos n hr ω)).mpr
    (le_add_of_nonneg_left (hr.1 ω)), fun w hw => ?_⟩
  constructor
  · have heq : n * L n ω w - n * K w = -(∑ i, z n ω i * a n w i) := by
      linarith only [hrep w hw]
    rw [heq, neg_sq]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (hn.1 w hw) (by positivity))
  · rw [← sub_le_iff_le_add, Real.le_log_iff_exp_le (hpos n hr ω)]
    exact (hR w hw).trans (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- The central bound handles the upper side up to an arbitrarily small
loss in the exponent. Mix in a small amount of the quadratic estimate to
recover strict decay in the population loss. -/
theorem central_sandwich {x y D E : ℝ} (hη : 0 < η) (hp : 0 < p) (hθ : 0 < θ)
    (hy : 0 ≤ y) (hD : 0 ≤ D) (hE : p * D ≤ E)
    (hs : (x - y) ^ 2 ≤ D * y) (hc : η * -x ≤ E + p * θ * (y + D)) :
    -(θ * E) - (1 + 1 / (4 * (p * θ))) * y ≤ -x ∧
    -x ≤ (1 + 3 * θ) / η * E - (p * θ / (η + 4 * (p * θ))) * y := by
  have hδ := mul_pos hp hθ
  have hd : p * θ * D ≤ θ * E := by linarith only [mul_le_mul_of_nonneg_left hE hθ.le]
  constructor
  · have hu := (abs_le.mp (relative_young hs hD hy hδ)).2
    simp only [div_eq_mul_inv] at hu ⊢
    linarith
  · have he₀ := (mul_nonneg hp.le hD).trans hE
    have hl := (abs_le.mp (relative_young hs hD hy (a := 1 / 2) (by norm_num))).1
    norm_num at hl
    have hu : (η + 4 * (p * θ)) * -x ≤ (1 + 3 * θ) * E - p * θ * y := by
      linarith only [hc, hd, mul_le_mul_of_nonneg_left hl hδ.le]
    have hb : (1 + 3 * θ) * E ≤ (η + 4 * (p * θ)) * ((1 + 3 * θ) / η * E) := by
      calc
        _ = η * ((1 + 3 * θ) / η * E) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (by positivity)
    apply (mul_le_mul_iff_right₀ (show 0 < η + 4 * (p * θ) by positivity)).mp
    rw [mul_sub, ← mul_assoc _ (p * θ / _), mul_div_cancel₀ _ (by positivity)]
    exact hu.trans (sub_le_sub hb le_rfl)

/-- A simultaneous likelihood bound on a design scale t. The two
logarithmic errors aE and bE share the exponent budget q(a+b)=1. -/
def HasMomentEnvelope (P : Measure Ω) (S : Set W) (K : W → ℝ)
    (F : ℕ → Ω → W → ℝ) (t : ℕ → ℝ) (q : ℝ) : Prop :=
  ∃ (E : ℕ → Ω → ℝ) (a b : ℝ), BoundedExpMoment P E 1 ∧
    0 < a ∧ 0 < b ∧ q * (a + b) = 1 ∧
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      0 ≤ E n ω ∧ ∀ w ∈ S, Real.exp (-(a * E n ω) - t n * (C * K w)) ≤ F n ω w ∧
        F n ω w ≤ Real.exp (b * E n ω - t n * (c * K w))

theorem HasLinearScores.envelope (hl : HasLinearScores ι P S K L p)
    (hc : HasCentralBound P S L η) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hβ : 0 < β) (hq : 0 < q) (hs : q * β < η) :
    HasMomentEnvelope P S K (fun n ω w => Real.exp (-(β * n * L n ω w))) (fun n => n) q := by
  have hp : 0 < p := by obtain ⟨_, _, hd, _⟩ := hl; exact hd.pos
  have hη := (mul_pos hq hβ).trans hs
  let θ := (η - q * β) / (q * β * (η + 3))
  have hθ : 0 < θ := div_pos (sub_pos.mpr hs) (by positivity)
  obtain ⟨D, E, he, hu⟩ := hl.control hc hη (mul_pos hp hθ)
  refine ⟨E, β * θ, β * ((1 + 3 * θ) / η), he, by positivity, by positivity, ?_,
    β * (p * θ / (η + 4 * (p * θ))), by positivity,
    β * (1 + 1 / (4 * (p * θ))), by positivity, ?_⟩
  · unfold θ
    field_simp
    ring
  filter_upwards [hu] with n hn
  filter_upwards [hn] with ω hω
  refine ⟨(mul_nonneg hp.le hω.1).trans hω.2.1, fun w hw => ?_⟩
  obtain ⟨h₁, h₂⟩ := hω.2.2 w hw
  obtain ⟨hlo, hhi⟩ := central_sandwich hη hp hθ
    (mul_nonneg (Nat.cast_nonneg _) (h₀ w hw)) hω.1 hω.2.1 h₁ h₂
  rw [Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hlo hβ.le],
    by linarith only [mul_le_mul_of_nonneg_left hhi hβ.le]⟩

end Rati.SLT
