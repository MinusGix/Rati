/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ContinuousStatistic

/-!
# Deciding whether a population statistic exceeds a threshold

At an interior threshold the optimal uniform success is exactly
one half at every sample size. Consistency is possible everywhere.
Exponential success is possible off the threshold.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E : Type*} [Fintype E] {K : Channel Θ E ℝ} {t : Θ → ℝ}
  {c : ℝ} (T : Statistic K t)

def above (c z : ℝ) := decide (c < z)

include T

theorem Statistic.threshold_learnable (θ : Θ) (c : ℝ) :
    Learnable K (above c ∘ t) := by
  refine (T.learnable_iff θ _).mpr ⟨to_countable _,?_⟩
  rintro (_|_)
  · exact ⟨fun _ => Iic c,fun _ => isClosed_Iic,fun _ _ => by simp [above]⟩
  obtain ⟨H,_,hc,hs,he⟩ := closed_stages (isOpen_Ioi (a := c))
  refine ⟨H,hc,fun z _ => ?_⟩
  simp only [above,decide_eq_true_eq]
  exact ⟨he z,fun ⟨n,h⟩ => hs n h⟩

theorem Statistic.threshold_separated (hc : range t ∈ 𝓝 c) (θ : Θ) :
    SeparatedAt K (above c ∘ t) θ ↔ t θ ≠ c := by
  rw [T.separated_iff]
  constructor
  · intro h eq
    rw [eq,nhdsWithin_eq_nhds.mpr hc] at h
    obtain ⟨z,hz,hz'⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi c))).and
      self_mem_nhdsWithin).exists
    simp [above,show c < z from hz'] at hz
  intro h
  apply Eventually.filter_mono nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne h with l | l
  · filter_upwards [Iio_mem_nhds l] with z hz
    simp [above,not_lt.mpr l.le,not_lt.mpr (le_of_lt (show z < c from hz))]
  filter_upwards [Ioi_mem_nhds l] with z hz
  simp [above,l,show c < z from hz]

/-- Even randomized rules with abstention cannot beat a fair coin
uniformly. The lower bound uses a single support through `θ`. -/
theorem Statistic.threshold_uniform (hc : range t ∈ 𝓝 c) (θ : Θ) (N : ℕ) (b : ℝ) :
    (∃ C : Rule (Fin N → E) Bool, UniformSuccess K (above c ∘ t) C b) ↔ b ≤ 1 / 2 := by
  constructor
  · rintro ⟨C,hC⟩
    have hm : MeetAt K (above c ∘ t) Finset.univ (T.family θ c) := by
      refine T.meet θ ?_
      rintro (_|_) _
      · exact subset_closure ⟨mem_of_mem_nhds hc,by simp [above]⟩
      rw [mem_closure_iff_nhds]
      intro U hu
      obtain ⟨z,⟨hu',ht⟩,hz⟩ := (((show ∀ᶠ z in 𝓝 c, z ∈ U ∩ range t from
        inter_mem hu hc).filter_mono (nhdsWithin_le_nhds (s := Ioi c))).and
        self_mem_nhdsWithin).exists
      exact ⟨z,hu',ht,by simp [above,show c < z from hz]⟩
    have h := hC.card_mul_le hm
    norm_num at h
    linarith only [h]
  intro hb
  have h := uniform_guess (f := above c ∘ t) K (fun _ => Finset.mem_univ _) N
  exact ⟨_,fun θ => (show b ≤ ((Finset.univ : Finset Bool).card : ℝ)⁻¹ by
    simpa [one_div] using hb).trans (h θ)⟩

end Rati.Learning.Classification
