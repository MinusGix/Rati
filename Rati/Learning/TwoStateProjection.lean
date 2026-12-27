/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateRoof
import Rati.Learning.TwoStateThreeActions
import Rati.Learning.DisclosureBand

/-!
# The worst prior in any band for two-state comparison

Compute the largest guessing gap at a reference knot. Clip
that knot to the permitted interval, then take the best chord
at just that one prior. The interval can be a single point.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Z]
    (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ)
    {w : Bool → ℝ} {m l h ε : ℝ}

theorem scaled_mean (p : ∀ x, 0 ≤ w x) (q : 0 < m) (s : w false + w true = m) :
    (∃ G, K.meanError L G w ≤ ε) ↔
      Above (knot K) (height K L) (w false / m) (ε / m) := by
  rw [mean_iff K L p]
  constructor
  · intro u
    simpa only [s] using Chords.above K L u (q.trans_eq s.symm)
  intro u i j o a b g f x y
  have t : a + b = m := by linarith only [s,x,y]
  have e := u i j o (a / m) (b / m) (div_nonneg g q.le) (div_nonneg f q.le)
    (by rw [← add_div,t,div_self q.ne'])
    (by rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,x])
  rwa [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_div_iff_of_pos_right q] at e

variable (a : 0 ≤ l) (b : l ≤ h) (c : h ≤ m) (q : 0 < m)
include a b c q

/-- One column can be chosen before restricting the prior.
The endpoint knots cover domination and null columns. -/
theorem band_iff {i} (top : ∀ j, height K L j ≤ height K L i) :
    K.SimulatesOn L (Band.weights l h m) ε ↔
      m * roof (knot K) (height K L) (clip (l / m) (h / m) (knot K i)) ≤ ε := by
  rw [mul_comm,← le_div_iff₀ q,roof_iff,← projected _ _ (div_le_div_of_nonneg_right b q.le) top]
  have u : ∀ w ∈ Band.weights l h m, ∀ x, 0 ≤ w x := Band.nonneg a c
  constructor
  · rintro ⟨G,f⟩
    have r (t) (d : t ∈ Icc (l / m) (h / m)) :
        Above (knot K) (height K L) t (ε / m) := by
      let w (x : Bool) := if x then m - t * m else t * m
      have g : w ∈ Band.weights l h m :=
        ⟨⟨(div_le_iff₀ q).mp d.1,(le_div_iff₀ q).mp d.2⟩,show t * m + (m - t * m) = m by ring⟩
      have j := (scaled_mean K L (u w g) q g.2).mp ⟨G,f w g⟩
      rwa [show w false / m = t from mul_div_cancel_right₀ t q.ne'] at j
    refine ⟨?_,r⟩
    let w (x : Bool) := if x then m - l else l
    have g : w ∈ Band.weights l h m := ⟨⟨le_rfl,b⟩,show l + (m - l) = m by ring⟩
    exact div_nonneg ((Finset.sum_nonneg fun x _ =>
      mul_nonneg (u w g x) (tvDist_nonneg _ _)).trans (f w g)) q.le
  rintro ⟨_,r⟩
  apply (family_iff K L (Band.convex _ _ _) u).mpr
  exact fun w g => (mean_iff K L (u w g)).mp ((scaled_mean K L (u w g) q g.2).mpr
    (r _ ⟨div_le_div_of_nonneg_right g.1.1 q.le,div_le_div_of_nonneg_right g.1.2 q.le⟩))

/-- The finite maximum is attained by a decision with three
actions, for the clipped prior itself. -/
theorem band_max {i} (top : ∀ j, height K L j ≤ height K L i) :
    let t := clip (l / m) (h / m) (knot K i)
    let w (x : Bool) := if x then m - t * m else t * m
    let r := m * roof (knot K) (height K L) t
    w ∈ Band.weights l h m ∧ IsGreatest (K.gains L w) r ∧
      IsGreatest (K.gainsOn L (Band.weights l h m)) r := by
  intro t w r
  have v : t ∈ Icc (l / m) (h / m) := clip_mem (div_le_div_of_nonneg_right b q.le) _
  have g : w ∈ Band.weights l h m :=
    ⟨⟨(div_le_iff₀ q).mp v.1,(le_div_iff₀ q).mp v.2⟩,show t * m + (m - t * m) = m by ring⟩
  have s : K.SimulatesOn L (Band.weights l h m) r := (band_iff K L a b c q top).mpr le_rfl
  obtain ⟨u,_,_,f'⟩ := sharp_three K L (convex_singleton w)
    (by simpa using Band.nonneg a c w g) isCompact_singleton (singleton_nonempty _)
  let x := L.optimum u - K.optimum u
  have f : IsGreatest (K.gains L w) x := by simpa [gainsOn] using f'
  have e : x ∈ K.gainsOn L (Band.weights l h m) := mem_iUnion₂.mpr ⟨w,g,f.1⟩
  have j := (scaled_mean K L (Band.nonneg a c w g) q g.2).mp
    ((fixed_iff _ (Band.nonneg a c w g)).mpr f.2)
  rw [show w false / m = t from mul_div_cancel_right₀ t q.ne'] at j
  have z : r ≤ x := by
    unfold r
    rw [mul_comm,← le_div_iff₀ q,roof_iff]
    exact ⟨div_nonneg (f.2 (gains_zero _ _ (Band.nonneg a c w g))) q.le,j⟩
  have eq := z.antisymm (s.bound e)
  exact ⟨g,eq.symm ▸ f,eq.symm ▸ e,s.bound⟩

end Rati.Learning.Channel.TwoState
