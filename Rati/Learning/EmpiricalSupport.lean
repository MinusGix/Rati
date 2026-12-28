/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LocalSeparation

/-!
# Support of an accurate empirical law

A sample of positive probability never exhibits a new outcome.
For each fixed law, sufficiently accurate frequencies also
exhibit every outcome of positive mass.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {E A : Type*} [Fintype E] {N : ℕ}

/-- Every letter that is possible under `p` is also possible under `q`. -/
def SupportLE (p q : ProbDist E ℝ) : Prop := ∀ e, q e = 0 → p e = 0

theorem support_radius (p : ProbDist E ℝ) :
    ∃ d > 0, ∀ q : ProbDist E ℝ, dist p.prob q.prob < d → SupportLE p q := by
  have h : ∀ᶠ q : E → ℝ in 𝓝 p.prob, ∀ e, q e = 0 → p e = 0 := by
    apply eventually_all.mpr
    intro e
    by_cases he : p e = 0
    · exact Eventually.of_forall fun _ _ => he
    have ho : IsOpen {v : E → ℝ | v e ≠ 0} :=
      isOpen_ne_fun (continuous_apply e) continuous_const
    exact (ho.eventually_mem (show p.prob ∈ _ from he)).mono fun _ hv hh => (hv hh).elim
  obtain ⟨d,hd,hl⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨d,hd,fun _ hq => hl (Metric.mem_ball.mpr (by rw [dist_comm]; exact hq))⟩

theorem empirical_zero (p : ProbDist E ℝ) [NeZero N] {w : Fin N → E}
    (h : (p.iid N) w ≠ 0) {e : E} (he : p e = 0) : ProbDist.empirical w e = 0 := by
  classical
  have hv (i : Fin N) : w i ≠ e := by
    intro hwe
    apply h
    rw [ProbDist.iid_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hwe,he])
  simp [ProbDist.empirical,ProbDist.map_apply,hv]

theorem empirical_support (p : ProbDist E ℝ) :
    ∃ δ > 0, ∀ (N : ℕ) [NeZero N] (w : Fin N → E), (p.iid N) w ≠ 0 →
      dist (ProbDist.empirical w).prob p.prob < δ → SameSupport (ProbDist.empirical w) p := by
  obtain ⟨δ,hδ,h⟩ := support_radius p
  exact ⟨δ,hδ,fun _ _ w hw hl e =>
    ⟨h _ (by rwa [dist_comm]) e,empirical_zero p hw⟩⟩

/-- Decide from the empirical law. The answer at sample size zero
is immaterial. -/
def decideFrequencies [Nonempty A] (D : ℕ → ProbDist E ℝ → A) : Procedure E A :=
  fun n => if hn : n = 0 then Rule.pure (fun _ => Classical.arbitrary A)
    else
      let : NeZero n := ⟨hn⟩
      Rule.pure (fun w => D n (ProbDist.empirical w))

theorem decideFrequencies_bound [Nonempty A] [NeZero N]
    {D : ℕ → ProbDist E ℝ → A} {p : ProbDist E ℝ} {a : A}
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (h : ∀ w : Fin N → E, (p.iid N) w ≠ 0 → dist (ProbDist.empirical w).prob p.prob < r →
      D N (ProbDist.empirical w) = a) :
    1 - errorBound E N r ≤ (decideFrequencies D N).response p.prob a := by
  have hb := (decideFrequencies D N).accuracy_on_support p a hr (m := 1)
    (fun w hw hl => by simp [decideFrequencies,NeZero.ne N,Rule.pure,h w hw hl])
  simpa using hb

end Rati.Learning.Classification
