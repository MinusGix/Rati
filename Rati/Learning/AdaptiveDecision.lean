/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LocalSeparation

/-!
# One deterministic decision for all locally constant answers

In addition to the uniform problem at the current stage, honor
every ball with constant answer on its support when the observation
is less than halfway from the center to its boundary. Among two
such requirements, the larger ball controls both centers.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}

def Stable (K : Channel Θ E ℝ) (f : Θ → A) (θ : Θ) (d : ℝ) : Prop :=
  ∀ u, SameSupport (K θ) (K u) → dist (K θ).prob (K u).prob < d + d → f θ = f u

private def Request (K : Channel Θ E ℝ) (f : Θ → A) (s : Set Θ) (r : ℝ)
    (q : ProbDist E ℝ) (θ : Θ) : Prop :=
  SameSupport q (K θ) ∧ ∃ d ≥ r, dist q.prob (K θ).prob < d ∧
    (Stable K f θ d ∨ (θ ∈ s ∧ d = r))

private theorem stable_agree {q : ProbDist E ℝ} {θ u : Θ} {d e : ℝ}
    (hθ : SameSupport q (K θ)) (hu : SameSupport q (K u))
    (lθ : dist q.prob (K θ).prob < d) (lu : dist q.prob (K u).prob < e)
    (he : e ≤ d) (h : Stable K f θ d) : f θ = f u := by
  refine h u (fun i => (hθ i).symm.trans (hu i)) ?_
  rw [dist_comm] at lθ
  exact (dist_triangle _ q.prob _).trans_lt (add_lt_add lθ (lu.trans_le he))

private theorem request_agree {s : Set Θ} {r : ℝ} {q : ProbDist E ℝ} {θ u : Θ}
    (h : ∀ v ∈ s, ∀ w ∈ s, dist q.prob (K v).prob < r →
      dist q.prob (K w).prob < r → f v = f w)
    (ha : Request K f s r q θ) (hb : Request K f s r q u) : f θ = f u := by
  obtain ⟨ht,d,hd,lt,st⟩ := ha
  obtain ⟨hu,e,he,lu,su⟩ := hb
  rcases st with st | ⟨ht',rfl⟩ <;> rcases su with su | ⟨hu',rfl⟩
  · rcases le_total e d with l | l
    · exact stable_agree ht hu lt lu l st
    exact (stable_agree hu ht lu lt l su).symm
  · exact stable_agree ht hu lt lu hd st
  · exact (stable_agree hu ht lu lt he su).symm
  exact h θ ht' u hu' lt lu

/-- The first guarantee works at each parameter for any prescribed
vanishing tolerance. The second is valid simultaneously for every
larger radius at which that answer is stable. -/
theorem Learnable.adaptive [Nonempty A] (h : Learnable K f)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∃ D : ℕ → ProbDist E ℝ → A, ∀ θ, ∀ᶠ n in atTop, ∀ q : ProbDist E ℝ,
      SameSupport q (K θ) →
        (dist q.prob (K θ).prob < r n → D n q = f θ) ∧
        (∀ d ≥ r n, Stable K f θ d → dist q.prob (K θ).prob < d → D n q = f θ) := by
  classical
  have he := ((learnable_iff_beats K f).mp h).closedLists.exhaustible
  let a := Classical.arbitrary A
  refine he.diagonal (X := fun _ => ProbDist E ℝ → A) (fun _ _ => a)
    (fun n D θ => ∀ q : ProbDist E ℝ, SameSupport q (K θ) →
      (dist q.prob (K θ).prob < r n → D q = f θ) ∧
      (∀ d ≥ r n, Stable K f θ d → dist q.prob (K θ).prob < d → D q = f θ)) ?_
  intro s hs
  obtain ⟨δ,hδ,S,hc,hit⟩ := hs.neighborhood
  filter_upwards [hr.eventually_le_const hδ.1] with n hn
  have existsD (q : ProbDist E ℝ) : ∃ b, ∀ θ, Request K f s (r n) q θ → b = f θ := by
    by_cases hex : ∃ θ, Request K f s (r n) q θ
    · obtain ⟨θ,hθ⟩ := hex
      refine ⟨f θ,fun u hu => request_agree ?_ hθ hu⟩
      exact fun v hv w hw lv lw => Finset.card_le_one.mp (hc q) _
        (hit q ⟨v,hv⟩ (lv.trans_le hn)) _ (hit q ⟨w,hw⟩ (lw.trans_le hn))
    exact ⟨a,fun θ ht => (hex ⟨θ,ht⟩).elim⟩
  choose D hD using existsD
  exact ⟨D,fun θ hθ q hq => ⟨fun l => hD q θ ⟨hq,r n,le_rfl,l,.inr ⟨hθ,rfl⟩⟩,
    fun d hd hs' l => hD q θ ⟨hq,d,hd,l,.inl hs'⟩⟩⟩

end Rati.Learning.Classification
