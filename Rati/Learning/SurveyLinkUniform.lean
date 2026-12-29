/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SurveyLink

/-!
# Uniform recovery by predetermined tests over unreliable links

At a fixed precision ask whether each record has a given prefix.
Assign enough combined signal to every prefix and fit the table of
estimated frequencies. Each person transmits a deterministic bit.
-/

noncomputable section
namespace Rati.Learning.Panel.Survey
open Filter Set Classification
open scoped Topology

open BinaryLink

variable {Θ D : Type*} {E : ℕ → Type*} [∀ k, Fintype (E k)] [∀ k, DecidableEq (E k)]
    {P : Design Θ E} {F : Θ → D} {n : ℕ → ℕ}

theorem prefix_yes (P : Design Θ E) {k l : ℕ} (h : k ≤ l) (x : Θ) (a : E k) :
    (P.law l x).map (fun y => decide (P.take h y = a)) true = P.law k x a := by
  rw [← P.truncate h x]
  simp [ProbDist.map_apply]

variable [MetricSpace D] [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]

theorem link_exponential (h : IdentifiedAlong P F n) (hc : Regular P) (hf : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k, (∀ᶠ i in atTop, k ≤ n i) ∧ ∃ r ∈ Ioc (0 : ℝ) 1,
      ∀ l ≥ k, ∀ L : ℕ, 0 < L → ∀ {m : ℕ} {Q Y : Type*} [Fintype Q] [Fintype Y],
        Fintype.card (E k) ≤ Fintype.card Q → ∀ (K : Fin m → Channel Bool Y ℝ),
        Fintype.card (E k) * ((L : ℝ) + 1) ≤ total K → ∃ s : Plan (E l) Q Y D m, ∀ x,
        (s.transmit K (P.law l x)).chance
          (fun w => ε ≤ dist (s.decode w) (F x)) ≤ errorBound (E k) L r := by
  obtain ⟨k, a, r, hr, gap⟩ := h.gap hc hf hε
  refine ⟨k, a, r, hr, fun l hl L hL m Q Y _ _ hq K u => ?_⟩
  have : Nonempty (E k) := P.nonempty k
  obtain ⟨q, hq'⟩ := allocate K u
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hq
  let b (a : E k) (y : E l) := decide (P.take hl y = a)
  let s : Plan (E l) Q Y D m :=
    ⟨b ∘ Function.invFun e, e ∘ q,
      fun w => F (hc.exists_fit_table k (estimate K q w)).choose⟩
  refine ⟨s, fun x => ?_⟩
  let p (a : E k) := (P.law l x).map (b a)
  have he : s.transmit K (P.law l x) = receive K q p := by
    simp only [Plan.transmit, receive, s, p, Function.comp_apply,
      Function.leftInverse_invFun e.injective _]
  rw [he]
  have u' := enough K q p hr hL hq'
  have hp : (fun i => p i true) = (P.law k x).prob := funext (prefix_yes P hl x)
  rw [hp] at u'
  refine (ProbDist.chance_mono _ ?_).trans u'
  intro w hw
  exact le_of_not_gt fun t => hw.not_gt (hc.fit_close gap t)

variable {N : ℕ → ℕ} {Q Y : ℕ → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (Y i)] {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}

theorem link_uniform (h : IdentifiedAlong P F n) (hc : Regular P) (hf : Continuous F)
    (hq : Tendsto (fun i => Fintype.card (Q i)) atTop atTop)
    (hs : Tendsto (fun i => total (K i)) atTop atTop) :
    Local P F n Q K := by
  let _ : Nonempty D := ⟨F (Classical.arbitrary Θ)⟩
  apply Experiments.uniform_select_law (J := fun i => Plan (E (n i)) (Q i) (Y i) D (N i))
    (fun i s x => s.transmit (K i) (P.law (n i) x)) (fun _ s => s.decode)
  intro ε hε
  obtain ⟨k, a, r, hr, e⟩ := link_exponential h hc hf hε
  obtain ⟨L, hL, b⟩ := ((eventually_gt_atTop 0).and
    ((errorBound_tendsto (E k) hr.1).eventually (gt_mem_nhds hε))).exists
  filter_upwards [a, hq.eventually (eventually_ge_atTop (Fintype.card (E k))),
    hs.eventually (eventually_ge_atTop (Fintype.card (E k) * ((L : ℝ) + 1)))] with i l t u
  obtain ⟨s, a⟩ := e _ l L hL t (K i) u
  exact ⟨s, fun x => (a x).trans b.le⟩

/-- Even a joint sender with feedback cannot lower the consistency
threshold. For arbitrary local lists growing in size this statement
also covers deterministic bit selection from one record at a time. -/
theorem central_iff (hc : Regular P) (hf : Continuous F) (hi : (range F).Infinite) :
    Central K (P.experiments n N) F ↔
      IdentifiedAlong P F n ∧ Tendsto (fun i => total (K i)) atTop atTop := by
  constructor
  · intro h
    obtain ⟨R, hr⟩ := h.raw
    have g : Consistent P F (n := n) (N := N) R := hr
    exact ⟨g.along, h.grows hi⟩
  rintro ⟨h, hs⟩
  have hq : Tendsto (fun i => Fintype.card (Fin (i + 1))) atTop atTop := by
    simp only [Fintype.card_fin]
    exact tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  exact (link_uniform h hc hf hq hs).sent.central

theorem local_iff (hc : Regular P) (hf : Continuous F) (hi : (range F).Infinite)
    (hq : Tendsto (fun i => Fintype.card (Q i)) atTop atTop) :
    Local P F n Q K ↔ Central K (P.experiments n N) F := by
  refine ⟨fun h => h.sent.central, fun h => ?_⟩
  obtain ⟨a, b⟩ := (central_iff hc hf hi).mp h
  exact link_uniform a hc hf hq b

end Rati.Learning.Panel.Survey
