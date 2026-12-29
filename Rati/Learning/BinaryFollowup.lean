/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryCommon

/-!
# Choosing a common follow-up question after a pilot group

Both groups have the same individual record law. The links can differ. The
second choice sees the transmitted replies from the first group.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments

variable {Θ D E : Type*} [MetricSpace D] [MetricSpace E] {Y U : ℕ → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)] {N M : ℕ → ℕ}
    {L : ∀ i, Fin (M i) → Channel Bool (Y i) ℝ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {p : Sequence Θ U}
    {f : Θ → D} {g : D → Θ → E} {F : Θ → E}

/-- Split the error probability between the first and the conditional second stage. -/
theorem joint_error {A B : Type*} [Fintype A] [Fintype B]
    (p : ProbDist A ℝ) (q : A → ProbDist B ℝ) (bad : A → Prop) (e : A × B → Prop)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ a, ¬ bad a → (q a).chance (fun b => e (a, b)) ≤ r) :
    (Channel.joint p ⟨q⟩).chance e ≤ p.chance bad + r := by
  classical
  have eq : (Channel.joint p ⟨q⟩).chance e =
      p.expect (fun a => (q a).chance (fun b => e (a, b))) := by
    simp only [ProbDist.chance, ProbDist.expect, Fintype.sum_prod_type,
      Channel.joint_apply, Finset.mul_sum, mul_assoc]
  rw [eq, ← p.expect_const r]
  unfold ProbDist.chance
  rw [← ProbDist.expect_add]
  apply p.expect_mono
  intro a
  split
  · apply le_trans _ (le_add_of_nonneg_right hr)
    rw [← (q a).expect_const 1]
    exact (q a).expect_mono fun _ => by split <;> norm_num
  next hn =>
    rw [zero_add]
    exact h a hn

/-- Two independent groups with the same individual record law.
The researcher can use the first group's noisy replies to choose a
single question for the entire second group. -/
def followup {A B : Type*} [Fintype A] [Fintype B] {n m : ℕ}
    (L : Fin n → Channel Bool B ℝ) (T : Fin m → Channel Bool B ℝ) (P : ProbDist A ℝ)
    (a : Channel A Bool ℝ) (b : (Fin n → B) → Channel A Bool ℝ) :=
  Channel.joint (replies L (P.bind a.kernel)) ⟨fun w => replies T (P.bind (b w).kernel)⟩

/-- A single feedback symbol selects a common second question.
The final decoder can use all replies, including the first group's. -/
def TwoRounds (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (L : ∀ i, Fin (M i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U)
    (I : ℕ → Type*) (F : Θ → E) :=
  ∃ (a : ∀ i, Channel (U i) Bool ℝ)
    (b : ∀ i, I i → Channel (U i) Bool ℝ) (q : ∀ i, (Fin (N i) → Y i) → I i),
    Estimable (fun i x => followup (K i) (L i) (p i x) (a i) (b i ∘ q i)) F

/-- Choose a single score using an initial estimate.
There is no need for simultaneous accuracy over a growing family of
second-group scores. At fixed precision only a finite set is used. -/
theorem OneUniform.followup [Nonempty Θ] {I : ℕ → Type*} [∀ i, Nonempty (I i)]
    [∀ i, Fintype (I i)] (h : OneUniform K p f)
    (hc : IsCompact (range f)) (hu : ∀ z, OneUniform L p (g z))
    (he : ∀ z x, dist (g z x) (F x) ≤ dist z (f x))
    (hi : Tendsto (fun i => Fintype.card (I i)) atTop atTop) : TwoRounds K L p I F := by
  classical
  obtain ⟨a, R, hr⟩ := h
  let W (i) := Fin (N i) → Y i
  let V (i) := Fin (M i) → Y i
  let J (i) := ((I i → Channel (U i) Bool ℝ) × (W i → I i)) × (W i × V i → E)
  let _ : ∀ i, Nonempty (J i) :=
    fun i => ⟨⟨fun _ => Channel.ofDet fun _ => false, fun _ => Classical.arbitrary (I i)⟩,
      fun _ => F (Classical.arbitrary Θ)⟩
  let A (i : ℕ) (j : J i) (x) :=
    BinaryLink.followup (K i) (L i) (p i x) (a i) (j.1.1 ∘ j.1.2)
  suffices ∃ b : ∀ i, J i, Uniform (fun i => A i (b i)) F (fun i => (b i).2) by
    obtain ⟨b, hb⟩ := this
    exact ⟨a, fun i => (b i).1.1, fun i => (b i).1.2, _, hb⟩
  apply uniform_select_law A (fun _ j => j.2)
  intro ε hε
  have he₂ := half_pos hε
  have he₈ : 0 < ε / 8 := by positivity
  obtain ⟨s, _, hs, cover⟩ := hc.finite_cover_balls he₈
  have point (x) : ∃ u : s, dist (f x) u.val < ε / 8 := by
    obtain ⟨u, hu, e⟩ := mem_iUnion₂.mp (cover (mem_range_self x))
    exact ⟨⟨u, hu⟩, e⟩
  have hn : s.Nonempty := by
    obtain ⟨u, _⟩ := point (Classical.arbitrary Θ)
    exact ⟨_, u.property⟩
  have fit (z : D) : ∃ u : s, ∀ w : s, dist z u.val ≤ dist z w.val := by
    obtain ⟨u, hu, hb⟩ := hs.isCompact.exists_isMinOn hn
      ((continuous_const (y := z)).dist continuous_id).continuousOn
    exact ⟨⟨u, hu⟩, fun w => hb w.property⟩
  choose j hj using fit
  let _ := hs.fintype
  choose b d hd using fun u : s => show ∃ (b : ∀ i, Channel (U i) Bool ℝ) (R : Rule V E),
    Uniform (fun i x => replies (L i) ((p i x).bind (b i).kernel)) (g u.val) R from hu u.val
  have ok := eventually_all.mpr fun u => hd u _ he₂ _ he₂
  filter_upwards [hr _ he₈ _ he₂, ok,
    hi.eventually (eventually_ge_atTop (Fintype.card s))] with i ha hb hi'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hi'
  let key (w : W i) := j (R i w)
  let b' := Function.extend e (fun u => b u i) (fun _ => Channel.ofDet fun _ => false)
  refine ⟨⟨⟨b', e ∘ key⟩, fun w => d (key w.1) i w.2⟩, fun x => ?_⟩
  have hq : b' ∘ (e ∘ key) = fun w => b (key w) i := by
    funext w
    simp [b', e.injective.extend_apply]
  dsimp only [A]
  rw [hq]
  refine (joint_error _ _ (fun w => ε / 8 ≤ dist (R i w) (f x)) _ he₂.le ?_).trans ?_
  · intro w hw
    obtain ⟨u, hfx⟩ := point x
    have hz : dist (key w).val (f x) < ε / 2 := by
      have le := hj (R i w) u
      have e := dist_triangle (key w).val (R i w) (f x)
      rw [dist_comm (key w).val (R i w)] at e
      unfold key at e ⊢
      linarith only [le, e, hfx, (lt_of_not_ge hw), hε, dist_triangle (R i w) (f x) u.val]
    refine (ProbDist.chance_mono _ ?_).trans (hb (key w) x)
    intro y hy
    change ε ≤ dist (d (key w) i y) (F x) at hy
    change ε / 2 ≤ dist (d (key w) i y) (g (key w).val x)
    linarith only [hy, dist_triangle (d (key w) i y) (g (key w).val x) (F x),
      (he _ x).trans_lt hz]
  exact (add_le_add_left (ha x) _).trans_eq (add_halves ε)

end Rati.Learning.BinaryLink
