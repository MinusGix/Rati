/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LabelRecovery

/-! # When the limit of a learning process is a label

A refining sequence has a deterministic limit exactly when the
label separates asymptotically distinguishable classes and every
finite experiment is constant within a class. Its limiting mutual
information is then just the entropy of that label.

Without refinement the corresponding condition inside a label
class is convergence of the pairwise total variations to zero.
In the intermediate regime we can retain the observation and
attach the label at exactly the cost of recovering the label alone.
Comparison after attachment separates over the label classes.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Set Filter
open scoped Topology

variable {Θ Y Z A : Type*} [Fintype Y] [Fintype Z] [Fintype A] [DecidableEq A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {f : Θ → A} {ε : ℝ}
variable [Fintype Θ] [Nonempty Θ] [Nonempty A]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  {F : ∀ n, Channel Θ (I n) ℝ}

omit [Fintype Θ] [Nonempty A] in
theorem ofDet_dominates_iff :
    (Channel.ofDet f).BlackwellDominates K ↔ ∀ x y, f x = f y → K x = K y := by
  classical
  constructor
  · rintro ⟨G, rfl⟩ x y h
    ext a
    simp [comp_apply, ite_mul, h]
  intro h
  let g (a : A) := if ha : ∃ x, f x = a then ha.choose else Classical.arbitrary Θ
  have hg (x : Θ) : f (g (f x)) = f x := by
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    dsimp only [g]
    rw [dite_eq_left hx]
    exact hx.choose_spec
  refine ⟨⟨fun a => K (g a)⟩, ?_⟩
  ext x y
  simp [comp_apply, ite_mul, h _ _ (hg x)]

omit [Nonempty Θ] [Nonempty A] in
theorem info_ofDet (π : ProbDist Θ ℝ) (f : Θ → A) :
    mutualInfo π (Channel.ofDet f) = entropy (π.map f) := by
  have hm : (Channel.ofDet (R := ℝ) f).marginal π = π.map f := by
    ext a
    simp [mul_ite, eq_comm]
  rw [mutualInfo_rows, hm, entropy]
  have he (x : Θ) : klDiv (Channel.ofDet f x) (π.map f) = -Real.log (π.map f (f x)) := by
    rw [klDiv, Finset.sum_eq_single (f x)]
    · simp only [ofDet_apply, ite_true, one_mul, one_div, Real.log_inv]
    · intro b _ hb
      rw [ofDet_apply, ite_eq_right hb, zero_mul]
    simp
  simp_rw [he]
  have ht (a : A) : Real.negMulLog (π.map f a) =
      ∑ x, if f x = a then π x * -Real.log (π.map f a) else 0 := by
    conv_lhs => rw [Real.negMulLog, neg_mul, ← mul_neg]
    nth_rw 1 [ProbDist.map_apply]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
  simp_rw [ht]
  rw [Finset.sum_comm]
  simp

theorem Refining.label_limit_iff (h : Refining F) :
    LimitExperiment F (Channel.ofDet f) ↔
      (∀ x y, f x = f y → ∀ n, F n x = F n y) ∧
      (∀ x y, f x ≠ f y → Tendsto (fun n => tvDist (F n x) (F n y)) atTop (𝓝 1)) := by
  refine ⟨fun ha => ⟨fun x y he n => ofDet_dominates_iff.mp (ha.dominates h n) x y he,
    label_recovery_iff.mp ha.to_limit⟩, fun ha => ⟨label_recovery_iff.mpr ha.2, ?_⟩⟩
  have hu (n) : (Channel.ofDet f).BlackwellDominates (F n) :=
    ofDet_dominates_iff.mpr fun x y he => ha.1 x y he n
  exact tendsto_const_nhds.congr fun n => (deficiency_zero.mpr (hu n)).symm

theorem LimitExperiment.label_info (h : LimitExperiment F (Channel.ofDet f))
    (π : ProbDist Θ ℝ) :
    Tendsto (fun n => mutualInfo π (F n)) atTop (𝓝 (entropy (π.map f))) := by
  rw [← info_ofDet]
  exact h.info π



/-! ## Keeping the observation when decoding a label -/

section Attachment

/-- The label and the entire original observation. -/
def withLabel (K : Channel Θ Y ℝ) (f : Θ → A) := (Channel.ofDet f).prod K

omit [Fintype Θ] [Nonempty Θ] [Nonempty A] [DecidableEq A] in
theorem attached_row [DecidableEq Y] (G : Channel Y A ℝ) (K : Channel Θ Y ℝ)
    (x : Θ) (a : A) (y : Y) :
    ((G.prod Channel.id).comp K) x (a, y) = K x y * G y a := by
  simp [comp_apply, Channel.id, mul_ite]

omit [Fintype Θ] [Nonempty Θ] [Nonempty A] in
/-- A decoder can always retain its input. The total variation
cost is exactly the label error, even for a randomized decoder. -/
theorem attached_error [DecidableEq Y] (G : Channel Y A ℝ) (K : Channel Θ Y ℝ)
    (f : Θ → A) (x : Θ) :
    tvDist (K.withLabel f x) ((G.prod Channel.id).comp K x) =
      tvDist (Channel.ofDet f x) (G.comp K x) := by
  have he := sum_min_eq_one_sub_tvDist (K.withLabel f x) ((G.prod Channel.id).comp K x)
  rw [Fintype.sum_prod_type, Finset.sum_comm] at he
  have hs (y : Y) : (∑ a, min (K.withLabel f x (a, y)) ((G.prod Channel.id).comp K x (a, y))) =
      K x y * G y (f x) := by
    rw [Finset.sum_eq_single (f x)]
    · rw [attached_row, withLabel, prod_apply, ofDet_apply]
      simp only [ite_true, one_mul]
      exact min_eq_right (mul_le_of_le_one_right ((K x).nonneg _) ((G y).le_one _))
    · intro a _ ha
      rw [withLabel, prod_apply, ofDet_apply]
      simp only [ite_eq_right ha, zero_mul]
      exact min_eq_left (((G.prod Channel.id).comp K x).nonneg _)
    simp
  simp only [hs] at he
  change _ = tvDist (ProbDist.dirac (f x)) _
  rw [tvDist_point, comp_apply]
  linarith only [he]

omit [Fintype Θ] [Nonempty Θ] [Nonempty A] in
theorem simulates_withLabel_iff :
    K.Simulates (K.withLabel f) ε ↔ K.Simulates (Channel.ofDet f) ε := by
  constructor
  · intro h
    have hd : (K.withLabel f).BlackwellDominates (Channel.ofDet f) :=
      prod_blackwellDominates_fst _ _
    simpa only [add_zero] using h.trans (simulates_zero.mpr hd)
  classical
  rintro ⟨G, hg⟩
  exact ⟨G.prod Channel.id, fun x => (attached_error G K f x).trans_le (hg x)⟩

theorem deficiency_withLabel [Nonempty Y] (K : Channel Θ Y ℝ) (f : Θ → A) :
    K.deficiency (K.withLabel f) = K.deficiency (Channel.ofDet f) := by
  apply le_antisymm
  · exact simulates_iff_deficiency.mp (simulates_withLabel_iff.mpr (best_simulation _ _).1)
  exact simulates_iff_deficiency.mp (simulates_withLabel_iff.mp (best_simulation _ _).1)

omit [Fintype Θ] [Nonempty Θ] [Nonempty A] in
theorem tv_with_label (p q : ProbDist Y ℝ) (a : A) :
    tvDist ((ProbDist.dirac a).prod p) ((ProbDist.dirac a).prod q) = tvDist p q := by
  simp only [tvDist, Fintype.sum_prod_type, ProbDist.prod_apply, ProbDist.dirac_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  simp

/-- A simulator that can read the label. -/
def byLabel (G : A → Channel Y Z ℝ) : Channel (A × Y) (A × Z) ℝ :=
  ⟨fun ay => (ProbDist.dirac ay.1).prod (G ay.1 ay.2)⟩

omit [Fintype Θ] [Nonempty Θ] [Nonempty A] in
theorem byLabel_comp (K : Channel Θ Y ℝ) (G : A → Channel Y Z ℝ) (f : Θ → A) (x : Θ) :
    (byLabel G).comp (K.withLabel f) x =
      (ProbDist.dirac (f x)).prod ((G (f x)).comp K x) := by
  ext ⟨a, z⟩
  simp only [comp_apply, Fintype.sum_prod_type, withLabel, prod_apply, ofDet_apply, byLabel,
    ProbDist.prod_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp [Finset.mul_sum]
  · intro b _ hb
    simp [hb]
  simp

omit [Fintype Θ] [Nonempty Θ] [Nonempty A] in
theorem from_label_iff :
    (K.withLabel f).Simulates L ε ↔
      ∀ a, ∃ G : Channel Y Z ℝ, ∀ x, f x = a → tvDist (L x) (G.comp K x) ≤ ε := by
  constructor
  · rintro ⟨G, hg⟩ a
    refine ⟨⟨fun y => G (a, y)⟩, fun x hx => ?_⟩
    have he : (⟨fun y => G (a, y)⟩ : Channel Y Z ℝ).comp K x =
        G.comp (K.withLabel f) x := by
      ext z
      simp only [comp_apply, Fintype.sum_prod_type, withLabel, prod_apply, ofDet_apply, hx]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [hb]
      simp
    rw [he]
    exact hg x
  intro h
  choose G hg using h
  refine ⟨⟨fun ay => G ay.1 ay.2⟩, fun x => ?_⟩
  have he : (⟨fun ay => G ay.1 ay.2⟩ : Channel (A × Y) Z ℝ).comp (K.withLabel f) x =
      (G (f x)).comp K x := by
    ext z
    simp only [comp_apply, Fintype.sum_prod_type, withLabel, prod_apply, ofDet_apply]
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro b _ hb
      simp [hb]
    simp
  rw [he]
  exact hg _ _ rfl

omit [Fintype Θ] [Nonempty Θ] [Nonempty A] in
/-- With equal labels on both experiments one can compare the
residual experiments separately, one simulator per label. -/
theorem withLabel_iff :
    (K.withLabel f).Simulates (L.withLabel f) ε ↔
      ∀ a, ∃ G : Channel Y Z ℝ, ∀ x, f x = a → tvDist (L x) (G.comp K x) ≤ ε := by
  constructor
  · intro h
    have hd : (L.withLabel f).BlackwellDominates L := prod_blackwellDominates_snd _ _
    exact from_label_iff.mp (by simpa only [add_zero] using h.trans (simulates_zero.mpr hd))
  intro h
  choose G hg using h
  refine ⟨byLabel G, fun x => ?_⟩
  rw [byLabel_comp]
  exact (tv_with_label _ _ (f x)).trans_le (hg _ _ rfl)

theorem deficiency_conditional [Nonempty Y] [Nonempty Z] (K : Channel Θ Y ℝ)
    (L : Channel Θ Z ℝ) (f : Θ → A) :
    (K.withLabel f).deficiency (L.withLabel f) = (K.withLabel f).deficiency L := by
  apply le_antisymm
  · exact simulates_iff_deficiency.mp (withLabel_iff.mpr
      (from_label_iff.mp (best_simulation _ _).1))
  exact simulates_iff_deficiency.mp (from_label_iff.mpr
    (withLabel_iff.mp (best_simulation _ _).1))


/-- For the directed comparison only the source's label error
is needed. The target label need not be recoverable at all. -/
theorem conditional_bounds [Nonempty Y] [Nonempty Z] (K : Channel Θ Y ℝ)
    (L : Channel Θ Z ℝ) (f : Θ → A) :
    (K.withLabel f).deficiency (L.withLabel f) ≤ K.deficiency L ∧
    K.deficiency L ≤ K.deficiency (ofDet f) + (K.withLabel f).deficiency (L.withLabel f) := by
  rw [deficiency_conditional]
  exact ⟨deficiency_mono (prod_blackwellDominates_snd _ _) (BlackwellDominates.refl _),
    by rw [← deficiency_withLabel K f]; exact deficiency_triangle _ _ _⟩

omit [Nonempty A] [Nonempty Θ] [Fintype Θ] in
/-- In a class whose state is known exactly, any observation can
be synthesized. Else it suffices to compare the specified rows. -/
theorem approximate_by_rows {L' : Channel Θ Y ℝ} (hε : 0 ≤ ε)
    (same : ∀ x y, x ≠ y → f x = f y → tvDist (L' x) (K x) ≤ ε) :
    (K.withLabel f).Simulates (L'.withLabel f) ε := by
  classical
  refine withLabel_iff.mpr fun a => ?_
  by_cases h : ∃ x, f x = a ∧ ∀ y, f y = a → y = x
  · obtain ⟨x, hx, he⟩ := h
    refine ⟨⟨fun _ => L' x⟩, fun y hy => ?_⟩
    rw [he y hy]
    have hg : (⟨fun _ => L' x⟩ : Channel Y Y ℝ).comp K x = L' x := by
      ext z
      simp [← Finset.sum_mul, (K x).sum_eq_one]
    rw [hg, tvDist_self]
    exact hε
  refine ⟨Channel.id, fun x hx => ?_⟩
  rw [id_comp]
  by_contra hn
  exact h ⟨x, hx, fun y hy => by_contra fun he => hn (same x y (Ne.symm he) (hx.trans hy.symm))⟩

/-- An experiment with an attached label and approximated rows
can replace the original experiment at any bounded decision.
There is no approximation requirement on singleton classes. -/
theorem replacement [Nonempty Y] {L' : Channel Θ Y ℝ} (hε : 0 ≤ ε)
    (same : ∀ x y, x ≠ y → f x = f y → tvDist (L' x) (K x) ≤ ε) :
    K.deficiency (L'.withLabel f) ≤ K.deficiency (ofDet f) + ε ∧
      (L'.withLabel f).deficiency K ≤ ε := by
  constructor
  · refine (deficiency_triangle K (K.withLabel f) _).trans ?_
    rw [deficiency_withLabel]
    exact add_le_add le_rfl (simulates_iff_deficiency.mp (approximate_by_rows hε same))
  rw [← deficiency_conditional]
  exact simulates_iff_deficiency.mp (approximate_by_rows hε fun x y hxy he =>
    (tvDist_symm _ _).trans_le (same x y hxy he))

end Attachment

section GeneralLimit

omit [Nonempty A] in
/-- Simulation from a label at vanishing error asks for collapse
of rows inside each class. The sequence need not refine. -/
theorem from_label_limit_iff :
    Tendsto (fun n => (ofDet f).deficiency (F n)) atTop (𝓝 0) ↔
      ∀ x y, f x = f y → Tendsto (fun n => tvDist (F n x) (F n y)) atTop (𝓝 0) := by
  constructor
  · intro h x y hxy
    have ht := h.const_mul 2
    rw [mul_zero] at ht
    refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_) ht
    have hg := ((best_simulation (ofDet f) (F n)).1 :
      (ofDet f).Simulates (F n) _).row_separation x y
    have he : (ofDet f : Channel Θ A ℝ) x = ofDet f y := congrArg ProbDist.dirac hxy
    rwa [he, tvDist_self, zero_add] at hg
  intro h
  classical
  let rep (a : A) := if ha : ∃ x, f x = a then ha.choose else Classical.arbitrary Θ
  have hr (x : Θ) : f x = f (rep (f x)) := by
    dsimp only [rep]
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    rw [dite_eq_left hx]
    exact hx.choose_spec.symm
  have ht (x : Θ) := h x _ (hr x)
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun _ => hb.trans_le deficiency_nonneg,
    fun ε hε => ?_⟩
  filter_upwards [eventually_all.mpr fun x => (ht x).eventually_lt_const (half_pos hε)]
    with n hn
  refine lt_of_le_of_lt (simulates_iff_deficiency.mp ?_) (half_lt_self hε)
  refine ⟨⟨fun a => F n (rep a)⟩, fun x => ?_⟩
  have he : (⟨fun a => F n (rep a)⟩ : Channel A (I n) ℝ).comp (ofDet f) x =
      F n (rep (f x)) := ProbDist.dirac_bind _ _
  rw [he]
  exact (hn x).le

theorem limit_iff_label :
    LimitExperiment F (Channel.ofDet f) ↔
      (∀ x y, f x ≠ f y → Tendsto (fun n => tvDist (F n x) (F n y)) atTop (𝓝 1)) ∧
      (∀ x y, f x = f y → Tendsto (fun n => tvDist (F n x) (F n y)) atTop (𝓝 0)) := by
  rw [← label_recovery_iff, ← from_label_limit_iff]
  exact ⟨fun g => ⟨g.to_limit, g.from_limit⟩, fun g => ⟨g.1, g.2⟩⟩

end GeneralLimit

end Rati.Learning.Channel
