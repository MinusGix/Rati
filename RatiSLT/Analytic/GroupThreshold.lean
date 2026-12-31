/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.GroupContact
import RatiSLT.Analytic.PathThreshold

/-!
# Permanent and recurrent selection of a union of singular basins

For each rival, the limiting margin of the union is obtained by
subtracting the distance from the rival's centered reference to the
convex hull of the members' centered references. This can be strictly
less than every pairwise width. Substituting the smallest pairwise
width can give the wrong permanence threshold.

A positive margin for every active rival gives permanent selection.
A negative margin for one rival suffices for every mass to recur.
At a zero margin, a rival displaces the entire group exactly when
its nearest face spans at most four score directions. The dimension
includes the radial direction. All claims refer to the true sum of
posterior weights, with converging or divergent prior charges allowed
when the indicated center bounds hold.
-/

noncomputable section

namespace Rati.SLT.Phase

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function SingularLearningTheory
open Stream.LIL

variable {I X Ω : Type*} [MeasurableSpace X] [Fintype I] [Nonempty I]
  {q : Measure X} [IsProbabilityMeasure q] {A : Finset I}

section Mass

variable {α : Type*} {l : Filter α} {F : α → I → ℝ} {j : I}

def logMassRatio (E : I → ℝ) (A : Finset I) (j : I) := log (mass E A / posterior E j)

theorem logMassRatio_eq (E : I → ℝ) (A : Finset I) (j : I) :
    logMassRatio E A j = Hull.aggregate (fun a : A => E j - E a) := by
  have he : mass E A / posterior E j = ∑ a : A, exp (E j - E a) := by
    rw [mass, Finset.sum_div, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [posterior_apply, posterior_apply,
      div_div_div_cancel_right₀ (partition_pos E).ne', ← exp_sub]
    congr 1
    ring
  rw [logMassRatio,he,Hull.aggregate]

theorem mass_bounds (E : I → ℝ) (A : Finset I) : mass E A ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.sum_nonneg fun _ _ => (posterior_pos _ _).le,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ => (posterior E).nonneg _)).trans_eq (posterior E).sum_eq_one⟩

theorem mass_one_of_outside (h : ∀ j ∉ A, Tendsto (fun n => posterior (F n) j) l (𝓝 0)) :
    Tendsto (fun n => mass (F n) A) l (𝓝 1) := by
  classical
  have hz := tendsto_finsetSum (a := fun _ => (0 : ℝ)) Aᶜ
    (fun j hj => h j (Finset.mem_compl.mp hj))
  rw [Finset.sum_const_zero] at hz
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  exact sub_eq_of_eq_add (((Finset.sum_add_sum_compl A (posterior (F n)).prob).trans
    (posterior (F n)).sum_eq_one).symm)

theorem exp_logMassRatio (E : I → ℝ) (hA : A.Nonempty) (j : I) :
    exp (logMassRatio E A j) = mass E A / posterior E j :=
  exp_log (div_pos (mass_pos E hA) (posterior_pos E j))

theorem loses_to_group (hA : A.Nonempty)
    (h : Tendsto (fun x => logMassRatio (F x) A j) l atTop) :
    Tendsto (fun x => posterior (F x) j) l (𝓝 0) := by
  have hu := tendsto_inv_atTop_zero.comp (tendsto_exp_atTop.comp h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun x => (posterior_pos _ _).le) fun x => ?_
  simp only [comp_apply, exp_logMassRatio _ hA, inv_div]
  rw [le_div_iff₀ (mass_pos _ hA)]
  exact mul_le_of_le_one_right (posterior_pos _ _).le (mass_bounds _ _).2

theorem loses_group (hA : A.Nonempty)
    (h : Tendsto (fun x => logMassRatio (F x) A j) l atBot) :
    Tendsto (fun x => mass (F x) A) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_exp_atBot.comp h) (fun x => (mass_pos _ hA).le) fun x => ?_
  rw [comp_apply, exp_logMassRatio _ hA, le_div_iff₀ (posterior_pos _ _)]
  exact mul_le_of_le_one_right (mass_pos _ hA).le
    ((posterior_le_odds _ j j).trans (by rw [sub_self, exp_zero]))

theorem slow_mass {F : ℕ → I → ℝ} (A : Finset I)
    (h : ∀ i, Slow (fun n => posterior (F n) i)) :
    Slow (fun n => mass (F n) A) := by
  simpa only [mass, Slow, Finset.sum_sub_distrib, Finset.sum_const_zero] using
    tendsto_finsetSum (a := fun _ => (0 : ℝ)) A fun i _ =>
      (show Tendsto _ _ _ from h i)

end Mass

end Rati.SLT.Phase

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function SingularLearningTheory
open Rati.SLT.Phase.Stream.LIL

variable {I X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  [Fintype I] [Nonempty I] {D : I → Basin q} {A : Finset I} {S : Set I}
  {i j : I} {b : ℕ → ℝ} {w : ℕ → I → ℝ} {δ : I → ℝ} {Xs : ℕ → Ω → X} {ω : Ω}

/-- The centered log likelihood of j against each group member. -/
def groupScores (D : I → Basin q) (A : Finset I) (j : I) (a : A) :=
  (D j).refScore (D a)

def groupWidth (D : I → Basin q) (A : Finset I) (j : I) :=
  Hull.width q (groupScores D A j)

def groupRank (D : I → Basin q) (A : Finset I) (j : I) :=
  Hull.contactRank q (groupScores D A j)

/-- The group eventually defeats the active rival. At equality the
rank of the closest face decides. -/
def safeAgainst (D : I → Basin q) (A : Finset I) (j : I) (d : ℝ) :=
  groupWidth D A j < d ∨ groupWidth D A j = d ∧ 5 ≤ groupRank D A j

/-- All active competitors have a common drift against the entire
group. Labels away from the active set pay a larger order. -/
structure GroupDrift (D : I → Basin q) (i : I) (A : Finset I) (b : ℕ → ℝ)
    (w : ℕ → I → ℝ) (S : Set I) (δ : I → ℝ) : Prop where
  member : i ∈ A
  active : ∀ a ∈ A, a ∈ S
  drift : ∀ j ∈ S, ∀ a ∈ A, Drift b
    ((D j).pairCenter (D a) b (fun n => w n j - w n a)) (δ j)
  pos : ∀ j ∈ S, j ∉ A → 0 < δ j
  far : ∀ j ∉ S, Tendsto (fun n => (D j).pairCenter (D i) b (fun l => w l j - w l i) n /
    (b n * radius n)) atTop atTop

/-- The event does not mention a schedule, choice of group or prior charges. -/
structure GroupPath (D : I → Basin q) (Xs : ℕ → Ω → X) (ω : Ω) : Prop where
  family : ∀ a, FamilyPath D a Xs ω
  score : ∀ j a, Score q ((D j).refScore (D a))
  hull : ∀ A j, Hull.Observed q (groupScores D A j)
    (vector (groupScores D A j) (fun k => Xs k ω))
  contact : ∀ A : Finset I, A.Nonempty → ∀ j, Hull.ContactLaw q (groupScores D A j)
    (vector (groupScores D A j) (fun k => Xs k ω))

omit [Fintype I] [Nonempty I] in
theorem group_path [Finite I] [MeasurableSpace Ω] {P : Measure Ω} (D : I → Basin q)
    (hiid : IsIIDSample q Xs P) (h₃ : ∀ j a, MemLp ((D j).contrast (D a)) 3 q) :
    ∀ᵐ ω ∂P, GroupPath D Xs ω := by
  have hs (j a : I) := (D j).refScore_score (D a)
    ((h₃ j a).mono_exponent (by norm_num))
  have hh (A : Finset I) (j : I) (a : A) : MemLp (groupScores D A j a) 3 q :=
    (h₃ j a).sub (memLp_const _)
  have hc (A : Finset I) (ha : A.Nonempty) (j : I) :
      ∀ᵐ ω ∂P, Hull.ContactLaw q (groupScores D A j)
        (vector (groupScores D A j) (fun k => Xs k ω)) := by
    let _ : Nonempty A := ha.to_subtype
    exact Hull.contact_law (fun a : A => hs j a) (hh A j) hiid
  filter_upwards [ae_all_iff.mpr fun a => family_path D hiid a (fun j _ => h₃ j a),
    ae_all_iff.mpr fun A : Finset I => ae_all_iff.mpr fun j => Hull.observed
      (fun a : A => hs j a) hiid (hh A j),ae_all_iff.mpr fun A =>
        ae_all_iff.mpr fun ha => ae_all_iff.mpr (hc A ha)] with ω h h' hc'
  exact ⟨h,hs,h',hc'⟩


/-- With any strict positive outside drifts, two moments suffice to
select the group at a prescribed date even if no member dominates. -/
theorem GroupDrift.dated [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (H : GroupDrift D i A b w S δ) (hb : Moderate b) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ j ∉ A, MemLp ((D j).contrast (D i)) 2 q) :
    Tendsto (fun x : ℕ × Ω => Phase.mass (chargedEnergy D Xs x.2 b w x.1) A)
      (inProbability P) (𝓝 1) := by
  apply mass_one_of_outside
  intro j hj
  apply posterior_tendsto_zero (i := i)
  simp_rw [charged_gap]
  by_cases he : j ∈ S
  · exact (D j).odds_positive (D i) hiid (h₂ j hj) hb
      (H.drift j he i H.member) (H.pos j he hj)
  exact (D j).odds_far (D i) hiid (h₂ j hj) hb (H.far j he)

namespace GroupPath

variable (H : GroupPath D Xs ω) (hb : Moderate b) (hD : GroupDrift D i A b w S δ)
include H hb hD

omit [Fintype I] [Nonempty I] in
theorem off_face (hj : j ∉ S) :
    Tendsto (fun n => chargedEnergy D Xs ω b w n j - chargedEnergy D Xs ω b w n i)
      atTop atTop := by
  have h : j ≠ i := fun he => hj (he.symm ▸ hD.active i hD.member)
  simp_rw [charged_gap]
  exact ((H.family i).pair j h).far hb (hD.far j hj)

omit [Fintype I] [Nonempty I] in
theorem comparisons (hj : j ∈ S) (ho : j ∉ A) :
    Hull.Comparisons b (vector (groupScores D A j) (fun k => Xs k ω))
      (fun n a => chargedEnergy D Xs ω b w n j - chargedEnergy D Xs ω b w n a) (δ j) := by
  intro a
  refine ⟨_,hD.drift j hj a a.2,?_⟩
  have he : j ≠ a := fun h => ho (h.symm ▸ a.2)
  simp_rw [charged_gap]
  exact ((H.family a).pair j he).follow _ _ hb

/-- The exact interval for the normalized empirical log odds of a
whole group against one active rival. -/
theorem interval [Nonempty A] (hj : j ∈ S) (ho : j ∉ A) :
    CompactTrace (fun n => logMassRatio (chargedEnergy D Xs ω b w n) A j /
      (b n * radius n)) (Icc (δ j - groupWidth D A j)
        (δ j + Hull.widest q (groupScores D A j))) := by
  simp_rw [logMassRatio_eq]
  exact (H.comparisons hb hD hj ho).interval (fun a : A => H.score j a) hb (H.hull A j).trace

theorem slow : Slow fun n => Phase.mass (chargedEnergy D Xs ω b w n) A := by
  apply slow_mass
  refine slow_posterior _ i (hD.active i hD.member) ?_ (fun j => H.off_face hb hD)
  intro j hj hji
  simp_rw [charged_gap]
  exact ((H.family i).pair j hji).steps _ _ hb (hD.drift j hj i hD.member).slow

theorem return_one :
    MapClusterPt 1 atTop (fun n => Phase.mass (chargedEnergy D Xs ω b w n) A) := by
  obtain ⟨φ,hφ,h⟩ := (H.family i).quiet
  apply MapClusterPt.of_comp hφ.tendsto_atTop
  suffices ht : Tendsto (fun n => Phase.mass (chargedEnergy D Xs ω b w (φ n)) A)
      atTop (𝓝 1) from ht.mapClusterPt
  apply mass_one_of_outside
  intro j hj
  apply posterior_tendsto_zero (i := i)
  by_cases he : j ∈ S
  swap
  · exact (H.off_face hb hD he).comp hφ.tendsto_atTop
  have hji : j ≠ i := fun e => hj (e.symm ▸ hD.member)
  simp_rw [charged_gap]
  exact ((H.family i).pair j hji).along_quiet hb (hD.drift j he i hD.member)
    (hD.pos j he hj) hφ.tendsto_atTop (h j)

/-- Complete two-sided answer at the actual, unscaled log odds. -/
theorem ranked_odds (hj : j ∈ S) (ho : j ∉ A) :
    let r := fun n => logMassRatio (chargedEnergy D Xs ω b w n) A j
    (Tendsto r atTop atTop ↔ safeAgainst D A j (δ j)) ∧
    (¬ safeAgainst D A j (δ j) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (r ∘ φ) atTop atBot) := by
  let _ : Nonempty A := ⟨⟨i,hD.member⟩⟩
  intro r
  have he := H.comparisons hb hD hj ho
  have hr := H.contact A ⟨i,hD.member⟩ j
  have ht : ¬ safeAgainst D A j (δ j) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (r ∘ φ) atTop atBot := by
    intro hn
    simp only [r, Function.comp_def, logMassRatio_eq]
    rcases (le_of_not_gt (fun h => hn (.inl h))).eq_or_lt with h|h
    · apply he.displacement hb
      rw [h]
      exact hr.displaces ((hD.pos j hj ho).trans_eq h)
        (le_of_not_gt fun h' => hn (.inr ⟨h.symm,h'⟩))
    exact he.escape (fun a : A => H.score j a) hb (H.hull A j).trace h
  refine ⟨⟨fun hp => by
    by_contra hn
    obtain ⟨φ,hφ,h⟩ := ht hn
    obtain ⟨_,he,hl⟩ := ((h.eventually_lt_atBot 0).and
      ((hp.comp hφ.tendsto_atTop).eventually_ge_atTop 0)).exists
    exact he.not_ge hl,?_⟩,ht⟩
  rintro (h|⟨h,h'⟩)
  · simp only [r,logMassRatio_eq]
    exact he.protect (fun a : A => H.score j a) hb (H.hull A j).trace h
  simp only [r,logMassRatio_eq]
  apply he.resistance hb
  rw [← h]
  exact hr.resists ((hD.pos j hj ho).trans_eq h.symm) h'

private theorem protect_all (hs : ∀ j ∈ S, j ∉ A → safeAgainst D A j (δ j)) :
    Tendsto (fun n => Phase.mass (chargedEnergy D Xs ω b w n) A) atTop (𝓝 1) := by
  apply mass_one_of_outside
  intro j ho
  by_cases hj : j ∈ S
  · exact loses_to_group (j := j) ⟨i,hD.member⟩
      ((H.ranked_odds hb hD hj ho).1.mpr (hs j hj ho))
  exact posterior_tendsto_zero (H.off_face hb hD hj)

/-- Protection is allowed to come from different members at different
dates. A single member with all the required margins need not exist. -/
theorem protect (hs : ∀ j ∈ S, j ∉ A → groupWidth D A j < δ j) :
    Tendsto (fun n => Phase.mass (chargedEnergy D Xs ω b w n) A) atTop (𝓝 1) :=
  H.protect_all hb hD fun j hj ho => .inl (hs j hj ho)

private theorem return_zero {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (ht : Tendsto (fun k => logMassRatio (chargedEnergy D Xs ω b w (φ k)) A j) atTop atBot) :
    CompactTrace (fun n => Phase.mass (chargedEnergy D Xs ω b w n) A) (Icc (0 : ℝ) 1) :=
  (H.slow hb hD).interval (fun _ => mass_bounds _ _)
    (MapClusterPt.of_comp hφ.tendsto_atTop
      (loses_group ⟨i,hD.member⟩ ht).mapClusterPt) (H.return_one hb hD)

/-- No exposure assumption. Every active competitor must either miss
the threshold or meet it at a contact of rank at least five. -/
theorem classification :
    let p := fun n => Phase.mass (chargedEnergy D Xs ω b w n) A
    let safe := ∀ j ∈ S, j ∉ A → safeAgainst D A j (δ j)
    (Tendsto p atTop (𝓝 1) ↔ safe) ∧ (¬ safe → CompactTrace p (Icc (0 : ℝ) 1)) := by
  intro p safe
  have he : ¬ safe → CompactTrace p (Icc (0 : ℝ) 1) := by
    intro hn
    unfold safe at hn
    push Not at hn
    obtain ⟨j,hj,ho,hh⟩ := hn
    obtain ⟨φ,hφ,ht⟩ := (H.ranked_odds hb hD hj ho).2 hh
    exact H.return_zero hb hD (j := j) hφ ht
  exact ⟨⟨fun hp => by
    by_contra hn
    exact zero_ne_one ((he hn).limit_iff.mp hp 0 (left_mem_Icc.mpr zero_le_one)),
    H.protect_all hb hD⟩,he⟩

/-- At equality the hypothesis concerns just the rival attaining
the cutoff. Strictly above the cutoff no extra geometry is needed. -/
theorem reversal (hj : j ∈ S) (ho : j ∉ A) (hf : δ j ≤ groupWidth D A j)
    (he : δ j = groupWidth D A j → ∃ a, Hull.Exposed q (groupScores D A j) a) :
    CompactTrace (fun n => Phase.mass (chargedEnergy D Xs ω b w n) A) (Icc (0 : ℝ) 1) := by
  let _ : Nonempty A := ⟨⟨i,hD.member⟩⟩
  have hh := H.comparisons hb hD hj ho
  have hu : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto
      (fun k => logMassRatio (chargedEnergy D Xs ω b w (φ k)) A j) atTop atBot := by
    simp_rw [logMassRatio_eq]
    rcases hf.eq_or_lt with h|h
    · obtain ⟨a,ha⟩ := he h
      exact hh.critical (fun a : A => H.score j a) hb (H.hull A j) (hD.pos j hj ho) h ha
    exact hh.escape (fun a : A => H.score j a) hb (H.hull A j).trace h
  obtain ⟨φ,hφ,ht⟩ := hu
  exact H.return_zero hb hD hφ ht

theorem threshold (ht : ∀ j ∈ S, j ∉ A → δ j = groupWidth D A j →
    ∃ a, Hull.Exposed q (groupScores D A j) a) :
    let p := fun n => Phase.mass (chargedEnergy D Xs ω b w n) A
    (Tendsto p atTop (𝓝 1) ↔ ∀ j ∈ S, j ∉ A → groupWidth D A j < δ j) ∧
    ((∃ j ∈ S, j ∉ A ∧ δ j ≤ groupWidth D A j) → CompactTrace p (Icc (0 : ℝ) 1)) := by
  intro p
  have h : (∃ j ∈ S, j ∉ A ∧ δ j ≤ groupWidth D A j) →
      CompactTrace p (Icc (0 : ℝ) 1) := by
    rintro ⟨j,hj,ho,hf⟩
    exact H.reversal hb hD hj ho hf (ht j hj ho)
  refine ⟨⟨fun hp j hj ho => ?_,H.protect hb hD⟩,h⟩
  by_contra! hn
  exact zero_ne_one ((h ⟨j,hj,ho,hn⟩).limit_iff.mp hp 0 (left_mem_Icc.mpr zero_le_one))

end GroupPath

end Rati.SLT.Phase.Basin

namespace Rati.SLT.Phase.Stream.LIL.Penalty

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function SingularLearningTheory

variable {I X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {D : I → Basin q} {A : Finset I} {i j a : I} {k : Penalty} {c : ℝ}
  {Xs : ℕ → Ω → X} {ω : Ω} {w : ℕ → I → ℝ} {w₀ : I → ℝ}

/-- Exactly the basins tied for the lead through the selected penalty.
Multiplicity may break ties *within* an RLCT group. -/
structure Leads (k : Penalty) (D : I → Basin q) (i : I) (A : Finset I) : Prop where
  member : i ∈ A
  tied : ∀ a ∈ A, k.peer (D a) (D i) ∧ k.advantage (D a) (D i) = 0
  outside : ∀ j ∉ A, k.favors (D j) (D i)

def groupCritical (k : Penalty) (D : I → Basin q) (i : I) (A : Finset I) (j : I) :=
  k.advantage (D j) (D i) / Basin.groupWidth D A j

def GroupLasting (k : Penalty) (D : I → Basin q) (i : I) (A : Finset I) (c : ℝ) :=
  ∀ j ∉ A, k.peer (D j) (D i) → 0 < Basin.groupWidth D A j →
    c < k.groupCritical D i A j

/-- Only peers outside the group with positive distance to its
convex hull can prevent permanent concentration. -/
def groupChallengers (k : Penalty) (D : I → Basin q) (i : I) (A : Finset I) :=
  {j | j ∉ A ∧ k.peer (D j) (D i) ∧ 0 < Basin.groupWidth D A j}

/-- Strictly below each rival's threshold, with equality admitted
precisely at contacts of rank at least five. -/
def GroupStable (k : Penalty) (D : I → Basin q) (i : I) (A : Finset I) (c : ℝ) :=
  ∀ j ∈ k.groupChallengers D i A, c < k.groupCritical D i A j ∨
    c = k.groupCritical D i A j ∧ 5 ≤ Basin.groupRank D A j

/-- Every rival attaining the first threshold has high rank. -/
def closedAt (k : Penalty) (D : I → Basin q) (i : I) (A : Finset I) (r : ℝ) :=
  ∀ j ∈ k.groupChallengers D i A, k.groupCritical D i A j = r → 5 ≤ Basin.groupRank D A j

omit [IsProbabilityMeasure q] in
theorem groupStable_iff (hj : j ∈ k.groupChallengers D i A)
    (hmin : ∀ l ∈ k.groupChallengers D i A,
      k.groupCritical D i A j ≤ k.groupCritical D i A l) :
    k.GroupStable D i A c ↔ c < k.groupCritical D i A j ∨
      c = k.groupCritical D i A j ∧ k.closedAt D i A c := by
  constructor
  · intro h
    rcases h j hj with hh|⟨hh,_⟩
    · exact .inl hh
    refine .inr ⟨hh,fun l hl he => ?_⟩
    exact ((h l hl).resolve_left (not_lt.mpr he.le)).2
  rintro (h|⟨h,hr⟩) l hl
  · exact .inl (h.trans_le (hmin l hl))
  rcases (h.trans_le (hmin l hl)).eq_or_lt with e|e
  · exact .inr ⟨e,hr l hl e.symm⟩
  exact .inl e

omit [IsProbabilityMeasure q] in
theorem first_group_threshold [Finite I] (h : (k.groupChallengers D i A).Nonempty) :
    ∃ j ∈ k.groupChallengers D i A, ∀ c : ℝ,
      k.GroupLasting D i A c ↔ c < k.groupCritical D i A j := by
  obtain ⟨j,hj,hm⟩ := (Set.toFinite (k.groupChallengers D i A)).toFinset.exists_min_image
    (k.groupCritical D i A) ((Set.toFinite _).toFinset_nonempty.mpr h)
  simp only [Set.Finite.mem_toFinset] at hj hm
  exact ⟨j,hj,fun _ => ⟨fun hh => hh j hj.1 hj.2.1 hj.2.2,
    fun he l ho hp hv => he.trans_le (hm l ⟨ho,hp,hv⟩)⟩⟩

namespace Leads

variable (L : k.Leads D i A) (hc : 0 < c)
include L

omit [IsProbabilityMeasure q] in
theorem positive (hj : k.peer (D j) (D i)) (ho : j ∉ A) :
    0 < k.advantage (D j) (D i) :=
  ((L.outside j ho).resolve_left (fun h => k.separated_not_peer _ _ h hj)).2

omit [IsProbabilityMeasure q] in
theorem between (h : ∀ l, Integrable ((D l).contrast (D i)) q)
    (hj : k.peer (D j) (D i)) (ha : a ∈ A) :
    k.peer (D j) (D a) ∧ k.advantage (D j) (D a) = k.advantage (D j) (D i) := by
  obtain ⟨hp,he⟩ := L.tied a ha
  refine ⟨⟨?_, fun hm => (hj.2 hm).trans (hp.2 hm).symm⟩,?_⟩
  · have hu : (D j).contrast (D a) = (D j).contrast (D i) - (D a).contrast (D i) := by
      ext x
      simp only [Basin.contrast, Pi.sub_apply]
      ring
    simp only [Basin.meanContrast, hu, Pi.sub_apply, integral_sub (h j) (h a)]
    change (D j).meanContrast (D i) - (D a).meanContrast (D i) = 0
    rw [hj.1,hp.1, sub_zero]
  cases k <;> simp only [advantage] at he ⊢ <;> linarith

include hc

theorem drift (h : ∀ l, Integrable ((D l).contrast (D i)) q)
    (hw : Tendsto w atTop (𝓝 w₀)) :
    Basin.GroupDrift D i A (k.temperature c) w {j | k.peer (D j) (D i)}
      (fun j => k.advantage (D j) (D i) / c) := by
  have hv (j a : I) := (tendsto_pi_nhds.mp hw j).sub (tendsto_pi_nhds.mp hw a)
  refine ⟨L.member,fun a ha => (L.tied a ha).1,?_,fun j hj ho => div_pos
    (L.positive hj ho) hc,?_⟩
  · intro j hj a ha
    obtain ⟨hp,he⟩ := L.between h hj ha
    rw [← he]
    exact k.drift hc (D j) (D a) (hv j a) hp
  intro j hj
  have hn : j ∉ A := fun h => hj (L.tied j h).1
  exact k.dominates hc (D j) (D i) (hv j i) ((L.outside j hn).resolve_right (fun h => hj h.1))

omit [IsProbabilityMeasure q] in
theorem lasting_iff :
    k.GroupLasting D i A c ↔ ∀ j, k.peer (D j) (D i) → j ∉ A →
      Basin.groupWidth D A j < k.advantage (D j) (D i) / c := by
  constructor
  · intro h j hj ho
    by_cases hp : 0 < Basin.groupWidth D A j
    · rw [lt_div_iff₀ hc, mul_comm]
      exact (lt_div_iff₀ hp).mp (h j ho hj hp)
    exact (not_lt.mp hp).trans_lt (div_pos (L.positive hj ho) hc)
  intro h j ho hj hp
  rw [groupCritical, lt_div_iff₀ hp, mul_comm]
  exact (lt_div_iff₀ hc).mp (h j hj ho)

variable [Fintype I] [Nonempty I]

theorem dated [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hiid : IsIIDSample q Xs P) (hw : Tendsto w atTop (𝓝 w₀))
    (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q) :
    Tendsto (fun x : ℕ × Ω => Phase.mass
      (Basin.chargedEnergy D Xs x.2 (k.temperature c) w x.1) A)
      (inProbability P) (𝓝 1) :=
  (L.drift hc (fun j => (h₂ j).integrable (by norm_num)) hw).dated
    (k.moderate hc) hiid (fun j _ => h₂ j)

omit L hc [Fintype I] [Nonempty I] in
private theorem center_integrable (H : Basin.GroupPath D Xs ω) (j : I) :
    Integrable ((D j).contrast (D i)) q := by
  have ht := (H.score j i).integrable.add (integrable_const ((D j).meanContrast (D i)))
  refine ht.congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, Basin.refScore, sub_add_cancel]

omit [Fintype I] [Nonempty I] [IsProbabilityMeasure q] in
theorem stable_iff :
    k.GroupStable D i A c ↔ ∀ j, k.peer (D j) (D i) → j ∉ A →
      Basin.safeAgainst D A j (k.advantage (D j) (D i) / c) := by
  have he (j) (hp : 0 < Basin.groupWidth D A j) :
      Basin.safeAgainst D A j (k.advantage (D j) (D i) / c) ↔
      c < k.groupCritical D i A j ∨ c = k.groupCritical D i A j ∧
        5 ≤ Basin.groupRank D A j := by
    unfold Basin.safeAgainst groupCritical
    rw [lt_div_iff₀ hc,lt_div_iff₀ hp,eq_div_iff hc.ne',eq_div_iff hp.ne',mul_comm]
  constructor
  · intro h j hj ho
    by_cases hp : 0 < Basin.groupWidth D A j
    · exact (he j hp).mpr (h j ⟨ho,hj,hp⟩)
    exact .inl ((not_lt.mp hp).trans_lt (div_pos (L.positive hj ho) hc))
  exact fun h j hj => (he j hj.2.2).mp (h j hj.2.1 hj.1)

/-- Exact sample-path criterion on the RLCT and multiplicity schedules.
This covers simultaneous critical rivals with arbitrary dependent
reference contrasts. -/
theorem ranked (H : Basin.GroupPath D Xs ω) (hw : Tendsto w atTop (𝓝 w₀)) :
    let p := fun n => Phase.mass (Basin.chargedEnergy D Xs ω (k.temperature c) w n) A
    (Tendsto p atTop (𝓝 1) ↔ k.GroupStable D i A c) ∧
    (¬ k.GroupStable D i A c → CompactTrace p (Icc (0 : ℝ) 1)) := by
  have ht := H.classification (k.moderate hc) (L.drift hc (center_integrable H) hw)
  refine ⟨ht.1.trans (L.stable_iff hc).symm,fun hn => ht.2 ?_⟩
  exact fun h => hn ((L.stable_iff hc).mpr h)

/-- The permanence region has a closed right endpoint precisely when
all rivals attaining the first positive-width threshold have rank at
least five. A single low-rank tie suffices for complete reversal. -/
theorem ranked_cutoff (H : Basin.GroupPath D Xs ω) (hw : Tendsto w atTop (𝓝 w₀))
    (hj : j ∈ k.groupChallengers D i A)
    (hmin : ∀ l ∈ k.groupChallengers D i A,
      k.groupCritical D i A j ≤ k.groupCritical D i A l) :
    let p := fun n => Phase.mass (Basin.chargedEnergy D Xs ω (k.temperature c) w n) A
    let r := k.groupCritical D i A j
    (Tendsto p atTop (𝓝 1) ↔ c < r ∨ c = r ∧ k.closedAt D i A c) ∧
    ((r < c ∨ c = r ∧ ¬ k.closedAt D i A c) → CompactTrace p (Icc (0 : ℝ) 1)) := by
  intro p r
  have ht := L.ranked hc H hw
  refine ⟨ht.1.trans (groupStable_iff hj hmin),fun h => ht.2 ?_⟩
  rw [groupStable_iff hj hmin]
  change ¬ (c < r ∨ c = r ∧ _)
  rcases h with h|⟨e,he⟩
  · exact not_or_intro (not_lt.mpr h.le) (fun ha => h.ne ha.1.symm)
  exact not_or_intro (not_lt.mpr e.ge) (fun ha => he ha.2)

/-- A single event covers every group, both scales and all prior
charges with finite limits. Exposure is required only at exact equality. -/
theorem threshold (H : Basin.GroupPath D Xs ω) (hw : Tendsto w atTop (𝓝 w₀))
    (he : ∀ j ∉ A, k.peer (D j) (D i) → 0 < Basin.groupWidth D A j →
      c = k.groupCritical D i A j → ∃ a, Hull.Exposed q (Basin.groupScores D A j) a) :
    let p := fun n => Phase.mass (Basin.chargedEnergy D Xs ω (k.temperature c) w n) A
    (Tendsto p atTop (𝓝 1) ↔ k.GroupLasting D i A c) ∧
    (¬ k.GroupLasting D i A c → CompactTrace p (Icc (0 : ℝ) 1)) := by
  have ht := H.threshold (k.moderate hc) (L.drift hc (center_integrable H) hw)
  have h := ht (by
    intro j hj ho hh
    have hp : 0 < Basin.groupWidth D A j :=
      (div_pos (L.positive hj ho) hc).trans_eq hh
    apply he j ho hj hp
    rw [groupCritical, eq_div_iff hp.ne', mul_comm]
    exact ((div_eq_iff hc.ne').mp hh).symm)
  refine ⟨h.1.trans (L.lasting_iff hc).symm, fun hn => h.2 ?_⟩
  rw [L.lasting_iff hc] at hn
  push Not at hn
  exact hn

/-- A specified first rival decides the transition. At the threshold
only that one contact needs to be exposed, even for a multiple tie. -/
theorem cutoff (H : Basin.GroupPath D Xs ω) (hw : Tendsto w atTop (𝓝 w₀))
    (hj : j ∈ k.groupChallengers D i A)
    (hmin : ∀ l ∈ k.groupChallengers D i A,
      k.groupCritical D i A j ≤ k.groupCritical D i A l)
    (he : c = k.groupCritical D i A j → ∃ a, Hull.Exposed q (Basin.groupScores D A j) a) :
    let p := fun n => Phase.mass (Basin.chargedEnergy D Xs ω (k.temperature c) w n) A
    (Tendsto p atTop (𝓝 1) ↔ c < k.groupCritical D i A j) ∧
    (k.groupCritical D i A j ≤ c → CompactTrace p (Icc (0 : ℝ) 1)) := by
  intro p
  have hd := L.drift hc (center_integrable H) hw
  have hr : k.groupCritical D i A j ≤ c → CompactTrace p (Icc (0 : ℝ) 1) := by
    intro hl
    rw [groupCritical, div_le_iff₀ hj.2.2, mul_comm] at hl
    apply H.reversal (k.moderate hc) hd hj.2.1 hj.1 ((div_le_iff₀ hc).mpr hl)
    intro hh
    apply he
    rw [groupCritical, eq_div_iff hj.2.2.ne', mul_comm]
    exact ((div_eq_iff hc.ne').mp hh).symm
  refine ⟨⟨fun ht => lt_of_not_ge fun hl => ?_,fun hl => ?_⟩,hr⟩
  · exact zero_ne_one ((hr hl).limit_iff.mp ht 0 (left_mem_Icc.mpr zero_le_one))
  exact H.protect (k.moderate hc) hd ((L.lasting_iff hc).mp fun l ho hp hv =>
    hl.trans_le (hmin l ⟨ho,hp,hv⟩))

/-- In a collinear family the criterion is unconditional, with possible
vanishing widths and arbitrary multiplicities of identical predictions. -/
theorem line (H : Basin.GroupPath D Xs ω) (hw : Tendsto w atTop (𝓝 w₀))
    (hl : ∀ j ∈ k.groupChallengers D i A, ∃ (s : A → ℝ) (f : X → ℝ),
      ∀ a, Basin.groupScores D A j a =ᵐ[q] fun x => s a * f x) :
    let p := fun n => Phase.mass (Basin.chargedEnergy D Xs ω (k.temperature c) w n) A
    (Tendsto p atTop (𝓝 1) ↔ k.GroupLasting D i A c) ∧
    (¬ k.GroupLasting D i A c → CompactTrace p (Icc (0 : ℝ) 1)) := by
  let _ : Nonempty A := ⟨⟨i,L.member⟩⟩
  apply L.threshold hc H hw
  intro j ho hp hv _
  obtain ⟨s,f,he⟩ := hl j ⟨ho,hp,hv⟩
  exact Hull.exposed_on_line (fun a : A => H.score j a) he hv

end Leads

end Rati.SLT.Phase.Stream.LIL.Penalty
