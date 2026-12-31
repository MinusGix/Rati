/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PathThreshold
import RatiSLT.Phase.Erasure

/-!
# Shared recovery with recurrent empirical reversals

Each reader has its own data law, finite family of local Watanabe
problems, distinguished basin, schedule and prior charges. Readers
can share a sample stream or observe arbitrarily dependent streams.
A reader discloses a common label when its posterior selects its
distinguished basin. Otherwise its report is an erasure.

Concentration in probability at fixed dates yields a *common*
deterministic subsequence of small fluctuations. On one event this
subsequence works for every admissible choice of schedules. In the
other direction one reader reaching its critical margin suffices for
recurrent failure. Vanishing single-step changes of the minimum then
give a continuum of recurrent decision values.
-/

noncomputable section

namespace Rati.SLT.Phase.Erasure

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Rati.SLT.Phase.Stream.LIL
open Rati.Math Rati.Learning Rati.Values Rati.Condensation Rati.Condensation.CommonRecovery

variable {Ω : Type*} {R : Type} [Fintype R] [Nonempty R]

section Minimum

variable {p : ℕ → R → ℝ}

omit [Fintype R] [Nonempty R] in
private theorem small_steps [Finite R] (hs : ∀ r, Slow fun n => p n r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, -ε < p (n+1) r - p n r ∧ p (n+1) r - p n r < ε := by
  rw [eventually_all]
  exact fun r => (hs r).eventually (Ioo_mem_nhds (neg_neg_of_pos hε) hε)

theorem slow_minimum (hs : ∀ r, Slow fun n => p n r) :
    Slow (fun n => floorProb (p n)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [small_steps hs ε hε] with n hn
  obtain ⟨r,hr⟩ := attains (p n)
  obtain ⟨s,hs⟩ := attains (p (n+1))
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [(hn s).1, floor_le (p n) s],
    by linarith [(hn r).2, floor_le (p (n+1)) r]⟩

/-- A single reader who can fail completely and a common return
to perfect reliability force every intermediate rate to recur. -/
theorem minimum_trace (hp : ∀ n r, p n r ∈ Icc (0 : ℝ) 1)
    (hs : ∀ r, Slow fun n => p n r)
    (h₁ : MapClusterPt 1 atTop (fun n => floorProb (p n))) {r : R}
    (hr : MapClusterPt 0 atTop (fun n => p n r)) :
    CompactTrace (fun n => floorProb (p n)) (Icc (0 : ℝ) 1) := by
  have h₀ : MapClusterPt 0 atTop (fun n => floorProb (p n)) := by
    obtain ⟨φ,hφ,ht⟩ := hr.tendsto_subseq
    apply MapClusterPt.of_comp hφ.tendsto_atTop
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (floor_mem (hp (φ n))).1) fun n => floor_le _ r).mapClusterPt
  constructor
  · intro φ _
    exact isCompact_Icc.tendsto_subseq (x := fun n => floorProb (p (φ n)))
      (fun n => floor_mem (hp (φ n)))
  rintro x ⟨hx,hy⟩
  rcases hx.eq_or_lt with rfl|h
  · exact h₀.tendsto_subseq
  rcases hy.eq_or_lt with rfl|h'
  · exact h₁.tendsto_subseq
  exact ((slow_minimum hs).between x (h₀.frequently (gt_mem_nhds h))
    (h₁.frequently (lt_mem_nhds h'))).tendsto_subseq

end Minimum

/-- The sample space, observation law, and basin labels can vary
with the reader. The common randomness lives on Ω. -/
structure Reader (Ω : Type*) where
  X : Type*
  [space : MeasurableSpace X]
  q : Measure X
  [prob : IsProbabilityMeasure q]
  I : Type*
  [labels : Fintype I]
  D : I → Basin q
  i : I
  sample : ℕ → Ω → X

attribute [instance] Reader.space Reader.prob Reader.labels

namespace Reader

variable (L : Reader Ω)

instance nonempty : Nonempty L.I := ⟨L.i⟩

def Moment (p : ENNReal) :=
  ∀ j, j ≠ L.i → MemLp ((L.D j).contrast (L.D L.i)) p L.q

theorem square (h : L.Moment 3) (j : L.I) : MemLp ((L.D j).contrast (L.D L.i)) 2 L.q := by
  by_cases hj : j = L.i
  · simp [hj, Basin.contrast]
  exact (h j hj).mono_exponent (by norm_num)

/-- A moderate schedule and charges whose deterministic center has
positive margins on the active face and diverges faster elsewhere. -/
structure Rule where
  b : ℕ → ℝ
  w : ℕ → L.I → ℝ
  S : Set L.I
  δ : L.I → ℝ
  scale : Moderate b
  drift : Basin.FaceDrift L.D L.i b w S δ

/-- The distinguished basin beats the iterated-logarithm width of
each tied rival. -/
def Stable (a : L.Rule) :=
  ∀ j ∈ a.S, j ≠ L.i → (L.D j).width (L.D L.i) < a.δ j

def rate (a : L.Rule) (ω : Ω) (n : ℕ) :=
  posterior (Basin.chargedEnergy L.D L.sample ω a.b a.w n) L.i

theorem bounded (a : L.Rule) (ω : Ω) (n : ℕ) : L.rate a ω n ∈ Icc (0 : ℝ) 1 :=
  ⟨(posterior_pos _ _).le, (posterior_le_odds _ L.i L.i).trans (by rw [sub_self, exp_zero])⟩

variable (k : Penalty) {c : ℝ} (hc : 0 < c) {w : ℕ → L.I → ℝ} {w₀ : L.I → ℝ}
  (hw : Tendsto w atTop (𝓝 w₀)) (hf : ∀ j, j ≠ L.i → k.favors (L.D j) (L.D L.i))

/-- Both fixed-prior schedules, also allowing convergent log charges. -/
def plan : L.Rule :=
  ⟨_, _, _, _, k.moderate hc, k.face_drift hc L.D L.i hw hf⟩

theorem stable_plan : L.Stable (L.plan k hc hw hf) ↔ k.Lasting L.D L.i c :=
  (k.lasting_iff hc L.D L.i hf).symm

end Reader


variable (L : R → Reader Ω)

/-- The event of good fluctuation control for every reader, with
a single subsequence along which *all* reference scores are small. -/
structure JointPath (φ : ℕ → ℕ) (ω : Ω) : Prop where
  path : ∀ r, Basin.FamilyPath (L r).D (L r).i (L r).sample ω
  quiet : ∀ r j, Tendsto (fun n => reading (((L r).D j).refScore ((L r).D (L r).i))
    (φ n) (fun k => (L r).sample k ω)) atTop (𝓝 0)

def weakest (a : ∀ r, (L r).Rule) (ω : Ω) (n : ℕ) : ℝ :=
  floorProb fun r => (L r).rate (a r) ω n

section Probability

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (hiid : ∀ r, IsIIDSample (L r).q (L r).sample P)
include hiid

omit [Fintype R] [Nonempty R] in
/-- One deterministic subsequence for all readers and all rules.
Only *within*-reader i.i.d. assumptions are used. -/
theorem coordinate [Finite R] (h₃ : ∀ r, (L r).Moment 3) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, JointPath L φ ω := by
  let _ := Fintype.ofFinite R
  let z : ℕ × Ω → ∀ r, (L r).I → ℝ := fun x r j =>
    reading (((L r).D j).refScore ((L r).D (L r).i)) x.1 (fun k => (L r).sample k x.2)
  have he : Tendsto z (inProbability P) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun j => ?_
    exact reading_zero (hiid r) (((L r).D j).refScore_score _ ((L r).square (h₃ r) j))
  obtain ⟨φ,hφ,ht⟩ := (tendsto_inProbability_iff.mp he).exists_seq_tendsto_ae
  refine ⟨φ,hφ,?_⟩
  filter_upwards [ht, ae_all_iff.mpr fun r => Basin.family_path (L r).D (hiid r)
    (L r).i (h₃ r)] with ω hω h
  exact ⟨h,fun r => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω r)⟩

/-- Any prescribed late date gives accurate reports in probability
even when the parameters are in the reversal regime. -/
theorem reliable (h₂ : ∀ r, (L r).Moment 2) (a : ∀ r, (L r).Rule) :
    Tendsto (fun x : ℕ × Ω => weakest L a x.2 x.1) (inProbability P) (𝓝 1) := by
  unfold weakest Reader.rate
  apply tendsto_floor
  intro r
  exact (a r).drift.dated (hiid r) (a r).scale (h₂ r)

end Probability

namespace JointPath

variable {L} {φ : ℕ → ℕ} {ω : Ω} (H : JointPath L φ ω) (hφ : StrictMono φ)
  (a : ∀ r, (L r).Rule)

include H hφ

/-- The entire committee returns together even if its members have
different temperature and penalty scales. -/
theorem returns :
    Tendsto (weakest L a ω ∘ φ) atTop (𝓝 1) :=
  tendsto_floor (q := fun n r => (L r).rate (a r) ω (φ n)) fun r =>
    (H.path r).along_quiet (a r).scale (a r).drift hφ.tendsto_atTop (H.quiet r)

omit hφ in
theorem criterion :
    Tendsto (weakest L a ω) atTop (𝓝 1) ↔ ∀ r, (L r).Stable (a r) := by
  constructor
  · intro ht r
    apply ((H.path r).recross (a r).scale (a r).drift).1.mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => floor_le (fun s => (L s).rate (a s) ω n) r)
      (fun n => ((L r).bounded (a r) ω n).2)
  exact fun h => tendsto_floor (q := fun n r => (L r).rate (a r) ω n) fun r =>
    ((H.path r).recross (a r).scale (a r).drift).1.mpr (h r)

/-- A single weak reader suffices to make the weakest reliability
recur throughout the unit interval, including at the critical point. -/
theorem reversal (hn : ¬ ∀ r, (L r).Stable (a r)) :
    CompactTrace (weakest L a ω) (Icc (0 : ℝ) 1) := by
  obtain ⟨r,hr⟩ := not_forall.mp hn
  unfold Reader.Stable at hr
  push Not at hr
  refine minimum_trace (p := fun n s => (L s).rate (a s) ω n)
    (fun n s => (L s).bounded (a s) ω n)
    (fun s => (H.path s).slow (a s).scale (a s).drift (L s).i)
    (MapClusterPt.of_comp hφ.tendsto_atTop (H.returns hφ a).mapClusterPt) (r := r) ?_
  exact ((H.path r).recross (a r).scale (a r).drift |>.2 hr 0).mpr
    (left_mem_Icc.mpr zero_le_one)

end JointPath


section Recovery

variable (a : ∀ r, (L r).Rule) {Θ Y : Type} [Fintype Y] [DecidableEq Y] (f : Θ → Y)

/-- Each posterior is used conditionally on the realized sample.
The randomized disclosure acts only on the hidden state. -/
def channels (ω : Ω) (r : R) (n : ℕ) : Channel Θ (Option Y) ℝ :=
  report f ((L r).bounded (a r) ω n)

omit [Fintype R] [Nonempty R] in
@[simp] theorem channels_some (ω : Ω) (r : R) (n : ℕ) (x : Θ) :
    channels L a f ω r n x (some (f x)) = (L r).rate (a r) ω n := by
  simp [channels]

/-- Every fixed positive tolerance recovers the given partition
at a prescribed late date with probability tending to one. -/
theorem dated_part [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hiid : ∀ r, IsIIDSample (L r).q (L r).sample P) (h₂ : ∀ r, (L r).Moment 2)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ x in inProbability P, partAt Finset.univ (fun r => channels L a f x.2 r x.1) t =
      (fun θ => {θ' | f θ = f θ'}) := by
  classical
  filter_upwards [(reliable L hiid h₂ a).eventually_const_le
    (show 1 - t < 1 by linarith [ht.1])] with x hx
  unfold channels
  unfold weakest at hx
  rw [part f _ ht.2, ite_eq_left hx]

namespace JointPath

variable {L} {φ : ℕ → ℕ} {ω : Ω} (H : JointPath L φ ω) (hφ : StrictMono φ)

include H

open scoped Classical in
/-- The entire common learnable part, including constant labels. -/
theorem partition :
    learnablePart Finset.univ (channels L a f ω) =
      if ∀ r, (L r).Stable (a r) then fun θ => {θ' | f θ = f θ'} else fun _ => univ := by
  classical
  unfold channels
  rw [learnable]
  exact if_congr (H.criterion a) rfl rfl

/-- Necessary and sufficient for permanent recovery of any nonconstant label. -/
theorem learns_iff {x y : Θ} (hne : f x ≠ f y) :
    learnablePart Finset.univ (channels L a f ω) = (fun θ => {θ' | f θ = f θ'}) ↔
      ∀ r, (L r).Stable (a r) := by
  classical
  rw [H.partition a f]
  refine ⟨?_, fun h => ite_eq_left h⟩
  intro h
  by_contra hn
  rw [ite_eq_right hn] at h
  exact hne (Set.ext_iff.mp (congrFun h x) y |>.mp (mem_univ _))

include hφ

/-- Recovery at fixed late dates is compatible with a recurring total
loss of separation at each interior resolution. -/
theorem recurring_parts (hn : ¬ ∀ r, (L r).Stable (a r))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    learnablePart Finset.univ (channels L a f ω) = (fun _ => univ) ∧
    (∃ᶠ n in atTop, partAt Finset.univ (fun r => channels L a f ω r n) t = (fun _ => univ)) ∧
    (∃ᶠ n in atTop, partAt Finset.univ (fun r => channels L a f ω r n) t =
      (fun θ => {θ' | f θ = f θ'})) :=
  switching f (fun n r => (L r).bounded (a r) ω n) (H.reversal hφ a hn) ht

variable [Fintype Θ] {A : Type} [Fintype A] [Nonempty A] (μ : Law Θ) (u : Θ → A → ℝ)

/-- The sharp payoff interval on every path with recurrent reversals. -/
theorem values (hn : ¬ ∀ r, (L r).Stable (a r)) :
    CompactTrace (fun n => LossFamily.worst Finset.univ Finset.univ_nonempty
        (fun r => channels L a f ω r n) μ u)
      (Icc (Decision.value μ (fun _ => ()) u) (Decision.value μ f u)) :=
  value_trace f (fun n r => (L r).bounded (a r) ω n) μ u (H.reversal hφ a hn)

/-- Exact decision criterion. Selection must be permanent for all
readers unless a single blind act is already optimal for every label. -/
theorem value_limit_iff :
    Tendsto (fun n => LossFamily.worst Finset.univ Finset.univ_nonempty
      (fun r => channels L a f ω r n) μ u) atTop (𝓝 (Decision.value μ f u)) ↔
      (∀ r, (L r).Stable (a r)) ∨ ∃ b, ∀ θ, Decision.Optimal μ f u θ b := by
  by_cases h : ∀ r, (L r).Stable (a r)
  · have ht := (H.criterion a).mpr h
    refine iff_of_true ?_ (Or.inl h)
    simp_rw [channels, worst]
    have he := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const
      (Decision.value μ (fun _ => ()) u)
    simpa only [sub_self, zero_mul, one_mul, zero_add, weakest] using
      he.add (ht.mul_const (Decision.value μ f u))
  rw [(H.values a f hφ μ u h).limit_iff, or_iff_right h, ← not_iff_not, ← gain_iff]
  have hle : Decision.value μ (fun _ => ()) u ≤ Decision.value μ f u :=
    Decision.value_mono μ (fun _ _ _ => rfl) u
  refine ⟨fun hn => hle.lt_of_ne fun he => hn ?_, fun hs he =>
    hs.ne (he _ (left_mem_Icc.mpr hle))⟩
  rintro x ⟨hl,hu⟩
  exact hu.antisymm (he.symm.le.trans hl)

end JointPath
end Recovery

end Rati.SLT.Phase.Erasure
