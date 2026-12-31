/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Passage

/-!
# Which phases can recur?

For any finite family whose minimum-loss log references lie on an
affine line modulo null sets, we classify the supports of subsequential
posterior limits along paths of bounded standardized count error. All
comparisons use the *same* contrast walk. The admissible supports are
exactly the optimal sets after tilting the two logarithmic penalties
by a common pair of real numbers. The test allows arbitrary ties.

Necessity is deterministic. A second surviving slope pins the walk
within bounded distance of one pairwise crossing. With just one
surviving slope, all lower cuts must precede all upper cuts in
lexicographic order. Sufficiency comes from the repeated crossings
in `Passage`. In particular a basin invisible in probability can win
repeatedly on almost every individual stream.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Real Topology SingularLearningTheory
open scoped ProbabilityTheory

namespace Line

variable {I : Type*} [Fintype I] [Nonempty I] {F : ℕ → I → ℝ}
  {p : I → ℝ} {φ : ℕ → ℕ} {i j : I}

/-- A posterior limit along specified increasing dates. -/
structure Limit (F : ℕ → I → ℝ) (φ : ℕ → ℕ) (p : I → ℝ) : Prop where
  strict : StrictMono φ
  tendsto : ∀ i, Tendsto (fun k => posterior (F (φ k)) i) atTop (𝓝 (p i))

/-- The auxiliary statistic can restrict the dates, e.g. by a
uniform bound on standardized counts. Take it constant for all dates. -/
def Returns (F : ℕ → I → ℝ) (D : ℕ → ℝ) (p : I → ℝ) : Prop :=
  ∃ φ, Limit F φ p ∧ ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C

/-- Posterior cluster points exist on any subsequence. -/
theorem extract (F : ℕ → I → ℝ) (hφ : StrictMono φ) :
    ∃ p ψ, StrictMono ψ ∧ Limit F (φ ∘ ψ) p := by
  let f (n : ℕ) (i : I) := posterior (F (φ n)) i
  have hb (n : ℕ) : f n ∈ Set.Icc 0 1 :=
    ⟨fun i => (posterior _).nonneg i, fun i => (posterior _).le_one i⟩
  obtain ⟨p, _, ψ, hs, ht⟩ := isCompact_Icc.tendsto_subseq hb
  exact ⟨p, ψ, hs, hφ.comp hs, tendsto_pi_nhds.mp ht⟩

private theorem bounded_transfer {u v : ℕ → ℝ} {K : ℝ}
    (hu : Tendsto u atTop atTop) (hv : ∀ᶠ n in atTop, |v n - u n| ≤ K) :
    Tendsto v atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-K) hu)
  filter_upwards [hv] with n hn
  linarith [(abs_le.mp hn).1]

namespace Limit

theorem nonneg (h : Limit F φ p) (i : I) : 0 ≤ p i :=
  ge_of_tendsto (h.tendsto i) (Eventually.of_forall fun _ => (posterior _).nonneg i)

theorem total (h : Limit F φ p) : ∑ i, p i = 1 := by
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ
    (fun i _ => h.tendsto i)) (tendsto_const_nhds.congr ?_)
  exact fun _ => (posterior _).sum_eq_one.symm

theorem positive (h : Limit F φ p) : ∃ i, 0 < p i := by
  by_contra! he
  have ht := (Finset.sum_nonpos (s := Finset.univ) fun i _ => he i)
  rw [h.total] at ht
  exact one_pos.not_ge ht

theorem gap (h : Limit F φ p) (hi : 0 < p i) (hj : 0 < p j) :
    Tendsto (fun k => F (φ k) j - F (φ k) i) atTop (𝓝 (log (p i / p j))) := by
  simpa only [Pi.div_apply, log_odds] using
    ((h.tendsto i).div (h.tendsto j) hj.ne').log (div_pos hi hj).ne'

theorem zero (h : Limit F φ p)
    (he : Tendsto (fun k => F (φ k) j - F (φ k) i) atTop atTop) : p j = 0 :=
  tendsto_nhds_unique (h.tendsto j) (posterior_tendsto_zero he)

theorem escape (h : Limit F φ p) (hi : 0 < p i) (hj : p j = 0) :
    Tendsto (fun k => F (φ k) j - F (φ k) i) atTop atTop := by
  have hd := (h.tendsto j).div (h.tendsto i) hi.ne'
  rw [hj, zero_div] at hd
  have ho := tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hd,
    Eventually.of_forall fun k => div_pos (posterior_pos _ _) (posterior_pos _ _)⟩)
  simpa only [Function.comp_def, Pi.div_apply, log_odds, neg_sub] using
    tendsto_neg_atBot_atTop.comp ho

theorem survives (h : Limit F φ p) (hi : 0 < p i) {K : ℝ}
    (hu : ∀ᶠ n in atTop, |F (φ n) j - F (φ n) i| ≤ K) : 0 < p j := by
  refine (h.nonneg j).lt_of_ne (Ne.symm fun hz => ?_)
  obtain ⟨n, hn, hn'⟩ := (hu.and ((h.escape hi hz).eventually_gt_atTop K)).exists
  exact hn'.not_ge ((abs_le.mp hn).2)

end Limit

section Geometry

omit [Fintype I] [Nonempty I]

/-- Write z log n + u log log n in order of asymptotic growth. -/
abbrev Window := ℝ ×ₗ ℝ

def center (w : Window) (n : ℕ) := (ofLex w).1 * log n + (ofLex w).2 * log (log n)

theorem center_gap {w v : Window} (h : w < v) :
    Tendsto (fun n => center v n - center w n) atTop atTop := by
  let f (y : Window) : Profile := ⟨0, (ofLex y).1, -(ofLex y).2⟩
  have he : (f w).Ahead (f v) := by
    simpa only [f, Profile.Ahead, lt_self_iff_false, or_false, false_or, true_and,
      neg_lt_neg_iff] using Prod.Lex.lt_iff.mp h
  simpa only [center, Profile.score, f, zero_mul, zero_add, neg_mul, sub_neg_eq_add] using he.gap

/-- A single reference excursion changes both penalty coefficients
of every competitor. -/
def adjust (s : I → Profile) (a : I → ℝ) (w : Window) (i : I) : Profile :=
  ⟨(s i).linear, (s i).logCoeff - a i * (ofLex w).1, (s i).logLogCoeff + a i * (ofLex w).2⟩

def difference (s : I → Profile) (a : I → ℝ) (i j : I) (n : ℕ) (y : ℝ) :=
  (s j).score n - (s i).score n - (a j - a i) * y

/-- Pairwise crossing in the two logarithmic coordinates. -/
def cut (s : I → Profile) (a : I → ℝ) (i j : I) : Window :=
  toLex (((s j).logCoeff - (s i).logCoeff) / (a j - a i),
    ((s i).logLogCoeff - (s j).logLogCoeff) / (a j - a i))

variable {s : I → Profile} {a : I → ℝ}

theorem difference_center (s : I → Profile) (a : I → ℝ) (i j : I) (w : Window) (n : ℕ) :
    difference s a i j n (center w n) =
      (adjust s a w j).score n - (adjust s a w i).score n := by
  simp only [difference, center, adjust, Profile.score]
  ring

theorem difference_cut (hl : (s j).linear = (s i).linear) (ha : a j ≠ a i) (n : ℕ) (y : ℝ) :
    difference s a i j n y = (a j - a i) * (center (cut s a i j) n - y) := by
  have hn := sub_ne_zero.mpr ha
  simp only [difference, center, cut, Profile.score, ofLex_toLex, hl]
  field_simp
  ring

theorem lower {w : Window} (hl : (s j).linear = (s i).linear)
    (ha : a j < a i) (hw : cut s a i j < w) :
    (adjust s a w i).Ahead (adjust s a w j) := by
  apply (Profile.gap_iff _ _).mp
  refine ((center_gap hw).const_mul_atTop (sub_pos.mpr ha)).congr fun n => ?_
  rw [← difference_center, difference_cut hl ha.ne]
  ring

theorem upper {w : Window} (hl : (s j).linear = (s i).linear)
    (ha : a i < a j) (hw : w < cut s a i j) :
    (adjust s a w i).Ahead (adjust s a w j) := by
  apply (Profile.gap_iff _ _).mp
  refine ((center_gap hw).const_mul_atTop (sub_pos.mpr ha)).congr fun n => ?_
  rw [← difference_center, difference_cut hl ha.ne']

end Geometry


def Lowest (s : I → Profile) (i : I) := ∀ j, (s i).linear ≤ (s j).linear

/-- A bounded-error description along the dates where D stays
bounded. S is the common signed reference fluctuation. -/
structure Competition (F : ℕ → I → ℝ) (s : I → Profile) (a : I → ℝ) (S D : ℕ → ℝ) : Prop where
  higher : ∀ i j, (s i).linear < (s j).linear → Tendsto (fun n => F n j - F n i) atTop atTop
  error : ∀ i j, Lowest s i → (s j).linear = (s i).linear → ∀ C : ℝ, ∃ K : ℝ,
    ∀ᶠ n in atTop, D n ≤ C → |F n j - F n i - difference s a i j n (S n)| ≤ K

variable {s : I → Profile} {a : I → ℝ} {S D : ℕ → ℝ}

namespace Competition

variable (h : Competition F s a S D)
include h

theorem lowest (hp : Limit F φ p) (hi : 0 < p i) : Lowest s i :=
  fun j => le_of_not_gt fun hj => hi.ne' (hp.zero ((h.higher j i hj).comp hp.strict.tendsto_atTop))

section
omit [Fintype I] [Nonempty I]

theorem error_at (hi : Lowest s i) (hφ : StrictMono φ) (hd : ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C)
    (hl : (s j).linear = (s i).linear) :
    ∃ K : ℝ, ∀ᶠ k in atTop, |F (φ k) j - F (φ k) i - difference s a i j (φ k) (S (φ k))| ≤ K := by
  obtain ⟨C, hc⟩ := hd
  obtain ⟨K, hk⟩ := h.error i j hi hl C
  exact ⟨K, hc.mp (hφ.tendsto_atTop.eventually hk)⟩

/-- A bounded distance from a window is enough to read off all
optimal competitors. -/
theorem error_center (hi : Lowest s i) (hφ : StrictMono φ)
    (hd : ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C)
    {w : Window} (hw : ∃ K : ℝ, ∀ᶠ k in atTop, |S (φ k) - center w (φ k)| ≤ K)
    (hl : (s j).linear = (s i).linear) :
    ∃ K : ℝ, ∀ᶠ k in atTop, |F (φ k) j - F (φ k) i -
      ((adjust s a w j).score (φ k) - (adjust s a w i).score (φ k))| ≤ K := by
  obtain ⟨b, hb⟩ := h.error_at hi hφ hd hl
  obtain ⟨c, hc⟩ := hw
  refine ⟨b + |a j - a i| * c, ?_⟩
  filter_upwards [hb, hc] with k hk hk'
  rw [← difference_center]
  have ha := mul_le_mul_of_nonneg_left hk' (abs_nonneg (a j - a i))
  rw [← abs_mul] at ha
  have he := (abs_sub _ _).trans (add_le_add hk ha)
  convert he using 2
  unfold difference
  ring

theorem ahead (hi : Lowest s i) (hφ : StrictMono φ) (hd : ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C)
    {w : Window} (hw : ∃ K : ℝ, ∀ᶠ k in atTop, |S (φ k) - center w (φ k)| ≤ K)
    (ha : (adjust s a w i).Ahead (adjust s a w j)) :
    Tendsto (fun k => F (φ k) j - F (φ k) i) atTop atTop := by
  have hdv := ha.gap.comp hφ.tendsto_atTop
  rcases ha with hl | ⟨hl, _⟩
  · exact (h.higher i j hl).comp hφ.tendsto_atTop
  obtain ⟨K, hk⟩ := h.error_center (j := j) hi hφ hd hw hl.symm
  exact bounded_transfer hdv hk

end

/-- On a late sequence with a strictly positive gap to every rival
the limiting posterior is the corresponding point mass. -/
theorem concentrate (hφ : StrictMono φ) (hd : ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C)
    {w : Window} (hw : ∃ K : ℝ, ∀ᶠ k in atTop, |S (φ k) - center w (φ k)| ≤ K)
    (ha : ∀ j, j ≠ i → (adjust s a w i).Ahead (adjust s a w j)) :
    Tendsto (fun k => posterior (F (φ k)) i) atTop (𝓝 1) := by
  have hl : Lowest s i := by
    intro j
    by_cases hj : j = i
    · exact hj.symm ▸ le_rfl
    rcases ha j hj with hh | ⟨hh, _⟩
    · exact le_of_lt hh
    · exact le_of_eq hh
  exact (posterior_tendsto_one_iff (fun k => F (φ k)) i).mpr fun j hj =>
    h.ahead hl hφ hd hw (ha j hj)

theorem support_at (hp : Limit F φ p) (hd : ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C)
    {w : Window} (hw : ∃ K : ℝ, ∀ᶠ k in atTop, |S (φ k) - center w (φ k)| ≤ K) (i : I) :
    0 < p i ↔ Optimal (adjust s a w) i := by
  have ho (j : I) (hj : 0 < p j) : Optimal (adjust s a w) j :=
    fun k ha => hj.ne' (hp.zero (h.ahead (i := k)
      (fun r => le_trans (show (s k).linear ≤ (s j).linear from ha.elim le_of_lt
        fun e => e.1.le) (h.lowest hp hj r)) hp.strict hd hw ha))
  refine ⟨ho i, fun hi => ?_⟩
  obtain ⟨j, hj⟩ := hp.positive
  have he := hi.eq_of_optimal (ho _ hj)
  have hl := congrArg Profile.linear he
  obtain ⟨K, hk⟩ := h.error_center (j := i) (h.lowest hp hj) hp.strict hd hw hl
  simp only [he, sub_self, sub_zero] at hk
  exact hp.survives hj hk

theorem recurrent_support (hφ : StrictMono φ) (hd : ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C)
    {w : Window} (hw : ∃ K : ℝ, ∀ᶠ k in atTop, |S (φ k) - center w (φ k)| ≤ K) :
    ∃ p, Returns F D p ∧ ∀ i, 0 < p i ↔ Optimal (adjust s a w) i := by
  obtain ⟨p, ψ, hψ, hp⟩ := extract F hφ
  obtain ⟨C, hc⟩ := hd
  obtain ⟨K, hk⟩ := hw
  have hd' : ∃ C : ℝ, ∀ᶠ k in atTop, D ((φ ∘ ψ) k) ≤ C :=
    ⟨C, hψ.tendsto_atTop.eventually hc⟩
  exact ⟨p, ⟨_, hp, hd'⟩, h.support_at (w := w) hp hd' ⟨K, hψ.tendsto_atTop.eventually hk⟩⟩

private theorem positive_center (hp : Limit F φ p) (hd : ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C)
    (hi : 0 < p i) (hj : 0 < p j) (ha : a j ≠ a i) :
    ∃ K : ℝ, ∀ᶠ k in atTop, |S (φ k) - center (cut s a i j) (φ k)| ≤ K := by
  have hl : (s j).linear = (s i).linear := le_antisymm
    (le_of_not_gt fun h₁ => hj.ne' (hp.zero ((h.higher i j h₁).comp hp.strict.tendsto_atTop)))
    (le_of_not_gt fun h₁ => hi.ne' (hp.zero ((h.higher j i h₁).comp hp.strict.tendsto_atTop)))
  obtain ⟨K, hk⟩ := h.error_at (h.lowest hp hi) hp.strict hd hl
  obtain ⟨L, hu⟩ := (hp.gap hi hj).abs.isBoundedUnder_le.eventually_le
  refine ⟨(L + K) / |a j - a i|, ?_⟩
  filter_upwards [hk, hu] with k h₁ h₂
  rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ha)), mul_comm,
    abs_sub_comm (S _), ← abs_mul, ← difference_cut hl ha]
  have he := (abs_sub _ _).trans (add_le_add h₂ h₁)
  rwa [sub_sub_cancel] at he

omit h [Nonempty I] [Fintype I] in
private theorem separate_cuts [Finite I] {T : Type*} [LinearOrder T] [DenselyOrdered T]
    [NoMinOrder T] [NoMaxOrder T] [Nonempty T] (f : I → T) (L U : I → Prop)
    (he : ∀ j k, L j → U k → f j < f k) :
    ∃ w, (∀ j, L j → f j < w) ∧ (∀ k, U k → w < f k) := by
  classical
  let := Fintype.ofFinite I
  let l := Finset.univ.filter L
  let u := Finset.univ.filter U
  have hl (j) : j ∈ l ↔ L j := by simp [l]
  have hu (j) : j ∈ u ↔ U j := by simp [u]
  by_cases h₁ : l.Nonempty
  · obtain ⟨j, hj, hj'⟩ := l.exists_max_image f h₁
    by_cases h₂ : u.Nonempty
    · obtain ⟨k, hk, hk'⟩ := u.exists_min_image f h₂
      obtain ⟨w, hw, hw'⟩ := exists_between (he j k ((hl _).mp hj) ((hu _).mp hk))
      exact ⟨w, fun _ h => (hj' _ ((hl _).mpr h)).trans_lt hw,
        fun _ h => hw'.trans_le (hk' _ ((hu _).mpr h))⟩
    obtain ⟨w, hw⟩ := exists_gt (f j)
    exact ⟨w, fun _ h => (hj' _ ((hl _).mpr h)).trans_lt hw,
      fun k h => (h₂ ⟨k, (hu _).mpr h⟩).elim⟩
  have hn (w) : ∀ j, L j → f j < w := fun j h => (h₁ ⟨j, (hl _).mpr h⟩).elim
  by_cases h₂ : u.Nonempty
  · obtain ⟨k, hk, hk'⟩ := u.exists_min_image f h₂
    obtain ⟨w, hw⟩ := exists_lt (f k)
    exact ⟨w, hn w, fun _ h => hw.trans_le (hk' _ ((hu _).mpr h))⟩
  exact ⟨Classical.arbitrary T, hn _, fun k h => (h₂ ⟨k, (hu _).mpr h⟩).elim⟩


private theorem open_interval (hp : Limit F φ p) (hd : ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C)
    (hi : 0 < p i) (hn : ∀ j, a j ≠ a i → p j = 0) :
    ∃ w, ∀ j, (s j).linear = (s i).linear → a j ≠ a i →
      (adjust s a w i).Ahead (adjust s a w j) := by
  have he (j) (hl : (s j).linear = (s i).linear) (ha : a j ≠ a i) :
      ∀ᶠ k in atTop, 0 < (a j - a i) * (center (cut s a i j) (φ k) - S (φ k)) := by
    obtain ⟨K, hk⟩ := h.error_at (h.lowest hp hi) hp.strict hd hl
    filter_upwards [hk, (hp.escape hi (hn j ha)).eventually_gt_atTop K] with k h₁ h₂
    rw [difference_cut hl ha] at h₁
    linarith [(abs_le.mp h₁).2]
  let L (j : I) := (s j).linear = (s i).linear ∧ a j < a i
  let U (j : I) := (s j).linear = (s i).linear ∧ a i < a j
  have hc (j k) (hj : L j) (hk : U k) : cut s a i j < cut s a i k := by
    have ht : ∀ᶠ n in atTop, center (cut s a i j) (φ n) < center (cut s a i k) (φ n) := by
      filter_upwards [he j hj.1 hj.2.ne, he k hk.1 hk.2.ne'] with n hl hu
      have h₁ := neg_of_mul_pos_right hl (sub_neg.mpr hj.2).le
      have h₂ := pos_of_mul_pos_right hu (sub_pos.mpr hk.2).le
      exact (sub_neg.mp h₁).trans (sub_pos.mp h₂)
    rcases lt_trichotomy (cut s a i j) (cut s a i k) with h | h | h
    · exact h
    · obtain ⟨n, hn⟩ := ht.exists
      rw [h] at hn
      exact (lt_irrefl _ hn).elim
    · obtain ⟨n, hn, hn'⟩ := (ht.and
        (((center_gap h).comp hp.strict.tendsto_atTop).eventually_gt_atTop 0)).exists
      exact (lt_asymm hn (sub_pos.mp hn')).elim
  obtain ⟨w, hl, hu⟩ := separate_cuts (cut s a i) L U hc
  refine ⟨w, fun j hj ha => ?_⟩
  rcases ha.lt_or_gt with h₁ | h₁
  · exact lower hj h₁ (hl j ⟨hj, h₁⟩)
  · exact upper hj h₁ (hu j ⟨hj, h₁⟩)

private theorem parallel (hp : Limit F φ p) (hd : ∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C)
    (hi : 0 < p i) (hl : (s j).linear = (s i).linear) (ha : a j = a i) (w : Window) :
    (0 < p j ∧ adjust s a w i = adjust s a w j) ∨
      (p j = 0 ∧ (adjust s a w i).Ahead (adjust s a w j)) := by
  obtain ⟨K, hk⟩ := h.error_at (h.lowest hp hi) hp.strict hd hl
  have hb : ∀ᶠ k in atTop, |F (φ k) j - F (φ k) i - ((adjust s a w j).score (φ k) -
      (adjust s a w i).score (φ k))| ≤ K := by
    filter_upwards [hk] with k hh
    rw [← difference_center]
    simpa only [difference, ha, sub_self, zero_mul] using hh
  rcases Profile.trichotomy (adjust s a w i) (adjust s a w j) with hu | hu | hu
  · exact .inr ⟨hp.zero (bounded_transfer (hu.gap.comp hp.strict.tendsto_atTop) hb), hu⟩
  · simp only [hu, sub_self, sub_zero] at hb
    exact .inl ⟨hp.survives hi hb, hu⟩
  · refine (hi.ne' (hp.zero (i := j)
      (bounded_transfer (hu.gap.comp hp.strict.tendsto_atTop) (K := K) ?_))).elim
    filter_upwards [hb] with n hn
    convert hn using 1
    rw [← abs_neg]
    congr 1
    simp only [Function.comp_def]
    ring

/-- Every cluster point on the controlled dates is supported on
the *entire* optimal set of one tilted profile. -/
theorem necessary (hr : Returns F D p) :
    ∃ w, ∀ j, 0 < p j ↔ Optimal (adjust s a w) j := by
  obtain ⟨φ, hp, hd⟩ := hr
  obtain ⟨i, hi⟩ := hp.positive
  by_cases h₁ : ∃ j, 0 < p j ∧ a j ≠ a i
  · obtain ⟨j, hj, ha⟩ := h₁
    exact ⟨cut s a i j, h.support_at hp hd (h.positive_center hp hd hi hj ha)⟩
  have hn (j) (ha : a j ≠ a i) : p j = 0 :=
    le_antisymm (le_of_not_gt fun h' => h₁ ⟨j, h', ha⟩) (hp.nonneg _)
  obtain ⟨w, hw⟩ := h.open_interval hp hd hi hn
  have he (j) : (0 < p j ∧ adjust s a w i = adjust s a w j) ∨
      (p j = 0 ∧ (adjust s a w i).Ahead (adjust s a w j)) := by
    rcases lt_trichotomy (s j).linear (s i).linear with hl | hl | hl
    · exact (hi.ne' (hp.zero ((h.higher j i hl).comp hp.strict.tendsto_atTop))).elim
    · by_cases ha : a j = a i
      · exact h.parallel hp hd hi hl ha w
      · exact .inr ⟨hn j ha, hw j hl ha⟩
    · exact .inr ⟨hp.zero ((h.higher i j hl).comp hp.strict.tendsto_atTop), .inl hl⟩
  obtain ⟨k, hk⟩ := exists_optimal (adjust s a w)
  have hik := ((he k).resolve_right fun h' => hk i h'.2).2
  refine ⟨w, fun j => ?_⟩
  rcases he j with ⟨hj, he⟩ | ⟨hz, hh⟩
  · exact iff_of_true hj fun v => by rw [← he, hik]; exact hk v
  · exact iff_of_false (by simp [hz]) fun h' => h' i hh

/-- Exact support classification. To use it, it suffices to know
that the scalar walk visits every logarithmic window. -/
theorem support_iff
    (hv : ∀ w, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C) ∧
      ∃ K : ℝ, ∀ᶠ k in atTop, |S (φ k) - center w (φ k)| ≤ K) (U : I → Prop) :
    (∃ p, Returns F D p ∧ ∀ i, 0 < p i ↔ U i) ↔
    ∃ w, ∀ i, Optimal (adjust s a w) i ↔ U i := by
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨w, hw⟩ := h.necessary hp
    exact ⟨w, fun i => (hw i).symm.trans (he i)⟩
  · rintro ⟨w, hw⟩
    obtain ⟨φ, hφ, hd, hx⟩ := hv w
    obtain ⟨p, hp, he⟩ := h.recurrent_support (w := w) hφ hd hx
    exact ⟨p, hp, fun i => (he i).trans (hw i)⟩

end Competition


/-- A strict optimum in some window. Other windows may have ties. -/
def Exposed (s : I → Profile) (a : I → ℝ) (i : I) : Prop :=
  ∃ w, ∀ j, j ≠ i → (adjust s a w i).Ahead (adjust s a w j)

/-- Point-mass subsequence, subject to the same bound on D. -/
def Wins (F : ℕ → I → ℝ) (D : ℕ → ℝ) (i : I) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C) ∧
    Tendsto (fun k => posterior (F (φ k)) i) atTop (𝓝 1)

/-- A path which visits every logarithmic window, with control on
the trajectory near each crossing. -/
structure Repeated (F : ℕ → I → ℝ) (s : I → Profile) (a : I → ℝ) (S D : ℕ → ℝ)
    : Prop extends Competition F s a S D where
  visit : ∀ w, ∃ C K φ, Walk.Passage S D (center w) C K φ

namespace Repeated

variable (h : Repeated F s a S D)
include h

theorem supports (U : I → Prop) :
    (∃ p, Returns F D p ∧ ∀ j, 0 < p j ↔ U j) ↔
    ∃ w, ∀ j, Optimal (adjust s a w) j ↔ U j := by
  refine h.support_iff ?_ U
  intro w
  obtain ⟨C, K, φ, hh⟩ := h.visit w
  exact ⟨φ, hh.strict, ⟨C, Eventually.of_forall fun k => (hh.start k).1⟩,
    K, Eventually.of_forall fun k => (hh.start k).2⟩

/-- A strict winner prevails for arbitrarily long consecutive runs.
The subsequence works for *every* fixed forward offset. -/
theorem runs (he : Exposed s a i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∃ C : ℝ, ∀ᶠ k in atTop, D (φ k) ≤ C) ∧
      ∀ r : ℕ, Tendsto (fun k => posterior (F (φ k + r)) i) atTop (𝓝 1) := by
  obtain ⟨w, hw⟩ := he
  obtain ⟨C, K, φ, hh⟩ := h.visit w
  refine ⟨φ, hh.strict, ⟨C, Eventually.of_forall fun k => (hh.start k).1⟩, fun r => ?_⟩
  have hφ : StrictMono (fun k => φ k + r) := fun i j h => Nat.add_lt_add_right (hh.strict h) _
  have he : ∀ᶠ k in atTop, D (φ k + r) ≤ C ∧
      |S (φ k + r) - center w (φ k + r)| ≤ (r + 1 : ℝ) * K := by
    have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hh.strict.tendsto_atTop)
    filter_upwards [ht.eventually_ge_atTop (r * K * 4)] with k hk
    exact hh.bound k r ((le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr hk)
  exact h.concentrate hφ ⟨C, he.mono fun _ hn => hn.1⟩ (w := w)
    ⟨_, he.mono fun _ hn => hn.2⟩ hw

theorem wins_iff (i : I) : Wins F D i ↔ Exposed s a i := by
  constructor
  · rintro ⟨φ, hφ, ⟨C, hc⟩, ht⟩
    obtain ⟨p, ψ, hψ, hp⟩ := extract F hφ
    obtain ⟨w, hw⟩ := h.necessary (p := p) ⟨_, hp, C, hψ.tendsto_atTop.eventually hc⟩
    have hi : p i = 1 := tendsto_nhds_unique (hp.tendsto i) (ht.comp hψ.tendsto_atTop)
    have ho := (hw i).mp (by rw [hi]; exact one_pos)
    refine ⟨w, fun j hj => ?_⟩
    have hz := hp.zero (((posterior_tendsto_one_iff (fun k => F (φ k)) i).mp ht
      j hj).comp hψ.tendsto_atTop)
    refine (ho.eq_or_ahead j).resolve_left fun he => ?_
    have hj' : Optimal (adjust s a w) j := fun k => by rw [← he]; exact ho k
    exact ((hw j).mpr hj').ne' hz
  · intro he
    obtain ⟨φ, hφ, hd, ht⟩ := h.runs he
    exact ⟨φ, hφ, hd, by simpa using ht 0⟩

theorem bursts (hi : Exposed s a i) (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ n in atTop, ∀ r ≤ m, 1 - ε < posterior (F (n + r)) i := by
  obtain ⟨φ, hφ, _, ht⟩ := h.runs hi
  have hu : ∀ᶠ k in atTop, ∀ r : Fin (m + 1), 1 - ε < posterior (F (φ k + r.val)) i :=
    eventually_all.mpr fun r => (ht r.val).eventually (lt_mem_nhds (sub_lt_self _ he))
  exact frequently_atTop.mpr fun N => by
    obtain ⟨k, hk, hn⟩ := (hu.and (hφ.tendsto_atTop.eventually_ge_atTop N)).exists
    exact ⟨φ k, hn, fun r hr => hk ⟨r, Nat.lt_succ_of_le hr⟩⟩

/-- Any infinite word of exposed phases, arbitrary holding times
and shrinking positive tolerances, on one fixed path. -/
theorem itinerary (v : ℕ → I) (hv : ∀ k, Exposed s a (v k)) (m : ℕ → ℕ)
    (ε : ℕ → ℝ) (he : ∀ k, 0 < ε k) :
    ∃ t : ℕ → ℕ, (∀ k, t k + m k < t (k + 1)) ∧
      ∀ k r, r ≤ m k → 1 - ε k < posterior (F (t k + r)) (v k) := by
  choose f hf hg using fun k N =>
    frequently_atTop'.mp (h.bursts (hv k) (m k) (he k)) N
  let t : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun k u => f (k + 1) (u + m k))
  refine ⟨t, fun k => hf (k + 1) (t k + m k), ?_⟩
  rintro (_ | k)
  · exact hg 0 0
  exact hg (k + 1) (t k + m k)

end Repeated

/-! ## Exact mixture weights with a vanishing residual -/

/-- Order-one corrections u determine weights within an optimal
set. A single scalar displacement z governs all surviving odds. -/
def Mixture (s : I → Profile) (a u p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∃ w z,
    (∀ i, 0 < p i ↔ Optimal (adjust s a w) i) ∧
    ∀ i j, 0 < p i → 0 < p j → log (p i / p j) = u j - u i - (a j - a i) * z

/-- The exact local expansion is needed only for differences between
minimum-loss competitors. A common random offset cancels. -/
structure Sharp (F : ℕ → I → ℝ) (s : I → Profile) (a : I → ℝ) (S : ℕ → ℝ)
    (u : I → ℝ) : Prop where
  higher : ∀ i j, (s i).linear < (s j).linear → Tendsto (fun n => F n j - F n i) atTop atTop
  error : ∀ i j, Lowest s i → (s j).linear = (s i).linear →
    Tendsto (fun n => F n j - F n i - difference s a i j n (S n)) atTop (𝓝 (u j - u i))

namespace Sharp

variable {u : I → ℝ} {w : Window} {z : ℝ} (h : Sharp F s a S u)

omit [Fintype I] [Nonempty I] in
theorem lowest (ho : Optimal (adjust s a w) i) : Lowest s i := by
  intro j
  rcases ho.eq_or_ahead j with he | hl | ⟨he, _⟩
  · exact (congrArg Profile.linear he).le
  · exact hl.le
  · exact he.le

include h

omit [Fintype I] [Nonempty I] in
theorem competition : Competition F s a S 0 := by
  refine ⟨h.higher, fun i j hi hj _ => ?_⟩
  obtain ⟨K, hk⟩ := (h.error i j hi hj).abs.isBoundedUnder_le.eventually_le
  exact ⟨K, hk.mono fun _ hn _ => hn⟩

omit [Fintype I] [Nonempty I] in
theorem tied (hi : Optimal (adjust s a w) i) (hj : Optimal (adjust s a w) j) :
    Tendsto (fun n => F n j - F n i + (a j - a i) * (S n - center w n))
      atTop (𝓝 (u j - u i)) := by
  have he := hj.eq_of_optimal hi
  have hl := congrArg Profile.linear he
  refine (h.error i j (lowest hi) hl).congr fun n => ?_
  have hg := difference_center s a i j w n
  rw [he, sub_self] at hg
  unfold difference at hg ⊢
  linear_combination -hg

omit [Fintype I] [Nonempty I] in
theorem gap (hi : Optimal (adjust s a w) i) (hj : Optimal (adjust s a w) j)
    (hφ : StrictMono φ) (hz : Tendsto (fun k => S (φ k) - center w (φ k)) atTop (𝓝 z)) :
    Tendsto (fun k => F (φ k) j - F (φ k) i) atTop (𝓝 (u j - u i - (a j - a i) * z)) := by
  simpa only [Function.comp_def, Pi.sub_apply, add_sub_cancel_right] using
    ((h.tied hi hj).comp hφ.tendsto_atTop).sub (hz.const_mul (a j - a i))

/-- If two distinct slopes survive, their limiting odds pin the
displacement. Otherwise the remaining odds are independent of it. -/
theorem necessary (hp : Limit F φ p) : Mixture s a u p := by
  obtain ⟨w, hw⟩ := h.competition.necessary
    (p := p) ⟨φ, hp, 0, Eventually.of_forall fun _ => le_rfl⟩
  have ht (i j) (hi : 0 < p i) (hj : 0 < p j) :=
    (h.tied ((hw i).mp hi) ((hw j).mp hj)).comp hp.strict.tendsto_atTop
  refine ⟨hp.nonneg, hp.total, w, ?_⟩
  by_cases hd : ∃ i j, 0 < p i ∧ 0 < p j ∧ a j ≠ a i
  · obtain ⟨i, j, hi, hj, ha⟩ := hd
    have hz : Tendsto (fun k => S (φ k) - center w (φ k))
        atTop (𝓝 ((u j - u i - log (p i / p j)) / (a j - a i))) := by
      refine (((ht i j hi hj).sub (hp.gap hi hj)).div_const (a j - a i)).congr fun k => ?_
      simp only [Function.comp_apply, add_sub_cancel_left]
      exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha)
    exact ⟨_, hw, fun x y hx hy => tendsto_nhds_unique (hp.gap hx hy)
      (h.gap ((hw x).mp hx) ((hw y).mp hy) hp.strict hz)⟩
  refine ⟨0, hw, fun i j hi hj => ?_⟩
  have ha := not_ne_iff.mp fun h' => hd ⟨i, j, hi, hj, h'⟩
  have hf := ht i j hi hj
  simp only [Function.comp_def, ha, sub_self, zero_mul, add_zero, sub_zero] at hf ⊢
  exact tendsto_nhds_unique (hp.gap hi hj) hf

/-- A prescribed displacement realizes the whole probability vector
simultaneously. The coordinates outside the optimal set tend to zero. -/
theorem realize (hn : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hw : ∀ i, 0 < p i ↔ Optimal (adjust s a w) i)
    (he : ∀ i j, 0 < p i → 0 < p j → log (p i / p j) = u j - u i - (a j - a i) * z)
    (hφ : StrictMono φ) (hz : Tendsto (fun k => S (φ k) - center w (φ k)) atTop (𝓝 z)) :
    Limit F φ p := by
  obtain ⟨i, ho⟩ := exists_optimal (adjust s a w)
  have hi := (hw i).mpr ho
  have hr (j) : Tendsto (fun k => exp (F (φ k) i - F (φ k) j)) atTop (𝓝 (p j / p i)) := by
    by_cases hj : 0 < p j
    · have hg := h.gap ((hw j).mp hj) ho hφ hz
      rw [← he j i hj hi] at hg
      simpa only [exp_log (div_pos hj hi)] using hg.rexp
    have ha := (ho.eq_or_ahead j).resolve_left fun e =>
      hj ((hw j).mpr fun k => by rw [← e]; exact ho k)
    have hg := h.competition.ahead (lowest ho) hφ ⟨0, Eventually.of_forall fun _ => le_rfl⟩
      hz.abs.isBoundedUnder_le.eventually_le ha
    rw [le_antisymm (le_of_not_gt hj) (hn j), zero_div]
    simpa only [Function.comp_def, neg_sub] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)
  have hs : ∑ j, p j / p i = (p i)⁻¹ := by rw [← Finset.sum_div, ht, one_div]
  have hl := posterior_tendsto_of_ratios (fun k => F (φ k)) i (fun j => p j / p i) hr
    (by rw [hs]; exact inv_pos.mpr hi)
  rw [hs, inv_inv] at hl
  refine ⟨hφ, fun j => ?_⟩
  have hm := (hr j).mul hl
  rw [div_mul_cancel₀ _ hi.ne'] at hm
  refine hm.congr fun k => ?_
  rw [← odds, div_mul_cancel₀ _ (posterior_pos _ _).ne']

/-- Full cluster set, without conditioning on a guard statistic. -/
theorem limits_iff
    (hv : ∀ w z, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => S (φ k) - center w (φ k)) atTop (𝓝 z)) (p : I → ℝ) :
    (∃ φ, Limit F φ p) ↔ Mixture s a u p := by
  refine ⟨fun ⟨_, hp⟩ => h.necessary hp, ?_⟩
  rintro ⟨hn, ht, w, z, hw, he⟩
  obtain ⟨φ, hφ, hz⟩ := hv w z
  exact ⟨φ, h.realize hn ht hw he hφ hz⟩

end Sharp

/-! ## The whole lower envelope is strict -/

/-- The closed edges between consecutive slopes, including all
vertices. No point may put positive mass on both sides of a slope. -/
def Adjacent (a p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    ∀ i j, 0 < p i → 0 < p j → ∀ k, a i < a k → ¬ a k < a j

section
omit [Fintype I] [Nonempty I]

private theorem move {w v : Window}
    (h : (adjust s a w i).Ahead (adjust s a w j))
    (hd : (w ≤ v ∧ a j ≤ a i) ∨ (v ≤ w ∧ a i ≤ a j)) :
    (adjust s a v i).Ahead (adjust s a v j) := by
  have hu {x y : Window} (hxy : x ≤ y) : ∀ᶠ n in atTop, center x n ≤ center y n := by
    rcases hxy.eq_or_lt with rfl | h'
    · exact Eventually.of_forall fun _ => le_rfl
    exact ((center_gap h').eventually_ge_atTop 0).mono fun _ hn => sub_nonneg.mp hn
  have he : ∀ᶠ n in atTop, 0 ≤ (a i - a j) * (center v n - center w n) := by
    rcases hd with ⟨hw, ha⟩ | ⟨hw, ha⟩
    · exact (hu hw).mono fun _ hn => mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hn)
    exact (hu hw).mono fun _ hn =>
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr hn)
  apply (Profile.gap_iff _ _).mp
  refine tendsto_atTop_mono' atTop ?_ h.gap
  filter_upwards [he] with n hn
  rw [← difference_center, ← difference_center]
  unfold difference
  linarith

theorem Exposed.optimal {w : Window}
    (h : ∀ j, j ≠ i → (adjust s a w i).Ahead (adjust s a w j)) :
    Optimal (adjust s a w) i := by
  intro j hj
  by_cases he : j = i
  · exact (adjust s a w i).not_ahead_self (he ▸ hj)
  obtain ⟨_, hn, hn'⟩ := ((hj.gap.eventually_gt_atTop 0).and
    ((h j he).gap.eventually_gt_atTop 0)).exists
  exact lt_asymm (sub_pos.mp hn) (sub_pos.mp hn')

theorem Exposed.distinct (hi : Exposed s a i) (hj : Exposed s a j) (hij : i ≠ j) :
    a i ≠ a j := by
  obtain ⟨w, hw⟩ := hi
  obtain ⟨v, hv⟩ := hj
  intro he
  exact Exposed.optimal hv i (move (hw j hij.symm)
    ((le_total w v).imp (fun h => ⟨h, he.ge⟩) (fun h => ⟨h, he.le⟩)))

/-- Two simultaneous optima cannot straddle a strictly exposed
phase. This implication needs no assumptions about other slopes. -/
theorem Exposed.between {w : Window} {k : I} (hk : Exposed s a k)
    (hi : Optimal (adjust s a w) i) (hj : Optimal (adjust s a w) j)
    (hl : a i < a k) (hr : a k < a j) : False := by
  obtain ⟨v, hv⟩ := hk
  rcases le_total v w with h | h
  · exact hi k (move (hv i (ne_of_apply_ne a hl.ne)) (.inl ⟨h, hl.le⟩))
  exact hj k (move (hv j (ne_of_apply_ne a hr.ne')) (.inr ⟨h, hr.le⟩))

/-- The crossing of consecutive exposed competitors is on the
lower envelope. No third competitor ties there. -/
theorem edge (hi : Exposed s a i) (hj : Exposed s a j)
    (hij : a i < a j) (had : ∀ k, a i < a k → ¬ a k < a j) :
    ∃ w, ∀ k, Optimal (adjust s a w) k ↔ k = i ∨ k = j := by
  obtain ⟨l, hl⟩ := hi
  obtain ⟨r, hr⟩ := hj
  let w := cut s a i j
  have hn := ne_of_apply_ne a hij.ne
  have he : adjust s a w i = adjust s a w j := by
    have hh := (sub_pos.mpr hij).ne'
    refine Profile.ext (le_antisymm (Sharp.lowest (Exposed.optimal hl) j)
      (Sharp.lowest (Exposed.optimal hr) i)) ?_ ?_ <;>
      simp only [w, adjust, cut, ofLex_toLex] <;> field_simp <;> ring
  have hw : l ≤ w := by
    refine le_of_not_gt fun h => ?_
    have hh := move (hl j hn.symm) (.inr ⟨h.le, hij.le⟩)
    rw [he] at hh
    exact (adjust s a w j).not_ahead_self hh
  have hw' : w ≤ r := by
    refine le_of_not_gt fun h => ?_
    have hh := move (hr i hn) (.inl ⟨h.le, hij.le⟩)
    rw [he] at hh
    exact (adjust s a w j).not_ahead_self hh
  have hg (k) (hk : k ≠ i) (hk' : k ≠ j) : (adjust s a w i).Ahead (adjust s a w k) := by
    rcases lt_or_ge (a i) (a k) with h | h
    · rw [he]
      exact move (hr k hk') (.inr ⟨hw', le_of_not_gt (had k h)⟩)
    exact move (hl k hk) (.inl ⟨hw, h⟩)
  have ho : Optimal (adjust s a w) i := by
    intro k hk
    by_cases hi : k = i
    · exact (adjust s a w i).not_ahead_self (hi ▸ hk)
    by_cases hj : k = j
    · rw [hj, he] at hk
      exact (adjust s a w j).not_ahead_self hk
    obtain ⟨_, hx, hy⟩ := ((hk.gap.eventually_gt_atTop 0).and
      ((hg k hi hj).gap.eventually_gt_atTop 0)).exists
    exact lt_asymm (sub_pos.mp hx) (sub_pos.mp hy)
  refine ⟨w, fun k => ⟨fun hk => or_iff_not_imp_left.mpr fun hki =>
    Classical.byContradiction fun hkj => hk i (hg k hki hkj), ?_⟩⟩
  rintro (rfl|rfl)
  · exact ho
  exact fun k => by rw [← he]; exact ho k

end

omit [Nonempty I] in
/-- When every candidate can win strictly, all and only mixtures
of consecutive phases occur. The constants u affect the displacement
needed to realize a mixture, but no longer restrict the set itself. -/
theorem mixture_iff_adjacent (h : ∀ i, Exposed s a i) (u p : I → ℝ) :
    Mixture s a u p ↔ Adjacent a p := by
  classical
  constructor
  · rintro ⟨hn, ht, w, _, ho, _⟩
    exact ⟨hn, ht, fun i j hi hj k =>
      (h k).between ((ho i).mp hi) ((ho j).mp hj)⟩
  rintro ⟨hn, ht, ha⟩
  have hinj : Function.Injective a :=
    fun i j he => Classical.byContradiction fun h' => (h i).distinct (h j) h' he
  let U := Finset.univ.filter fun i => 0 < p i
  have hu (k) : k ∈ U ↔ 0 < p k := by simp [U]
  have hp : U.Nonempty := by
    by_contra hl
    have he := Finset.sum_nonpos (s := Finset.univ) fun i _ =>
      le_of_not_gt fun hi => hl ⟨i, (hu i).mpr hi⟩
    rw [ht] at he
    exact one_pos.not_ge he
  obtain ⟨i, hi, hl⟩ := Finset.exists_min_image U a hp
  obtain ⟨j, hj, hr⟩ := Finset.exists_max_image U a hp
  have h₁ := (hu i).mp hi
  have h₂ := (hu j).mp hj
  have hs (k) : 0 < p k ↔ k = i ∨ k = j := by
    refine ⟨fun hk => ?_, by rintro (rfl|rfl) <;> assumption⟩
    have hm := (hu k).mpr hk
    rcases (hl k hm).eq_or_lt with he|he
    · exact .inl (hinj he.symm)
    exact .inr (hinj (le_antisymm (hr k hm) (le_of_not_gt (ha i j h₁ h₂ k he))))
  refine ⟨hn, ht, ?_⟩
  rcases (hl j hj).eq_or_lt with he|he
  · obtain rfl := hinj he
    simp only [or_self] at hs
    obtain ⟨w, hw⟩ := h i
    refine ⟨w, 0, fun k => (hs k).trans ?_, fun x y hx hy => ?_⟩
    · exact ⟨fun e => e.symm ▸ Exposed.optimal hw, fun ho =>
        Classical.byContradiction fun hn => ho i (hw k hn)⟩
    rw [(hs x).mp hx, (hs y).mp hy, div_self h₁.ne', log_one]
    ring
  obtain ⟨w, hw⟩ := edge (h i) (h j) he (ha i j h₁ h₂)
  let z := (u j - u i - log (p i / p j)) / (a j - a i)
  have hz : (a j - a i) * z = u j - u i - log (p i / p j) :=
    mul_div_cancel₀ _ (sub_pos.mpr he).ne'
  refine ⟨w, z, fun k => (hs k).trans (hw k).symm, fun x y hx hy => ?_⟩
  rw [log_div hx.ne' hy.ne']
  rw [log_div h₁.ne' h₂.ne', sub_mul] at hz
  rcases (hs x).mp hx with rfl|rfl <;> rcases (hs y).mp hy with rfl|rfl <;>
    rw [sub_mul] <;> linarith

end Line


namespace Basin

variable {I X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} {P : Measure Ω} {Xs : ℕ → Ω → X} {β : ℝ}
  {D : I → Basin q} {a : I → ℝ} {f : X → ℝ}

/-- Affine-line geometry for the minimum-loss references. The
higher-loss alternatives and the parameter dimensions are unrestricted.
The direction f is centered under the true law and nondegenerate. -/
structure OnLine (D : I → Basin q) (a : I → ℝ) (f : X → ℝ) : Prop where
  centered : ∫ x, f x ∂q = 0
  variance : 0 < ProbabilityTheory.variance f q
  parallel : ∀ i j, (∀ k, (D i).loss ≤ (D k).loss) → (D j).loss = (D i).loss →
    (D j).contrast (D i) =ᵐ[q] fun x => (a j - a i) * f x

/-- All dates for every minimum-loss pair. -/
theorem OnLine.fit [Finite I] (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ i j, (∀ k, (D i).loss ≤ (D k).loss) → (D j).loss = (D i).loss →
      ∀ n : ℕ, n * (D i).fit Xs (n, ω) - n * (D j).fit Xs (n, ω) =
        (a j - a i) * Walk.sum f Xs n ω := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases he : (∀ k, (D i).loss ≤ (D k).loss) ∧ (D j).loss = (D i).loss
  · filter_upwards [ae_all_iff.mpr fun k => (hiid.measurePreserving k).quasiMeasurePreserving.ae
      (h.parallel i j he.1 he.2)] with ω hw _ _ n
    rw [← contrast_sum, Walk.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hw k
  exact Eventually.of_forall fun _ hi hj => (he ⟨hi, hj⟩).elim

/-- Singular penalties at fixed inverse temperature, after
separating competitors with higher losses. -/
def fixedProfile (D : I → Basin q) (i : I) : Profile :=
  ⟨(D i).loss, (D i).lam, (D i).m - 1⟩

variable [Fintype X] [Nonempty X] [MeasurableSingletonClass X]

omit [MeasurableSpace Ω] [MeasurableSingletonClass X] in
theorem bounded_residual [IsProbabilityMeasure q] (B : Basin q) {ω : Ω}
    (hw : Frequencies.Regular q Xs ω) (hβ : 0 < β) (C : ℝ) :
    ∃ K : ℝ, ∀ᶠ n in atTop, Frequencies.countError q Xs n ω ≤ C →
      |B.residual β Xs (n, ω)| ≤ K := by
  obtain ⟨V, hv⟩ := B.exists_momentBound
  obtain ⟨b, hb⟩ := B.residual_envelope Xs hβ hv
  refine ⟨b + sensitivity q β V * C, ?_⟩
  filter_upwards [hb ω hw] with n hn hc
  exact hn.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (sensitivity_nonneg hβ hv.pos)))

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P]

/-- All temperatures and constant log-prior shifts work on one common full-measure
event. They may also be chosen after observing the data. -/
theorem OnLine.competition [Finite I] (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ β : ℝ, 0 < β → ∀ v : I → ℝ,
    Line.Competition (fun n => energies D β Xs (n, ω) + v) (fixedProfile D) a
      (fun n => β * Walk.sum f Xs n ω) (fun n => Frequencies.countError q Xs n ω) := by
  filter_upwards [h.fit hiid, ae_all_iff.mpr fun i => (D i).energy_all hiid,
    Frequencies.regular hiid] with ω he hu hw β hβ v
  have ht (i : I) := hu i β hβ
  have hb (i : I) := (D i).bounded_residual hw hβ
  constructor
  · intro i j hl
    have hg : Tendsto (fun n => (D j).energy β Xs (n, ω) - (D i).energy β Xs (n, ω))
        atTop atTop := by
      refine Profile.gap_of_linear tendsto_natCast_atTop_atTop ?_
        (sub_pos.mpr (mul_lt_mul_of_pos_left hl hβ))
      simpa only [sub_div, fixedProfile] using (ht j).sub (ht i)
    refine (tendsto_atTop_add_const_right _ (v j - v i) hg).congr fun n => ?_
    rw [Pi.add_apply, Pi.add_apply, energies, energies]
    ring
  · intro i j hi hl C
    obtain ⟨K, hk⟩ := hb i C
    obtain ⟨L, hu⟩ := hb j C
    refine ⟨L + K + |v j - v i|, ?_⟩
    filter_upwards [hk, hu] with n hn hn' hC
    have ha := (abs_sub _ _).trans (add_le_add (hn' hC) (hn hC))
    refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add ha (le_refl |v j - v i|)))
    apply le_of_eq
    change (D j).loss = (D i).loss at hl
    have hh := he i j hi hl n
    simp only [energies, Pi.add_apply, energy_eq, Line.difference, Profile.score, fixedProfile,
      penalty, hl]
    congr 1
    linear_combination -β * hh

omit [IsProbabilityMeasure P] in
theorem OnLine.passages (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ β : ℝ, 0 < β → ∀ w : Line.Window, ∃ C K φ,
      Walk.Passage (fun n => β * Walk.sum f Xs n ω) (fun n => Frequencies.countError q Xs n ω)
        (Line.center w) C K φ := by
  obtain ⟨C, hc⟩ := Walk.crossings hiid h.centered h.variance
  filter_upwards [hc] with ω hw β hβ w
  have ht : Walk.Target (Line.center w) := by
    simpa only [add_zero] using!
      (Walk.Target.logs (ofLex w).1 (ofLex w).2 0).1
  obtain ⟨K, φ, hφ⟩ := hw.passage (Walk.bounded_steps _ _ _) (ht.scale β⁻¹)
  refine ⟨C, max K (β * K), φ, hφ.pos.trans_le (le_max_left _ _), hφ.strict, ?_⟩
  intro n r hr
  have hh := hφ.bound n r ((mul_le_mul_of_nonneg_left (le_max_left K (β * K))
    (Nat.cast_nonneg r)).trans hr)
  refine ⟨hh.1, ?_⟩
  have he := mul_le_mul_of_nonneg_left hh.2 hβ.le
  rw [← abs_of_pos hβ, ← abs_mul, abs_of_pos hβ, mul_sub, mul_inv_cancel_left₀ hβ.ne'] at he
  refine he.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- On a single iid path the support classification and the
arbitrary-word theorem both apply to actual empirical evidence. -/
theorem OnLine.repeated [Finite I] (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ β : ℝ, 0 < β → ∀ v : I → ℝ,
    Line.Repeated (fun n => energies D β Xs (n, ω) + v) (fixedProfile D) a
      (fun n => β * Walk.sum f Xs n ω) (fun n => Frequencies.countError q Xs n ω) := by
  filter_upwards [h.competition hiid, h.passages hiid] with ω hw hh β hβ v
  exact ⟨hw β hβ v, hh β hβ⟩

end Basin

end Rati.SLT.Phase
