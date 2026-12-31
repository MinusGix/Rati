/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.GibbsFamily
import RatiSLT.Phase.Robustness
import RatiSLT.Phase.Synchrony

/-!
# Posterior mixtures when only some tilts recur

Allow arbitrary diverging primary and secondary clocks U and V,
with V = o(U). For the empirical application they are log(nβ)
and log log(nβ). A scalar fluctuation Y changes the penalties of
all minimum-loss basins at once. Its normalized cluster interval
may be bounded at either clock.

A window is a pair of tilts. Coverage ensures no other limiting
supports occur. Visits at finite displacements realize the full
Gibbs curve inside each window. Taking its closure retains extreme
limits at the ends of the accessible region. Two readers on the
same fluctuation can share a report only at a *common* window.
-/

noncomputable section

namespace Rati.SLT.Phase.Line

open Filter Real Set Function Topology

variable {U V Y : ℕ → ℝ} {W : Set Window} {r : ℝ}

/-- The deterministic part of a tilted free energy gap. -/
def gap (U V Y : ℕ → ℝ) (d e a : ℝ) (n : ℕ) := d * U n + e * V n - a * Y n

def displacement (U V Y : ℕ → ℝ) (w : Window) (n : ℕ) :=
  Y n - ((ofLex w).1 * U n + (ofLex w).2 * V n)

def favorable (w : Window) (d e a : ℝ) :=
  0 < d - a * (ofLex w).1 ∨ d - a * (ofLex w).1 = 0 ∧ 0 < e - a * (ofLex w).2

/-- A finite bound on the secondary cut locations allows one
subsequence to serve several different experiments at once. -/
def Covers (U V Y : ℕ → ℝ) (W : Set Window) :=
  ∀ (M : ℝ), 0 < M → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ w ∈ W, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ d e a, |e / a| ≤ M → favorable w d e a →
        Tendsto (gap U V Y d e a ∘ φ ∘ ψ) atTop atTop

structure Scales (U V : ℕ → ℝ) : Prop where
  first : Tendsto U atTop atTop
  second : Tendsto V atTop atTop
  slower : Tendsto (fun n => V n / U n) atTop (𝓝 0)

/-- The same collection of windows both covers and is attained. -/
structure Scan (U V Y : ℕ → ℝ) (W : Set Window) : Prop extends Scales U V where
  covers : Covers U V Y W
  visits : ∀ w ∈ W, ∀ t : ℝ, MapClusterPt t atTop (displacement U V Y w)

def strip (r : ℝ) : Set Window := {w | |(ofLex w).1| ≤ r}
def segment (r : ℝ) : Set Window := {w | (ofLex w).1 = 0 ∧ |(ofLex w).2| ≤ r}

private theorem clipped {M e a y : ℝ} (hh : |e / a| ≤ M)
    (hp : 0 < e - a * max (-M) (min M y)) :
    e - a * max (-M) (min M y) ≤ e - a * y := by
  rcases lt_or_ge y (-M) with h|h
  · rw [max_eq_left ((min_le_right M y).trans h.le)] at hp ⊢
    apply sub_le_sub_left
    refine mul_le_mul_of_nonneg_left h.le (le_of_not_gt fun ha => ?_)
    have hl := (le_div_iff_of_neg ha).mp (abs_le.mp hh).1
    linarith
  have hm := (abs_nonneg _).trans hh
  rw [max_eq_right (le_min (neg_le_self hm) h)] at hp ⊢
  rcases le_total y M with hy|hy
  · rw [min_eq_right hy]
  rw [min_eq_left hy] at hp ⊢
  apply sub_le_sub_left
  refine mul_le_mul_of_nonpos_left hy (le_of_not_gt fun ha => ?_)
  have hl := (div_le_iff₀ ha).mp (abs_le.mp hh).2
  linarith

private theorem first_gap (h : Scales U V) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hy : Tendsto (fun n => Y (φ n) / U (φ n)) atTop (𝓝 r))
    {d e a : ℝ} (hd : 0 < d - a * r) :
    Tendsto (gap U V Y d e a ∘ φ) atTop atTop := by
  have he := (((h.slower.comp hφ).const_mul e).const_add d).sub (hy.const_mul a)
  rw [mul_zero, add_zero] at he
  refine ((h.first.comp hφ).atTop_mul_pos hd he).congr' ?_
  filter_upwards [hφ.eventually (h.first.eventually_gt_atTop 0)] with n hn
  simp only [comp_apply, gap]
  field_simp

/-- Primary fluctuations. Truncate the secondary residual beyond
all relevant cut locations before extracting a convergent subsequence.
This also covers secondary displacements escaping to infinity. -/
theorem Scales.strip_cover (H : Scales U V)
    (ht : CompactTrace (fun n => Y n / U n) (Icc (-r) r)) :
    Covers U V Y (strip r) := by
  intro M hM φ hφ
  obtain ⟨x,hx,ψ,hψ,hu⟩ := ht.select φ hφ
  let ρ := φ ∘ ψ
  let t (n : ℕ) := (Y (ρ n) - x * U (ρ n)) / V (ρ n)
  let z (n : ℕ) := max (-M) (min M (t n))
  have hb (n) : z n ∈ Icc (-M) M :=
    ⟨le_max_left .., max_le (neg_le_self hM.le) (min_le_left ..)⟩
  obtain ⟨y,hy,χ,hχ,hz⟩ := isCompact_Icc.tendsto_subseq hb
  have hρ : StrictMono ρ := hφ.comp hψ
  have hθ := (hρ.comp hχ).tendsto_atTop
  refine ⟨toLex (x,y),abs_le.mpr hx,ψ ∘ χ,hψ.comp hχ,fun d e a ha hf => ?_⟩
  change 0 < d - a*x ∨ d - a*x = 0 ∧ 0 < e - a*y at hf
  rcases hf with h|⟨h,h'⟩
  · exact first_gap H hθ (hu.comp hχ.tendsto_atTop) h
  have he := (hz.const_mul a).const_sub e
  refine tendsto_atTop_mono' _ ?_ ((H.second.comp hθ).atTop_mul_pos h' he)
  filter_upwards [he.eventually_const_lt h', hθ.eventually (H.second.eventually_gt_atTop 0)]
    with n hn hn'
  change V (ρ (χ n)) * (e - a * z (χ n)) ≤ d * U (ρ (χ n)) + e * V (ρ (χ n)) - a * Y (ρ (χ n))
  refine (mul_le_mul_of_nonneg_left (clipped (y := t (χ n)) ha hn) hn'.le).trans_eq ?_
  rw [sub_eq_zero.mp h]
  simp only [t, comp_apply]
  change 0 < V (ρ (χ n)) at hn'
  field_simp
  ring

/-- Secondary fluctuations. The primary tilt vanishes and the
secondary tilt stays inside a closed interval. -/
theorem Scales.segment_cover (H : Scales U V)
    (ht : CompactTrace (fun n => Y n / V n) (Icc (-r) r)) :
    Covers U V Y (segment r) := by
  intro M _ φ hφ
  obtain ⟨y,hy,ψ,hψ,hu⟩ := ht.select φ hφ
  let ρ := φ ∘ ψ
  have hρ : Tendsto ρ atTop atTop := (hφ.comp hψ).tendsto_atTop
  refine ⟨toLex (0,y),⟨rfl,abs_le.mpr hy⟩,ψ,hψ,fun d e a _ hf => ?_⟩
  change 0 < d - a*0 ∨ d - a*0 = 0 ∧ 0 < e - a*y at hf
  rcases hf with h|⟨h,h'⟩
  · refine first_gap H hρ ?_ h
    have he := hu.mul (H.slower.comp hρ)
    rw [mul_zero] at he
    refine he.congr' ?_
    filter_upwards [hρ.eventually (H.second.eventually_gt_atTop 0)] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  have he := (hu.const_mul a).const_sub e
  refine ((H.second.comp hρ).atTop_mul_pos h' he).congr' ?_
  filter_upwards [hρ.eventually (H.second.eventually_gt_atTop 0)] with n hn
  change V (ρ n) * (e-a*(Y (ρ n)/V (ρ n))) = d * U (ρ n) + e * V (ρ n) - a * Y (ρ n)
  simp only [mul_zero,sub_zero] at h
  rw [h]
  field_simp
  ring


variable {w : Window} {φ : ℕ → ℕ}

theorem Scales.at_window (h : Scales U V) (hφ : Tendsto φ atTop atTop)
    {t : ℝ} (hx : Tendsto (displacement U V Y w ∘ φ) atTop (𝓝 t))
    {d e a : ℝ} (hh : favorable w d e a) :
    Tendsto (gap U V Y d e a ∘ φ) atTop atTop := by
  have ht : Tendsto (fun n => (d - a * (ofLex w).1) * U (φ n) +
        (e - a * (ofLex w).2) * V (φ n)) atTop atTop := by
    rcases hh with hh|⟨he,hv⟩
    · have hg := ((h.slower.comp hφ).const_mul (e - a * (ofLex w).2)).const_add
        (d - a * (ofLex w).1)
      rw [mul_zero, add_zero] at hg
      refine ((h.first.comp hφ).atTop_mul_pos hh hg).congr' ?_
      filter_upwards [hφ.eventually (h.first.eventually_gt_atTop 0)] with n hn
      simp only [comp_apply]
      field_simp
    simpa only [comp_apply, he, zero_mul, zero_add] using (h.second.comp hφ).const_mul_atTop hv
  refine (ht.atTop_add (hx.const_mul (-a))).congr fun n => ?_
  simp only [comp_apply, displacement, gap]
  ring

variable {I J : Type*} {s : I → Profile} {a u p : I → ℝ} {F : ℕ → I → ℝ}

/-- A clock-independent version of the minimum-loss expansion.
The terminal offsets can include arbitrary prior and amplitude terms. -/
structure Expansion (F : ℕ → I → ℝ) (s : I → Profile) (a u : I → ℝ)
    (U V Y : ℕ → ℝ) : Prop where
  higher : ∀ i j, Lowest s i → (s i).linear < (s j).linear →
    Tendsto (fun n => F n j - F n i) atTop atTop
  error : ∀ i j, Lowest s i → (s j).linear = (s i).linear →
    Tendsto (fun n => F n j - F n i - gap U V Y
      ((s j).logCoeff - (s i).logCoeff) ((s i).logLogCoeff - (s j).logLogCoeff)
      (a j - a i) n) atTop (𝓝 (u j - u i))

def active (s : I → Profile) (a : I → ℝ) (w : Window) :=
  {i | Optimal (adjust s a w) i}

/-- Strict decisions at the specified window persist on these dates. -/
def Orders (s : I → Profile) (a : I → ℝ) (U V Y : ℕ → ℝ) (φ : ℕ → ℕ) (w : Window) :=
  ∀ i j, favorable w ((s j).logCoeff - (s i).logCoeff)
    ((s i).logLogCoeff - (s j).logLogCoeff) (a j - a i) →
      Tendsto (gap U V Y ((s j).logCoeff - (s i).logCoeff)
        ((s i).logLogCoeff - (s j).logLogCoeff) (a j - a i) ∘ φ) atTop atTop

private theorem bound_cuts [Finite I] (s : I → Profile) (a : I → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i j, |((s i).logLogCoeff - (s j).logLogCoeff) / (a j - a i)| ≤ M := by
  let g := fun x : I × I =>
    |((s x.1).logLogCoeff - (s x.2).logLogCoeff) / (a x.2 - a x.1)|
  obtain ⟨M,hM⟩ := (finite_range g).bddAbove
  exact ⟨max 1 M,one_pos.trans_le (le_max_left ..),fun i j =>
    (hM (mem_range_self (f := g) (i,j))).trans (le_max_right ..)⟩

/-- Two choices of local models on the same stream can always use
the same tilt, including when a secondary displacement diverges. -/
theorem Scan.joint [Finite I] [Finite J] (H : Scan U V Y W) (s : I → Profile) (a : I → ℝ)
    (s' : J → Profile) (a' : J → ℝ) (hφ : StrictMono φ) :
    ∃ w ∈ W, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Orders s a U V Y (φ ∘ ψ) w ∧ Orders s' a' U V Y (φ ∘ ψ) w := by
  obtain ⟨M,hM,he⟩ := bound_cuts s a
  obtain ⟨N,_,hf⟩ := bound_cuts s' a'
  obtain ⟨w,hw,ψ,hψ,ht⟩ := H.covers (max M N) (hM.trans_le (le_max_left ..)) φ hφ
  exact ⟨w,hw,ψ,hψ,fun i j => ht _ _ _ ((he i j).trans (le_max_left ..)),
    fun i j => ht _ _ _ ((hf i j).trans (le_max_right ..))⟩

variable [Fintype I] [Nonempty I]

/-- One-dimensional Gibbs family on the set of adjusted optima. -/
def curve (s : I → Profile) (a u : I → ℝ) (w : Window) (t : ℝ) :=
  Gibbs.law (active s a w) (fun i => t * a i - u i)

/-- The closure is taken separately at *each* accessible window. -/
def Layers (W : Set Window) (s : I → Profile) (a u : I → ℝ) :=
  {p | ∃ w ∈ W, p ∈ closure (range (curve s a u w))}

omit [Fintype I] in
theorem active_nonempty [Finite I] (s : I → Profile) (a : I → ℝ) (w : Window) :
    (active s a w).Nonempty := exists_optimal _

omit [Nonempty I] in
theorem curve_continuous (s : I → Profile) (a u : I → ℝ) (w : Window)
    (h : (active s a w).Nonempty) : Continuous (curve s a u w) :=
  (Gibbs.continuous h).comp (continuous_pi fun _ => by fun_prop)

namespace Expansion

variable (H : Expansion F s a u U V Y)
include H

omit [Fintype I] [Nonempty I] in
theorem exclude (hφ : Tendsto φ atTop atTop) (ho : Orders s a U V Y φ w)
    {i j : I} (hi : i ∈ active s a w) (hj : j ∉ active s a w) :
    Tendsto (fun n => F (φ n) j - F (φ n) i) atTop atTop := by
  have he := (Optimal.eq_or_ahead hi j).resolve_left fun h => hj
    (fun l => by rw [← h]; exact hi l)
  have hl := Sharp.lowest (s := s) (w := w) (a := a) hi
  rcases he with h|⟨h,h'⟩
  · exact (H.higher i j hl h).comp hφ
  have hf : favorable w ((s j).logCoeff - (s i).logCoeff)
      ((s i).logLogCoeff - (s j).logLogCoeff) (a j - a i) := by
    simp only [adjust] at h'
    rcases h' with he|⟨he,he'⟩
    · exact Or.inl (by linarith)
    exact Or.inr ⟨by linarith,by linarith⟩
  exact ((ho i j hf).atTop_add ((H.error i j hl h.symm).comp hφ)).congr
    (fun n => by simp only [comp_apply,add_sub_cancel])

/-- Matching diverging pairwise differences on the active set is
enough. No lower bound on the probabilities there is required. -/
theorem tracks (hφ : Tendsto φ atTop atTop) (ho : Orders s a U V Y φ w) :
    Tendsto (fun n => (posterior (F (φ n))).prob -
      curve s a u w (displacement U V Y w (φ n))) atTop (𝓝 0) := by
  obtain ⟨l,hl⟩ := active_nonempty s a w
  refine Gibbs.posterior_tracks (u := F ∘ φ)
    (v := fun n i => displacement U V Y w (φ n)*a i-u i)
    ⟨l,hl⟩ (fun _ hj => ⟨l,H.exclude hφ ho hl hj⟩) ?_
  intro i hi j hj
  have he := Optimal.eq_of_optimal hj hi
  have hh := congrArg Profile.logCoeff he
  have hk := congrArg Profile.logLogCoeff he
  have hl := congrArg Profile.linear he
  have hr := (H.error i j (Sharp.lowest hi) hl).comp hφ
  have ht := (tendsto_sub_nhds_zero_iff.mpr hr).neg
  rw [neg_zero] at ht
  apply ht.congr
  intro n
  simp only [adjust] at hh hk
  simp only [comp_apply,gap,displacement]
  linear_combination U (φ n) * hh - V (φ n) * hk

end Expansion


def tilt (a : I → ℝ) : ℝ →ₗ[ℝ] (I → ℝ) where
  toFun t i := t * a i
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

omit [Nonempty I] [Fintype I] in
theorem tilt_eq (a u : I → ℝ) (t : ℝ) :
    (fun i => t * a i - u i) = -u + tilt a t := by
  ext i
  simp [tilt, sub_eq_add_neg, add_comm]

omit [Nonempty I] in
theorem curve_eq (s : I → Profile) (a u : I → ℝ) (w : Window) :
    curve s a u w = fun t => Gibbs.law (active s a w) (-u + tilt a t) := by
  funext t
  rw [curve, tilt_eq]

/-- All limiting weights on a window can be written as finite Gibbs
weights on a face. The exposing scalar may be zero or have either sign. -/
theorem layers_iff :
    p ∈ Layers W s a u ↔ ∃ w ∈ W, ∃ y t : ℝ,
      p = Gibbs.law (Gibbs.face (active s a w) (tilt a y)) (-u + tilt a t) := by
  simp only [Layers, mem_ofPred_eq, curve_eq]
  exact exists_congr fun w => and_congr_right fun _ =>
    Gibbs.closure_iff (active_nonempty s a w) (-u) (tilt a) p

/-! ## From the active sets to all recurrent distributions -/

/-- A list of label sets with the same downward closure as the
accessible optimal sets. This can be much smaller than the set of tilts. -/
structure ActiveSets (W : Set Window) (s : I → Profile) (a : I → ℝ)
    (C : Set (Set I)) : Prop where
  covers : ∀ w ∈ W, ∃ A ∈ C, active s a w ⊆ A
  realizes : ∀ A ∈ C, ∃ w ∈ W, A ⊆ active s a w

omit [Fintype I] [Nonempty I] in
theorem spans_singleton (a : I → ℝ) (i : I) : Gibbs.Spans {i} (tilt a) := by
  intro v
  refine ⟨0,-v i,fun j hj => ?_⟩
  obtain rfl := mem_singleton_iff.mp hj
  simp

omit [Fintype I] [Nonempty I] in
theorem spans_pair {i j : I} (h : a i ≠ a j) : Gibbs.Spans {i,j} (tilt a) := by
  intro v
  let t := (v i - v j) / (a i - a j)
  have he : t * (a i - a j) = v i - v j := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  refine ⟨t,t * a i - v i,fun k hk => ?_⟩
  change t * a k = _
  rcases hk with rfl|hk
  · ring
  rw [mem_singleton_iff.mp hk]
  linarith

variable {C : Set (Set I)}

omit [Fintype I] [Nonempty I] in
theorem ActiveSets.together (h : ActiveSets W s a C) (i j : I) :
    (∃ w ∈ W, i ∈ active s a w ∧ j ∈ active s a w) ↔ ∃ A ∈ C, i ∈ A ∧ j ∈ A := by
  constructor
  · rintro ⟨w,hw,hi,hj⟩
    obtain ⟨A,hA,hh⟩ := h.covers w hw
    exact ⟨A,hA,hh hi,hh hj⟩
  rintro ⟨A,hA,hi,hj⟩
  obtain ⟨w,hw,hh⟩ := h.realizes A hA
  exact ⟨w,hw,hh hi,hh hj⟩

/-- If log odds can be interpolated on the listed sets, every
probability vector they support occurs. The base weights disappear. -/
theorem ActiveSets.layers (h : ActiveSets W s a C)
    (hs : ∀ A ∈ C, Gibbs.Spans A (tilt a)) (u : I → ℝ) :
    Layers W s a u = {p | ∃ A ∈ C, p ∈ Gibbs.simplex A} := by
  have he (w : Window) (hw : w ∈ W) :
      closure (range (curve s a u w)) = Gibbs.simplex (active s a w) := by
    obtain ⟨A,hA,hc⟩ := h.covers w hw
    rw [curve_eq]
    refine Gibbs.Spans.closure ?_ (active_nonempty ..) _
    intro v
    obtain ⟨z,c,hv⟩ := hs A hA v
    exact ⟨z,c,fun i hi => hv i (hc hi)⟩
  ext p
  constructor
  · rintro ⟨w,hw,hp⟩
    rw [he w hw] at hp
    obtain ⟨A,hA,hh⟩ := h.covers w hw
    exact ⟨A,hA,hp.1,hp.2.1,hp.2.2.trans hh⟩
  rintro ⟨A,hA,hp⟩
  obtain ⟨w,hw,hh⟩ := h.realizes A hA
  exact ⟨w,hw,(he w hw).symm ▸ (show p ∈ Gibbs.simplex (active s a w) from
    ⟨hp.1,hp.2.1,hp.2.2.trans hh⟩)⟩

namespace Expansion

variable (H : Expansion F s a u U V Y) (h : Scan U V Y W)
include H

/-- On a subsequence with a prescribed finite displacement, all and
only the adjusted optima keep positive probability. -/
theorem realize (h : Scales U V) (hφ : Tendsto φ atTop atTop) {t : ℝ}
    (hx : Tendsto (displacement U V Y w ∘ φ) atTop (𝓝 t)) :
    Tendsto (fun n => (posterior (F (φ n))).prob) atTop (𝓝 (curve s a u w t)) := by
  have ho : Orders s a U V Y φ w := fun _ _ => h.at_window hφ hx
  have hu := H.tracks hφ ho
  have ht := ((curve_continuous s a u w (active_nonempty ..)).tendsto t).comp hx
  have hh := hu.add ht
  simpa only [comp_apply, sub_add_cancel, zero_add] using hh

theorem inactive (hφ : Tendsto φ atTop atTop) (ho : Orders s a U V Y φ w)
    {j : I} (hj : j ∉ active s a w) :
    Tendsto (fun n => posterior (F (φ n)) j) atTop (𝓝 0) := by
  obtain ⟨i,hi⟩ := active_nonempty s a w
  exact posterior_tendsto_zero (i := i) (H.exclude hφ ho hi hj)

include h

theorem necessary (hp : Limit F φ p) : p ∈ Layers W s a u := by
  obtain ⟨w,hw,ψ,hψ,ho,_⟩ := h.joint s a s a hp.strict
  have ht : Tendsto (fun n => (posterior (F (φ n))).prob) atTop (𝓝 p) :=
    tendsto_pi_nhds.mpr hp.tendsto
  have hz := H.tracks (hp.strict.comp hψ).tendsto_atTop ho
  have he := (ht.comp hψ.tendsto_atTop).sub hz
  rw [sub_zero] at he
  refine ⟨w,hw,isClosed_closure.mem_of_tendsto he ?_⟩
  refine Eventually.of_forall fun n => subset_closure ?_
  simp only [comp_apply, sub_sub_cancel]
  exact mem_range_self _

/-- Exact posterior cluster law, with no genericity requirement on
the slopes or the number of simultaneous ties. -/
theorem limits :
    CompactTrace (fun n => (posterior (F n)).prob) (Layers W s a u) := by
  constructor
  · intro φ hφ
    obtain ⟨p,ψ,hψ,hp⟩ := extract F hφ
    exact ⟨p,H.necessary h hp,ψ,hψ,tendsto_pi_nhds.mpr hp.tendsto⟩
  rintro p ⟨w,hw,hp⟩
  have he : IsClosed {p | MapClusterPt p atTop (fun n => (posterior (F n)).prob)} :=
    isClosed_setOfPred_clusterPt
  suffices hh : range (curve s a u w) ⊆
      {p | MapClusterPt p atTop (fun n => (posterior (F n)).prob)} from
    (show MapClusterPt p atTop _ from he.closure_subset_iff.mpr hh hp).tendsto_subseq
  rintro _ ⟨t,rfl⟩
  obtain ⟨ψ,hψ,ht⟩ := (h.visits w hw t).tendsto_subseq
  exact MapClusterPt.of_comp hψ.tendsto_atTop
    (H.realize h.toScales hψ.tendsto_atTop ht).mapClusterPt

variable [Fintype J] [Nonempty J] {s' : J → Profile} {a' u' : J → ℝ} {F' : ℕ → J → ℝ}

/-- The witnesses of synchronous positive mass can always be taken
on a common finite-displacement Gibbs curve. Separate optimization
over the two windows would be insufficient. -/
theorem concurrent (H' : Expansion F' s' a' u' U V Y) (i : I) (j : J) :
    Synchrony.Concurrent (fun n => posterior (F n)) (fun n => posterior (F' n)) i j ↔
      ∃ w ∈ W, i ∈ active s a w ∧ j ∈ active s' a' w := by
  constructor
  · intro hn
    by_contra hm
    apply hn
    refine tendsto_def.mpr fun T hT => ?_
    by_contra he
    obtain ⟨φ,hφ,hout⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
    obtain ⟨w,hw,ψ,hψ,ho,ho'⟩ := h.joint s a s' a' hφ
    let ρ := φ ∘ ψ
    have ht : Tendsto ρ atTop atTop := (hφ.comp hψ).tendsto_atTop
    have hz : Tendsto (fun n => posterior (F (ρ n)) i * posterior (F' (ρ n)) j)
        atTop (𝓝 0) := by
      have hp (n : ℕ) := (posterior_pos (F (ρ n)) i).le
      have hq (n : ℕ) := (posterior_pos (F' (ρ n)) j).le
      by_cases hi : i ∈ active s a w
      · have hj : j ∉ active s' a' w := fun hj => hm ⟨w,hw,hi,hj⟩
        exact squeeze_zero (fun n => mul_nonneg (hp n) (hq n))
          (fun n => mul_le_of_le_one_left (hq n) ((posterior _).le_one i)) (H'.inactive ht ho' hj)
      exact squeeze_zero (fun n => mul_nonneg (hp n) (hq n))
        (fun n => mul_le_of_le_one_right (hp n) ((posterior _).le_one j)) (H.inactive ht ho hi)
    obtain ⟨n,hn⟩ := (hz.eventually hT).exists
    exact hout (ψ n) hn
  rintro ⟨w,hw,hi,hj⟩ hn
  obtain ⟨φ,hφ,hz⟩ := (h.visits w hw 0).tendsto_subseq
  have h₁ := tendsto_pi_nhds.mp (H.realize h.toScales hφ.tendsto_atTop hz) i
  have h₂ := tendsto_pi_nhds.mp (H'.realize h.toScales hφ.tendsto_atTop hz) j
  exact (mul_pos (Gibbs.pos hi _) (Gibbs.pos hj _)).ne'
    (tendsto_nhds_unique (h₁.mul h₂) (hn.comp hφ.tendsto_atTop))

end Expansion


/-- A limiting expectation can be tested on each slope class in each
accessible optimal set. This includes interior slopes that are never
exposed separately. -/
theorem Expansion.mean_iff (H : Expansion F s a u U V Y) (h : Scan U V Y W)
    (g : I → ℝ) (L : ℝ) :
    Tendsto (fun n => (posterior (F n)).expect g) atTop (𝓝 L) ↔
      ∀ w ∈ W, ∀ i ∈ active s a w,
        Gibbs.mean (Gibbs.law {j ∈ active s a w | a j = a i} (-u)) g = L := by
  have hm : CompactTrace (fun n => (posterior (F n)).expect g)
      ((fun p => Gibbs.mean p g) '' Layers W s a u) :=
    (H.limits h).image fun p _ _ _ ht => ((Gibbs.mean_continuous g).tendsto p).comp ht
  have he (w : Window) (i : I) :
      {j ∈ active s a w | a j = a i} = Gibbs.fiber (active s a w) (tilt a) i := by
    ext j
    refine and_congr_right fun _ => ⟨fun hij t => ?_, fun ht => ?_⟩
    · exact congrArg (t * ·) hij
    simpa [tilt] using ht 1
  simp_rw [hm.limit_iff,he]
  constructor
  · intro hv w hw
    apply Gibbs.rigidity
    intro y
    refine ⟨fun n => n,tendsto_natCast_atTop_atTop,fun n => hv _ ?_⟩
    refine ⟨_,⟨w,hw,subset_closure ?_⟩,rfl⟩
    rw [curve_eq]
    exact mem_range_self _
  rintro hv _ ⟨p,⟨w,hw,hp⟩,rfl⟩
  have hc : IsClosed {p | Gibbs.mean p g = L} :=
    isClosed_eq (Gibbs.mean_continuous _) continuous_const
  refine (show _ ∈ {p | Gibbs.mean p g = L} from hc.closure_subset_iff.mpr ?_ hp)
  rintro _ ⟨t,rfl⟩
  rw [curve_eq]
  exact Gibbs.invariant (-u) g (tilt a) L (active_nonempty ..) (hv w hw) t

section Readers

open Rati.Learning Rati.Condensation Rati.Condensation.CommonRecovery

variable {Θ R : Type} {Z : R → Type} [∀ r, Fintype (Z r)]
  (T : Finset R) (E : R → Θ → ℕ → I → ℝ) (K : ∀ r, Θ → Channel I (Z r) ℝ)
  (N : R → ℕ → ℕ) (P : R → Θ → I → Profile) (a : R → Θ → I → ℝ)

def sharedAt (B : R → Set Window) (r : R) (x y : Θ) :=
  ∃ w ∈ B r, ∃ i ∈ active (P r x) (a r x) w, ∃ j ∈ active (P r y) (a r y) w,
    ∃ z, 0 < K r x i z ∧ 0 < K r y j z

/-- On one observed training path, the common component partition is
determined by the shared reports at jointly accessible optima. The
number of posterior draws can vary inside any positive finite bound. -/
theorem common_windows {u : R → Θ → I → ℝ}
    {A B D : R → ℕ → ℝ} {J : R → Set Window}
    (h : ∀ r ∈ T, Scan (A r) (B r) (D r) (J r))
    (H : ∀ r ∈ T, ∀ x, Expansion (E r x) (P r x) (a r x) (u r x) (A r) (B r) (D r))
    (hb : ∀ r ∈ T, ∃ M, ∀ᶠ n in atTop, 0 < N r n ∧ N r n ≤ M) :
    learnablePart T (Synchrony.panel (fun r x n => posterior (E r x n)) K N) =
      components T (sharedAt K P a J) := by
  rw [Synchrony.common _ _ _ T hb]
  apply CommonRecovery.congr
  intro r hr x y
  constructor
  · rintro ⟨i,j,z,hi,hj,hc⟩
    obtain ⟨w,hw,hx,hy⟩ := ((H r hr x).concurrent (h r hr) (H r hr y) i j).mp hc
    exact ⟨w,hw,i,hx,j,hy,z,hi,hj⟩
  rintro ⟨w,hw,i,hx,j,hy,z,hi,hj⟩
  exact ⟨i,j,z,hi,hj,((H r hr x).concurrent (h r hr) (H r hr y) i j).mpr ⟨w,hw,hx,hy⟩⟩

end Readers

end Rati.SLT.Phase.Line
