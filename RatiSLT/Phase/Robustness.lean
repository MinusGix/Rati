/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.GibbsFamily

/-!
# Which posterior limits survive subleading changes to log priors?

Suppose the charged energies have an exact compact cluster set after
a common centering and multiplication by a positive sequence w tending
to zero. A change of charges is small if multiplication by w sends it
to zero. A probability vector can recur under such changes exactly
when all its positive coordinates minimize one common limiting score.

The sufficient rule sees only the current energies and a count of
earlier changes. Its changes are small on every input, even on a path
that never approaches the requested face.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology Set Function

/-- A relatively compact sequence together with its exact cluster set.
The extraction form allows a second, possibly data-dependent, sequence
to be studied along the very same indices. -/
structure CompactTrace {E : Type*} [TopologicalSpace E] (u : ℕ → E) (S : Set E) : Prop where
  select : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ z ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 z)
  reach : ∀ z ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z)

namespace CompactTrace

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
  {u : ℕ → E} {S : Set E} (H : CompactTrace u S)
include H

theorem nonempty : S.Nonempty := by
  obtain ⟨z, hz, _⟩ := H.select id strictMono_id
  exact ⟨z,hz⟩

theorem cluster_iff [FirstCountableTopology E] [T2Space E] {z : E} :
    MapClusterPt z atTop u ↔ z ∈ S := by
  constructor
  · intro h
    obtain ⟨φ, hφ, ht⟩ := h.tendsto_subseq
    obtain ⟨w, hw, ψ, hψ, hu⟩ := H.select φ hφ
    rwa [tendsto_nhds_unique (ht.comp hψ.tendsto_atTop) hu]
  intro h
  obtain ⟨φ, hφ, ht⟩ := H.reach z h
  exact MapClusterPt.of_comp hφ.tendsto_atTop ht.mapClusterPt

theorem image {v : ℕ → Y} {f : E → Y}
    (h : ∀ z ∈ S, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (u ∘ φ) atTop (𝓝 z) → Tendsto (v ∘ φ) atTop (𝓝 (f z))) :
    CompactTrace v (f '' S) := by
  constructor
  · intro φ hφ
    obtain ⟨z, hz, ψ, hψ, hu⟩ := H.select φ hφ
    exact ⟨f z, mem_image_of_mem f hz, ψ, hψ, h _ hz _ (hφ.comp hψ) hu⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨φ, hφ, ht⟩ := H.reach z hz
  exact ⟨φ, hφ, h _ hz _ hφ ht⟩

theorem eventually {p : ℕ → Prop}
    (h : ∀ z ∈ S, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (u ∘ φ) atTop (𝓝 z) → ∀ᶠ n in atTop, p (φ n)) :
    ∀ᶠ n in atTop, p n := by
  by_contra hh
  obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  obtain ⟨z, hz, ψ, hψ, hu⟩ := H.select φ hφ
  obtain ⟨k, hk⟩ := (h _ hz _ (hφ.comp hψ) hu).exists
  exact he _ hk

theorem limit_iff [T2Space E] {z : E} :
    Tendsto u atTop (𝓝 z) ↔ ∀ w ∈ S, w = z := by
  constructor
  · intro ht w hw
    obtain ⟨φ, hφ, hu⟩ := H.reach w hw
    exact tendsto_nhds_unique hu (ht.comp hφ.tendsto_atTop)
  intro h
  exact tendsto_def.mpr fun _ hs =>
    H.eventually fun w hw _ _ ht => (h w hw ▸ ht : Tendsto _ _ (𝓝 z)).eventually hs

end CompactTrace
end Rati.SLT.Phase

noncomputable section
namespace Rati.SLT.Phase.Robustness

open Filter Real Set Topology Function Rati.Learning

variable {I : Type*} {F V : ℕ → I → ℝ} {w R : ℕ → ℝ}
  {φ : ℕ → ℕ} {d : I → ℝ} {S : Set (I → ℝ)}

/-- Removing a common shift R does not change posterior odds. -/
def scaled (F : ℕ → I → ℝ) (w R : ℕ → ℝ) (n : ℕ) (i : I) := w n * (F n i - R n)

/-- All changes are measured in negative log prior units. -/
def Small (w : ℕ → ℝ) (V : ℕ → I → ℝ) :=
  ∀ i, Tendsto (fun n => w n * V n i) atTop (𝓝 0)

theorem Small.scale (hv : Small w V) (R : ℕ → ℝ) (F : ℕ → I → ℝ)
    (hφ : StrictMono φ) (hd : Tendsto (scaled F w R ∘ φ) atTop (𝓝 d)) :
    Tendsto (scaled (F + V) w R ∘ φ) atTop (𝓝 d) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h := (tendsto_pi_nhds.mp hd i).add ((hv i).comp hφ.tendsto_atTop)
  rw [add_zero] at h
  exact h.congr fun k => by simp only [comp_apply, scaled, Pi.add_apply]; ring

theorem small_zero (w : ℕ → ℝ) : Small (I := I) w 0 := by
  intro i
  simp

def Accept (w : ℕ → ℝ) (V : ℕ → I → ℝ) (n k : ℕ) :=
  ∀ i, |w n * V n i| ≤ 1 / ((k:ℝ) + 1)

open scoped Classical in
/-- Number of selected dates strictly before n. -/
def count (w : ℕ → ℝ) (V : ℕ → I → ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if Accept w V n (count w V n) then count w V n + 1 else count w V n

def take (w : ℕ → ℝ) (V : ℕ → I → ℝ) (n : ℕ) := Accept w V n (count w V n)

open scoped Classical in
def thin (w : ℕ → ℝ) (V : ℕ → I → ℝ) (n : ℕ) : I → ℝ :=
  if take w V n then V n else 0

theorem count_mono (w : ℕ → ℝ) (V : ℕ → I → ℝ) : Monotone (count w V) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [count]
  split <;> omega

theorem count_top (h : ∃ᶠ n in atTop, take w V n) : Tendsto (count w V) atTop atTop := by
  refine (count_mono w V).tendsto_atTop_atTop fun k => ?_
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm, hnm⟩ := (h.and_eventually (eventually_ge_atTop n)).exists
    refine ⟨m+1, ?_⟩
    unfold take at hm
    rw [count, ite_eq_left hm]
    exact Nat.succ_le_succ (hn.trans (count_mono w V hnm))

theorem thin_small (w : ℕ → ℝ) (V : ℕ → I → ℝ) : Small w (thin w V) := by
  intro i
  by_cases h : ∃ᶠ n in atTop, take w V n
  · have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (count_top h)
    have hu : Tendsto (fun n => ((count w V n:ℝ)+1)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) ht
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hu)
    rw [Real.norm_eq_abs, thin]
    split
    next hn => exact hn i
    simp only [Pi.zero_apply, mul_zero, abs_zero]
    positivity
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [not_frequently.mp h] with n hn
  simp [thin, hn]

theorem thin_frequent [Finite I] (hφ : StrictMono φ)
    (h : ∀ i, Tendsto (fun k => w (φ k) * V (φ k) i) atTop (𝓝 0)) :
    ∃ᶠ n in atTop, take w V n := by
  by_contra he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp he)
  have hc (n : ℕ) (hn : N ≤ n) : count w V n = count w V N := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hh := hN n hn
      unfold take at hh
      rwa [count, ite_eq_right hh]
  have hh : ∀ᶠ k in atTop, ∀ i, |w (φ k) * V (φ k) i| ≤ 1 / ((count w V N:ℝ)+1) :=
    eventually_all.mpr fun i => (h i).abs.eventually_le_const (by rw [abs_zero]; positivity)
  obtain ⟨k, hk, hm⟩ := (hh.and (hφ.tendsto_atTop.eventually_ge_atTop N)).exists
  apply hN (φ k) hm
  unfold take
  rwa [hc _ hm]

/-- The thinning decision requires no future data. -/
theorem thin_prefix {w' : ℕ → ℝ} {V' : ℕ → I → ℝ} {n : ℕ}
    (hw : ∀ k ≤ n, w k = w' k) (hv : ∀ k ≤ n, V k = V' k) :
    thin w V n = thin w' V' n := by
  have hc (m : ℕ) (hm : m ≤ n) : count w V m = count w' V' m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have h : m ≤ n := by omega
      rw [count, count]
      congr 1 <;> simp only [ih h, Accept, hw _ h, hv _ h]
  rw [thin, thin]
  congr 1 <;> simp only [take, hc _ le_rfl, Accept, hw _ le_rfl, hv _ le_rfl]

variable [Fintype I] [Nonempty I] {p : ProbDist I ℝ}

private def minimum (x : I → ℝ) := Finset.univ.inf' Finset.univ_nonempty x

private theorem minimum_le (x : I → ℝ) (i : I) : minimum x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

private theorem attained (x : I → ℝ) : ∃ i, minimum x = x i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨i, hi⟩

/-- Every label receiving positive probability minimizes the same vector. -/
def Supported (p : ProbDist I ℝ) (d : I → ℝ) : Prop :=
  ∀ i, 0 < p i → ∀ j, d i ≤ d j

/-- Move all desired labels to a common energy below the current minimum,
then calibrate their odds. The boost diverges while its scaled size vanishes. -/
def proposal (F : ℕ → I → ℝ) (w : ℕ → ℝ) (p : ProbDist I ℝ) (n : ℕ) (i : I) :=
  if 0 < p i then minimum (F n) - F n i - log (p i) - (√(w n))⁻¹ else 0

def steer (F : ℕ → I → ℝ) (w : ℕ → ℝ) (p : ProbDist I ℝ) :=
  thin w (proposal F w p)

theorem steer_small (F : ℕ → I → ℝ) (w : ℕ → ℝ) (p : ProbDist I ℝ) :
    Small w (steer F w p) :=
  thin_small w (proposal F w p)

theorem steer_prefix {w' : ℕ → ℝ} {F' : ℕ → I → ℝ} {n : ℕ}
    (hw : ∀ k ≤ n, w k = w' k) (hf : ∀ k ≤ n, F k = F' k) (p : ProbDist I ℝ) :
    steer F w p n = steer F' w' p n := by
  apply thin_prefix hw
  intro k hk
  ext i
  simp only [proposal, hf k hk, hw k hk]

omit [Nonempty I] in
private theorem positive (p : ProbDist I ℝ) : {i | 0 < p i}.Nonempty := by
  by_contra h
  have ht := Finset.sum_nonpos (s := Finset.univ)
    (f := p.prob) fun i _ => not_lt.mp (fun hi => h ⟨i, hi⟩)
  rw [p.sum_eq_one] at ht
  exact one_pos.not_ge ht

omit [Nonempty I] in
private theorem normalize (p : ProbDist I ℝ) :
    Gibbs.law {i | 0 < p i} (fun i => log (p i)) = p.prob := by
  have he : Gibbs.weight {i | 0 < p i} (fun i => log (p i)) = p.prob := by
    ext i
    simp only [Gibbs.weight, mem_ofPred_eq]
    split
    · exact exp_log ‹_›
    exact (p.nonneg i).antisymm (not_lt.mp ‹_›)
  ext i
  rw [Gibbs.law, he, p.sum_eq_one, div_one]

variable (hw : Tendsto w atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < w n)
include hw hp

private theorem frequent_at (hφ : StrictMono φ)
    (hd : Tendsto (scaled F w R ∘ φ) atTop (𝓝 d)) (hs : Supported p d) :
    ∃ᶠ n in atTop, take w (proposal F w p) n := by
  apply thin_frequent hφ
  intro i
  by_cases hi : 0 < p i
  swap
  · simp [proposal, hi]
  have ht := hw.comp hφ.tendsto_atTop
  have he := hφ.tendsto_atTop.eventually hp
  have hm : Tendsto (fun k => w (φ k) * (minimum (F (φ k)) - F (φ k) i))
      atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hj : ∀ᶠ k in atTop, ∀ j, t <
          (scaled F w R ∘ φ) k j - (scaled F w R ∘ φ) k i :=
        eventually_all.mpr fun j => ((tendsto_pi_nhds.mp hd j).sub
          (tendsto_pi_nhds.mp hd i)).eventually_const_lt
            (ht.trans_le (sub_nonneg.mpr (hs i hi j)))
      filter_upwards [hj] with k hk
      obtain ⟨j, hmin⟩ := attained (F (φ k))
      rw [hmin]
      simpa only [comp_apply, scaled, ← mul_sub, sub_sub_sub_cancel_right] using hk j
    filter_upwards [he] with k hk
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hk.le
      (sub_nonpos.mpr (minimum_le _ _))) ht
  have hu := (hm.sub (ht.mul_const (log (p i)))).sub ht.sqrt
  simp only [zero_mul, sub_zero, sqrt_zero] at hu
  refine hu.congr' ?_
  filter_upwards [he] with k hk
  have hb : w (φ k) * (√(w (φ k)))⁻¹ = √(w (φ k)) := by
    rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos.mpr hk).ne', ← pow_two, sq_sqrt hk.le]
  simp only [comp_apply, proposal, ite_eq_left hi, mul_sub, hb]

/-- On all selected dates the posterior approaches the prescribed law. -/
theorem steer_limit (hφ : StrictMono φ) (ht : ∀ k, take w (proposal F w p) (φ k)) :
    Tendsto (fun k => (posterior ((F + steer F w p) (φ k))).prob) atTop (𝓝 p.prob) := by
  apply tendsto_sub_nhds_zero_iff.mp
  rw [← normalize p]
  have he (k) : steer F w p (φ k) = proposal F w p (φ k) := by
    rw [steer, thin, ite_eq_left (ht k)]
  apply Gibbs.posterior_tracks (v := fun _ i => log (p i)) (positive p)
  · intro i hi
    obtain ⟨j, hj⟩ := positive p
    change ¬ 0 < p i at hi
    change 0 < p j at hj
    have hs : Tendsto (fun n => √(w n)) atTop (𝓝 (0:ℝ)) := by
      simpa only [sqrt_zero] using hw.sqrt
    have hb : Tendsto (fun n => (√(w n))⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hs, hp.mono fun _ hn => sqrt_pos.mpr hn⟩)
    refine ⟨j, tendsto_atTop_mono (fun k => ?_)
      (tendsto_atTop_add_const_right _ (log (p j)) (hb.comp hφ.tendsto_atTop))⟩
    simp only [comp_apply, Pi.add_apply, he, proposal, ite_eq_left hj, ite_eq_right hi]
    linarith only [minimum_le (F (φ k)) i]
  intro i hi j hj
  change 0 < p i at hi
  change 0 < p j at hj
  refine tendsto_const_nhds.congr fun k => ?_
  simp only [Pi.add_apply, he, proposal, ite_eq_left hi, ite_eq_left hj]
  ring

omit [Fintype I] [Nonempty I] in
theorem escape {i j : I} (hφ : StrictMono φ)
    (hd : Tendsto (scaled F w R ∘ φ) atTop (𝓝 d)) (h : d j < d i) :
    Tendsto (fun k => F (φ k) i - F (φ k) j) atTop atTop := by
  have ht : Tendsto (fun k => (w (φ k))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hw.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually hp⟩)
  have he := ht.atTop_mul_pos (sub_pos.mpr h)
    ((tendsto_pi_nhds.mp hd i).sub (tendsto_pi_nhds.mp hd j))
  refine he.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hp] with k hk
  simp only [comp_apply, scaled, ← mul_sub, sub_sub_sub_cancel_right, inv_mul_cancel_left₀ hk.ne']

variable (H : CompactTrace (scaled F w R) S)
include H

theorem necessary (hv : Small w V)
    (hc : MapClusterPt p.prob atTop (fun n => (posterior ((F + V) n)).prob)) :
    ∃ d ∈ S, Supported p d := by
  obtain ⟨φ, hφ, ht⟩ := hc.tendsto_subseq
  obtain ⟨d, hd, ψ, hψ, hu⟩ := H.select φ hφ
  have hv' := hv.scale R F (hφ.comp hψ) hu
  refine ⟨d, hd, fun i hi j => le_of_not_gt fun h => ?_⟩
  have he := escape hw hp (hφ.comp hψ) hv' h
  exact hi.ne' (tendsto_nhds_unique ((tendsto_pi_nhds.mp ht i).comp hψ.tendsto_atTop)
    (posterior_tendsto_zero he))

/-- A single, nonanticipating feedback rule attains the target whenever
any perturbation of the permitted order can attain it. -/
theorem steer_iff (p : ProbDist I ℝ) :
    MapClusterPt p.prob atTop (fun n => (posterior ((F + steer F w p) n)).prob) ↔
      ∃ d ∈ S, Supported p d := by
  refine ⟨necessary hw hp H (steer_small F w p), ?_⟩
  rintro ⟨d, hd, hs⟩
  obtain ⟨φ, hφ, ht⟩ := H.reach d hd
  obtain ⟨ψ, hψ, he⟩ := extraction_of_frequently_atTop (frequent_at hw hp hφ ht hs)
  exact MapClusterPt.of_comp hψ.tendsto_atTop (steer_limit hw hp hψ he).mapClusterPt

/-- The reachable laws form the union of simplexes on minimizing faces.
Separate reachability of the labels does not suffice for a mixture. -/
theorem reachable_iff (p : ProbDist I ℝ) :
    (∃ V : ℕ → I → ℝ, Small w V ∧
      MapClusterPt p.prob atTop (fun n => (posterior ((F + V) n)).prob)) ↔
      ∃ d ∈ S, Supported p d :=
  ⟨fun ⟨_, hv, hc⟩ => necessary hw hp H hv hc, fun h =>
    ⟨_, steer_small F w p, (steer_iff hw hp H p).mpr h⟩⟩

/-- Sharp stability criterion for concentration. A single tied limiting
direction suffices to destroy robustness under subleading charges. -/
theorem robust_iff (i : I) :
    (∀ V : ℕ → I → ℝ, Small w V → Tendsto (fun n => posterior ((F + V) n) i) atTop (𝓝 1)) ↔
      ∀ d ∈ S, ∀ j, j ≠ i → d i < d j := by
  classical
  constructor
  · intro h d hd j hj
    by_contra! he
    obtain ⟨m, hm⟩ := attained d
    obtain ⟨k, hk, hmin⟩ : ∃ k, k ≠ i ∧ ∀ l, d k ≤ d l := by
      by_cases hmi : m = i
      · subst m
        exact ⟨j, hj, fun l => he.trans (hm.ge.trans (minimum_le d l))⟩
      exact ⟨m, hmi, fun l => hm.ge.trans (minimum_le d l)⟩
    have hs : Supported (ProbDist.dirac k) d := by
      intro l hl
      by_cases hkl : l = k
      · exact hkl.symm ▸ hmin
      simp [ProbDist.dirac_apply, hkl] at hl
    obtain ⟨V, hv, hc⟩ := (reachable_iff hw hp H (ProbDist.dirac k)).mpr ⟨d, hd, hs⟩
    obtain ⟨φ, hφ, ht⟩ := hc.tendsto_subseq
    have h1 := tendsto_nhds_unique (tendsto_pi_nhds.mp ht i)
      ((h V hv).comp hφ.tendsto_atTop)
    simp [ProbDist.dirac_apply, Ne.symm hk] at h1
  intro h V hv
  refine (posterior_tendsto_one_iff _ _).mpr fun j hj => tendsto_atTop.mpr fun t =>
    H.eventually ?_
  exact fun d hd φ hφ ht =>
    (escape hw hp hφ (hv.scale R F hφ ht) (h d hd j hj)).eventually_ge_atTop t

end Rati.SLT.Phase.Robustness
