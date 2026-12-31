/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PositiveTurnover
import RatiSLT.Phase.AdaptiveTail

/-!
# Large shortfalls and separation of tied scores

One pure predictable maximizer suffices because the joint law of the
scores and earnings is independent of the tie rule. Compare it with
an interior mixture of two distinct coordinates chosen to avoid all
the finitely many one-step scores. A uniformly positive lower tail
for the resulting centered account carries to the limit by uniform
integrability.

This also gives the conditional geometry needed for the reverse
direction. Distinct one-step functions have distinct terminal scores
almost surely. Their relative order is locally constant off the
corresponding tie planes.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Learning Sequential Grid Sequential.Tail

variable {I X Ω : Type*} [Fintype I] [Nonempty I]
  [mx : MeasurableSpace X] [m : MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {hiid : IsIIDSample q Xs P}
  {G : X → I → ℝ} {b : ℕ → Ω → ProbDist I ℝ}
  {ν : ProbabilityMeasure (State I)}

namespace Grid

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
/-- Choose a pure maximizer, with a measurable rule even on ties. -/
theorem pure_leader [DecidableEq I] (hiid : IsIIDSample q Xs P) (hm : Measurable G) :
    ∃ u : ℕ → Ω → I, Picks hiid u ∧ Leader hiid G (fun k ω => ProbDist.dirac (u k ω)) := by
  classical
  let S k ω := {i | ∀ j, scores G Xs k ω j ≤ scores G Xs k ω i}
  let pick (s : Set I) := if h : s.Nonempty then h.choose else Classical.arbitrary I
  have hS (k ω) : pick (S k ω) ∈ S k ω := by
    have hn : (S k ω).Nonempty := by
      obtain ⟨i,_,he⟩ := Finset.univ.exists_max_image (scores G Xs k ω) Finset.univ_nonempty
      exact ⟨i,fun j => he j (Finset.mem_univ _)⟩
    simp only [pick,dite_eq_left hn]
    exact hn.choose_spec
  let u k ω := pick (S k ω)
  have hu : Picks hiid u := by
    intro n i
    have hs (j) : MeasurableSet[past hiid n] {ω | j ∈ S n ω} := by
      change MeasurableSet[past hiid n] {ω | ∀ l, scores G Xs n ω l ≤ scores G Xs n ω j}
      rw [ofPred_forall]
      have hg := scores_past hiid hm n
      let : MeasurableSpace Ω := past hiid n
      exact MeasurableSet.iInter fun l =>
        measurableSet_le ((measurable_pi_apply l).comp hg) ((measurable_pi_apply j).comp hg)
    have he : {ω | u n ω = i} = ⋃ s ∈ {s | pick s = i}, {ω | S n ω = s} := by
      ext ω
      simp [u]
    rw [he]
    let : MeasurableSpace Ω := past hiid n
    refine MeasurableSet.biUnion (Set.to_countable _) fun s _ => ?_
    simp_rw [Set.ext_iff,ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j ∈ s
    · simpa only [hj,iff_true] using hs j
    · simp only [hj,iff_false]
      exact (hs j).compl
  refine ⟨u,hu,fun i => ⟨fun k => ?_,fun k ω =>
    ⟨(ProbDist.dirac _).nonneg _,(ProbDist.dirac _).le_one _⟩⟩,?_⟩
  · simp only [ProbDist.dirac_apply,eq_comm (a := i)]
    exact (Measurable.ite (hu k i) measurable_const measurable_const).aestronglyMeasurable
  · refine .of_forall fun ω k i hi => ?_
    have he : i = u k ω := by simpa using hi
    rw [he]
    exact hS k ω

omit [Fintype I] [Nonempty I] [IsProbabilityMeasure q] in
theorem mix_injective {i j : I} (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j)
    {r t : ℝ}
    (he : (fun x => (1 - r) * G x i + r * G x j) =ᵐ[q] (fun x => (1 - t) * G x i + t * G x j)) :
    r = t := by
  by_contra hr
  apply hne
  filter_upwards [he] with x hx
  have h0 : (r-t) * (G x i - G x j) = 0 := by linarith only [hx]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hr))

omit [Fintype I] [Nonempty I] [IsProbabilityMeasure q] in
/-- An interior benchmark different from every listed score. -/
theorem benchmark [Finite I] {i j : I} (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ l, ¬ (fun x => G x l) =ᵐ[q] fun x =>
      (1 - r) * G x i + r * G x j := by
  let S (l : I) := {r : ℝ | (fun x => G x l) =ᵐ[q] fun x => (1 - r) * G x i + r * G x j}
  have hs (l : I) : (S l).Subsingleton := fun _ hx _ hy =>
    mix_injective hne (EventuallyEq.trans (EventuallyEq.symm hx) hy)
  obtain ⟨r,hr,hu⟩ := (Ioo_infinite (zero_lt_one : (0:ℝ) < 1)).exists_notMem_finite
    (Set.finite_iUnion fun i => (hs i).finite)
  exact ⟨r,hr,fun l h => hu (mem_iUnion.mpr ⟨l,h⟩)⟩

/-- A fresh iid source suffices to test a fixed score law. -/
theorem Limit.unbounded (hν : Limit q G ν) (hf : FairScores q G)
    (hiid : IsIIDSample q Xs P) {i j : I}
    (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j) (R : ℝ) (hR : 0 ≤ R) :
    0 < (ν : Measure (State I)) {z | R < shortfall z} := by
  classical
  obtain ⟨r,hr,hr'⟩ := benchmark hne
  obtain ⟨u,hu,hb⟩ := pure_leader hiid hf.meas
  let b (k : ℕ) (ω : Ω) : ProbDist I ℝ := ProbDist.dirac (u k ω)
  let g (l : I) (x : X) := G x l - ((1-r) * G x i + r * G x j)
  have hg (l) : Measurable (g l) :=
    (hf.coord l).sub ((measurable_const.mul (hf.coord i)).add
      (measurable_const.mul (hf.coord j)))
  have hi (l) : Integrable (fun x => G x l) q := (hf.two l).integrable (by norm_num)
  have hm : Integrable (fun x => (1-r) * G x i + r * G x j) q :=
    ((hi i).const_mul _).add ((hi j).const_mul _)
  have he (l) : ∫ x, g l x ∂q = 0 := by
    unfold g
    rw [integral_sub (hi l) hm,integral_add ((hi i).const_mul _) ((hi j).const_mul _),
      integral_const_mul,integral_const_mul,hf.mean,hf.mean,hf.mean]
    ring
  have hn (l) : ¬ g l =ᵐ[q] 0 :=
    fun h => hr' l (h.mono fun _ hh => sub_eq_zero.mp hh)
  obtain ⟨ε,hε,hk⟩ := lower_tail hiid hg (fun l => (hi l).sub hm) he hn R hR
  let F (z : State I) := max 0 (shortfall z - R)
  have hc : Continuous F := continuous_const.max (continuous_shortfall.sub continuous_const)
  have hs := (hb.second hf).2
  let Z := state G Xs b
  have ht := (hb.of_limit hf hν).continuous_comp hc
  have hh : ∀ z : State I, |F z| ≤ 0 + 2 * ‖z‖ := by
    intro z
    rw [abs_of_nonneg (le_max_left _ _ : 0 ≤ F z),zero_add]
    refine max_le (by positivity) (le_trans (sub_le_self _ hR) ?_)
    exact (le_abs_self _).trans ((norm_snd_le (read z)).trans (read_norm z))
  have hv : Tendsto (fun n => ∫ ω, F (Z n ω) ∂P) atTop
      (𝓝 (∫ z, F z ∂(ν : Measure (State I)))) :=
    ((hs.affine 0 2).tails.of_abs_le
      (.of_forall fun n => .of_forall fun ω => hh _)).tendsto_integral ht
  have hbound (n : ℕ) (ω : Ω) : -account u g Xs n ω / √n ≤ shortfall (Z n ω) := by
    have ha : -account u g Xs n ω / √n =
        (1-r) * (Z n ω).1 i + r * (Z n ω).1 j - (Z n ω).2 := by
      simp only [Z,state,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
        scores,earned,b,ProbDist.dirac_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,↓reduceIte,account,g,Finset.sum_sub_distrib,Finset.sum_add_distrib,
        Finset.sum_apply,← Finset.mul_sum]
      ring
    rw [ha]
    have hle (l) : (Z n ω).1 l ≤ Finset.univ.sup' Finset.univ_nonempty (Z n ω).1 :=
      Finset.le_sup' _ (Finset.mem_univ _)
    unfold shortfall
    linarith only [mul_le_mul_of_nonneg_left (hle i) (sub_nonneg.mpr hr.2.le),
      mul_le_mul_of_nonneg_left (hle j) hr.1.le]
  have hpos : ε ≤ ∫ z, F z ∂(ν : Measure (State I)) := by
    apply ge_of_tendsto hv
    filter_upwards [hk] with n hn
    have hZ : Integrable (fun ω => F (Z n ω)) P :=
      ((hs.affine 0 2).integrable n).mono' (ht.forall_aemeasurable n).aestronglyMeasurable
        (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hh _)
    have hU : Integrable (fun ω => max 0 (-account u g Xs n ω / √n - R)) P :=
      (integrable_const 0).sup (((hu.integrable hg (fun l => (hi l).sub hm) n).neg.div_const
        _).sub (integrable_const _))
    exact (hn u hu).trans (integral_mono hU hZ fun ω =>
      max_le_max le_rfl (sub_le_sub (hbound n ω) le_rfl))
  by_contra! hz
  have hz' : ∀ᵐ z ∂(ν : Measure (State I)), shortfall z ≤ R := by
    rw [ae_iff]
    simpa only [not_le] using nonpos_iff_eq_zero.mp hz
  have h0 : (∫ z, F z ∂(ν : Measure (State I))) = 0 :=
    integral_eq_zero_of_ae (hz'.mono fun _ h => max_eq_left (sub_nonpos.mpr h))
  linarith

open scoped ProbabilityTheory

/-- Every pair of non-duplicate terminal coordinates is separated,
including when the whole covariance matrix is degenerate. -/
theorem Limit.separated (hν : Limit q G ν) (hf : FairScores q G)
    (hiid : IsIIDSample q Xs P) {i j : I}
    (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j) :
    ∀ᵐ z ∂(ν : Measure (State I)), z.1 i ≠ z.1 j := by
  classical
  obtain ⟨_,_,hb⟩ := pure_leader hiid hf.meas
  obtain ⟨hm,h₂,h₀⟩ := hf.diff i j
  let g x := G x i - G x j
  have hv : 0 < Var[g; q] := by
    by_contra! hz
    have he := ae_eq_integral_of_variance_eq_zero h₂ (hz.antisymm (variance_nonneg _ _))
    rw [h₀] at he
    exact hne (he.mono fun _ he' => sub_eq_zero.mp he')
  let f (z : State I) := z.1 i - z.1 j
  have hc : Continuous f := by unfold f; fun_prop
  have hw : (ν : Measure (State I)).map f = gaussianReal 0 Var[g; q].toNNReal := by
    have hu := (hb.of_limit hf hν).continuous_comp hc
    have ht := centered_clt hm h₂ hiid
    refine (tendstoInDistribution_unique _ hu
      (ht.congr (fun n => .of_forall fun ω => ?_) EventuallyEq.rfl)).trans Measure.map_id
    simp only [f,Function.comp_apply,state,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,
      scores,Finset.sum_apply,h₀,
      mul_zero,sub_zero,Finset.sum_sub_distrib,mul_sub]
  have hz : (ν : Measure (State I)).map f {0} = 0 := by
    rw [hw]
    exact gaussianReal_absolutelyContinuous _ (Real.toNNReal_pos.mpr hv).ne'
      (measure_singleton _)
  rw [ae_iff]
  rw [Measure.map_apply hc.measurable (measurableSet_singleton _)] at hz
  simpa only [f,preimage_ofPred_eq,preimage_singleton,ne_eq,not_not,sub_eq_zero] using hz

/-- The open cone where coordinate i leads by h against all distinct scores. -/
def ahead (q : Measure X) (G : X → I → ℝ) (i : I) (h : ℝ) : Set (State I) :=
  {z | ∀ j, ¬ (fun x => G x i) =ᵐ[q] (fun x => G x j) → h < z.1 i - z.1 j}

def aheadClosed (q : Measure X) (G : X → I → ℝ) (i : I) (h : ℝ) : Set (State I) :=
  {z | ∀ j, ¬ (fun x => G x i) =ᵐ[q] (fun x => G x j) → h ≤ z.1 i - z.1 j}

section
omit [Nonempty I] [IsProbabilityMeasure q]
omit [Fintype I] in
theorem open_ahead [Finite I] (q : Measure X) (G : X → I → ℝ) (i : I) (h : ℝ) :
    IsOpen (ahead q G i h) := by
  simp only [ahead,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (by fun_prop)

omit [Fintype I] in
theorem closed_ahead (q : Measure X) (G : X → I → ℝ) (i : I) (h : ℝ) :
    IsClosed (aheadClosed q G i h) := by
  simp only [aheadClosed,Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)
end

theorem Limit.cover (hν : Limit q G ν) (hf : FairScores q G) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ z ∂(ν : Measure (State I)), ∃ i, ∃ n : ℕ, z ∈ ahead q G i (1 / (n+1)) := by
  have h : ∀ᵐ z ∂(ν : Measure (State I)), ∀ i j,
      ¬ (fun x => G x i) =ᵐ[q] (fun x => G x j) → z.1 i ≠ z.1 j :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hn =>
      hν.separated hf hiid hn
  filter_upwards [h] with z hz
  obtain ⟨i,_,hm⟩ := Finset.univ.exists_max_image z.1 Finset.univ_nonempty
  refine ⟨i,?_⟩
  suffices ∀ᶠ n : ℕ in atTop, z ∈ ahead q G i (1 / (n+1)) from this.exists
  refine eventually_all.mpr fun j => eventually_all.mpr fun hn => ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (sub_pos.mpr ((hm j (Finset.mem_univ _)).lt_of_ne (Ne.symm (hz i j hn))))

section Update
omit [IsProbabilityMeasure q] [IsProbabilityMeasure P]

omit [Nonempty I] in
theorem pure_state_past [DecidableEq I] {u : ℕ → Ω → I} (hu : Picks hiid u)
    (hm : Measurable G) (n : ℕ) :
    Measurable[past hiid n] (state G Xs (fun k ω => ProbDist.dirac (u k ω)) n) := by
  have he : earned G Xs (fun k ω => ProbDist.dirac (u k ω)) n =
      account u (fun i x => G x i) Xs n := by
    funext ω
    simp [earned,account,ite_mul]
  have hh := hu.adapted (g := fun i x => G x i)
    (fun i => (measurable_pi_apply i).comp hm) n
  rw [← he] at hh
  exact ((scores_past hiid hm n).prodMk hh).const_smul (√n)⁻¹

/-- Throughout a stretch led by a single class of duplicate
coordinates the *unscaled* shortfall is constant. -/
theorem Leader.still (h : Leader hiid G b) :
    ∀ᵐ ω ∂P, ∀ (i : I) (n k : ℕ), 0 < n →
      (∀ l ≤ k, ∀ j, ¬ (fun x => G x i) =ᵐ[q] (fun x => G x j) →
        scores G Xs (n+l) ω j < scores G Xs (n+l) ω i) →
      shortfall (state G Xs b (n+k) ω) =
        √n / √(↑(n+k) : ℝ) * shortfall (state G Xs b n ω) := by
  have ht : ∀ᵐ ω ∂P, ∀ i j, ((fun x => G x i) =ᵐ[q] fun x => G x j) →
      ∀ l, G (Xs l ω) i = G (Xs l ω) j :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun he =>
      ae_all_iff.mpr fun l => (hiid.measurePreserving l).quasiMeasurePreserving.ae he
  filter_upwards [h.support,ht] with ω hw hd i n k hn ha
  have he (l) (hl : l ≤ k) : shortfall (state G Xs b (n+l) ω) =
      (scores G Xs (n+l) ω i - earned G Xs b (n+l) ω) / √(↑(n+l) : ℝ) := by
    have hs : Finset.univ.sup' Finset.univ_nonempty (state G Xs b (n+l) ω).1 =
        (state G Xs b (n+l) ω).1 i := by
      apply le_antisymm _ (Finset.le_sup' _ (Finset.mem_univ _))
      refine Finset.sup'_le _ _ fun j _ => ?_
      simp only [state,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases h' : (fun x => G x i) =ᵐ[q] fun x => G x j
      · simp only [scores,Finset.sum_apply,hd i j h',le_refl]
      exact (ha l hl j h').le
    rw [shortfall,hs]
    simp only [state,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,mul_sub]
  have hu (l) (hl : l ≤ k) : scores G Xs (n+l) ω i - earned G Xs b (n+l) ω =
      scores G Xs n ω i - earned G Xs b n ω := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have h₀ := Nat.le_of_succ_le hl
      have hg : ∑ j, b (n+l) ω j * G (Xs (n+l) ω) j = G (Xs (n+l) ω) i := by
        conv_rhs => rw [← one_mul (G _ _),← (b (n+l) ω).sum_eq_one,Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h' : b (n+l) ω j = 0
        · simp [h']
        have hh := hw (n+l) j h' i
        have hj := Classical.byContradiction (fun he => (ha l h₀ j he).not_ge hh)
        rw [hd i j hj]
      rw [← ih h₀]
      simp only [scores,Finset.sum_apply,earned,Nat.add_succ,Finset.sum_range_succ,hg]
      ring
  rw [he k le_rfl,hu k le_rfl,show shortfall (state G Xs b n ω) = _ from he 0 (Nat.zero_le k)]
  simp only [Nat.add_zero]
  field_simp

end Update

end Grid

end Rati.SLT.Phase.Basin.Ensemble
