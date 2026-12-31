/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MarkedVolume
import RatiSLT.Analytic.Reweight

/-!
# Which analytic costs survive the posterior?

Consider a prior and a cost made from two products of real powers
of the same finite family of marks. Their empirical posterior rate
is the increment of the lower envelope, including its tie count.

Each minimizing coordinate survives if no mark with positive cost
power vanishes along it. If none survives the posterior pays a
polynomial penalty. Otherwise the largest number of simultaneous
survivors gives the remaining logarithmic multiplicity. This
distinguishes logarithmic decay from persistent costs.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.MarkedAtlas.Family

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} {J : Type*} [Fintype J] {u : J → (Fin B.d → ℝ) → ℝ}
  (A : Family B u) (r s : J → ℝ)

/-- Slope of the rational row along a direction in power space. -/
def slope (a : A.base.ι) (j : Fin B.d) :=
  (∑ i, s i * (A.factors i).order a j) / (2 * A.base.k a j)

theorem row_add (a : A.base.ι) (j : Fin B.d) :
    A.row (r + s) a j = A.row r a j + A.slope s a j := by
  simp only [row,order,slope,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_div]
  ring

theorem slope_smul (t : ℝ) (a : A.base.ι) (j : Fin B.d) :
    A.slope (t • s) a j = t * A.slope s a j := by
  simp only [slope,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_div_assoc]

theorem slope_nonneg (hs : 0 ≤ s) (a : A.base.ι) (j : Fin B.d) : 0 ≤ A.slope s a j :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hs i) (Nat.cast_nonneg _)) (by positivity)

theorem slope_zero (hs : 0 ≤ s) {a : A.base.ι} {j : Fin B.d} (hj : 0 < A.base.k a j) :
    A.slope s a j = 0 ↔ ∀ i, 0 < s i → (A.factors i).order a j = 0 := by
  have hk : (2 * A.base.k a j : ℝ) ≠ 0 := by positivity
  rw [slope,div_eq_zero_iff,or_iff_left hk,Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hs i) (Nat.cast_nonneg _))]
  constructor
  · intro h i hi
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne')
  intro h i _
  rcases (show 0 ≤ s i from hs i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul]
  rw [h i hi,Nat.cast_zero,mul_zero]

/-- Rows on a chart that still attain the old global coefficient. -/
def survivors (a : A.base.ι) := A.face (r + s) (A.lam r) a

/-- The largest number of simultaneous surviving rows. -/
def remaining := Finset.univ.sup fun a => (A.survivors r s a).card

theorem survivor_iff (hs : 0 ≤ s) {a : A.base.ι} {j : Fin B.d} :
    j ∈ A.survivors r s a ↔ j ∈ A.face r (A.lam r) a ∧
      ∀ i, 0 < s i → (A.factors i).order a j = 0 := by
  rw [survivors,A.mem_face,A.mem_face,A.row_add]
  constructor
  · rintro ⟨hj,he⟩
    have h := A.lam_le r hj
    have h' := A.slope_nonneg s hs a j
    exact ⟨⟨hj,by linarith⟩,(A.slope_zero s hs hj).mp (by linarith)⟩
  rintro ⟨⟨hj,hj'⟩,h⟩
  exact ⟨hj,by rw [(A.slope_zero s hs hj).mpr h,hj',add_zero]⟩

theorem survivors_subset (hs : 0 ≤ s) (a : A.base.ι) :
    A.survivors r s a ⊆ A.face r (A.lam r) a :=
  fun _ h => ((A.survivor_iff r s hs).mp h).1

theorem remaining_le (hs : 0 ≤ s) : A.remaining r s ≤ A.mult r :=
  Finset.sup_le fun a _ =>
    (Finset.card_le_card (A.survivors_subset r s hs a)).trans (A.face_le r a)

theorem lam_mono (hs : 0 ≤ s) : A.lam r ≤ A.lam (r + s) :=
  A.monotone (le_add_of_nonneg_right hs)

theorem remaining_of_eq (he : A.lam (r + s) = A.lam r) :
    A.remaining r s = A.mult (r + s) := by
  simp only [remaining,survivors,mult,he]

theorem remaining_pos (hs : 0 ≤ s) :
    0 < A.remaining r s ↔ A.lam (r + s) = A.lam r := by
  constructor
  · intro hp
    obtain ⟨a,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun a => (A.survivors r s a).card)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (hp.trans_eq he)
    obtain ⟨hk,h⟩ := (A.mem_face (r + s)).mp hj
    exact ((A.lam_le (r + s) hk).trans_eq h).antisymm (A.lam_mono r s hs)
  intro he
  rw [A.remaining_of_eq r s he]
  exact A.mult_pos _

/-- A polynomial penalty occurs precisely when every minimizing
coordinate is charged by some mark. -/
theorem strict_increase (hs : 0 ≤ s) :
    A.lam r < A.lam (r + s) ↔ A.remaining r s = 0 := by
  rw [lt_iff_le_and_ne,and_iff_right (A.lam_mono r s hs),ne_comm]
  exact (not_congr (A.remaining_pos r s hs).symm).trans
    ((not_congr Nat.pos_iff_ne_zero).trans not_not)

/-- Persistence requires a whole maximal simultaneous set of
equalities. A single surviving row is insufficient at higher
multiplicity. -/
theorem persistent_iff (hs : 0 ≤ s) :
    A.remaining r s = A.mult r ↔ ∃ a, (A.face r (A.lam r) a).card = A.mult r ∧
      ∀ j ∈ A.face r (A.lam r) a, ∀ i, 0 < s i → (A.factors i).order a j = 0 := by
  constructor
  · intro h
    obtain ⟨a,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun a => (A.survivors r s a).card)
    have hcard : (A.survivors r s a).card = A.mult r := he.symm.trans h
    have heq := Finset.eq_of_subset_of_card_le (A.survivors_subset r s hs a)
      ((A.face_le r a).trans_eq hcard.symm)
    refine ⟨a,heq ▸ hcard,fun j hj => ?_⟩
    exact ((A.survivor_iff r s hs).mp (heq.symm ▸ hj)).2
  rintro ⟨a,he,h⟩
  refine (A.remaining_le r s hs).antisymm ?_
  rw [← he]
  refine (Finset.card_le_card ?_).trans
    (Finset.le_sup (f := fun a => (A.survivors r s a).card) (Finset.mem_univ a))
  exact fun j hj => (A.survivor_iff r s hs).mpr ⟨hj,h j hj⟩

/-- Changing the positive powers without changing their support
preserves the distinction between polynomial decay, logarithmic
decay and persistence, and the exact log order in the last two cases. -/
theorem remaining_congr (hs : 0 ≤ s) {t : J → ℝ} (ht : 0 ≤ t)
    (h : ∀ i, 0 < s i ↔ 0 < t i) :
    A.remaining r s = A.remaining r t := by
  have he : A.survivors r s = A.survivors r t := by
    ext a j
    simp only [A.survivor_iff r s hs,A.survivor_iff r t ht,h]
  rw [remaining,remaining,he]

include A in
theorem charge_add (hr : 0 ≤ r) (hs : 0 ≤ s) {w} (hw : w ∈ B.W) :
    charge u (r + s) w = charge u r w * charge u s w := by
  rw [charge,charge,charge,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    Real.rpow_add_of_nonneg ((A.mark i).nonneg w hw) (hr i) (hs i)


/-- A product of real powers is positive precisely when all
selected marks avoid the zero coordinates of the point. -/
theorem positive_iff (hs : 0 ≤ s) {a : A.base.ι} {x} (hx : x ∈ cube B.d (A.base.b a)) :
    0 < charge u s (A.base.g a x) ↔
      ∀ j, x j = 0 → ∀ i, 0 < s i → (A.factors i).order a j = 0 := by
  constructor
  · intro hp j hj i hi
    by_contra h
    have hi' : u i (A.base.g a x) = 0 := by
      rw [(A.factors i).eq a x hx,Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [hj,zero_pow h]),zero_mul]
    exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ i)
      (show u i (A.base.g a x) ^ s i = 0 by rw [hi',Real.zero_rpow hi.ne']))
  intro h
  refine Finset.prod_pos fun i _ => ?_
  rcases (show 0 ≤ s i from hs i).eq_or_lt with hi|hi
  · rw [← hi,Real.rpow_zero]
    exact one_pos
  apply Real.rpow_pos_of_pos
  rw [(A.factors i).eq a x hx]
  refine mul_pos (Finset.prod_pos fun j _ => ?_) ((A.factors i).pos a _ hx)
  rcases (mem_cube.mp hx j).1.eq_or_lt with hj|hj
  · rw [h j hj.symm i hi,pow_zero]
    exact one_pos
  exact pow_pos hj _

/-- Image of all intersections of at least k tight coordinate
divisors, written on the original parameter space. -/
def stratum (k : ℕ) : Set (Fin B.d → ℝ) :=
  {w | ∃ (a : A.base.ι) (x : Fin B.d → ℝ), x ∈ cube B.d (A.base.b a) ∧
    A.base.g a x = w ∧ k ≤ ((A.face r (A.lam r) a).filter fun j => x j = 0).card}

theorem stratum_optimal {k : ℕ} (hk : 0 < k) {w} (hw : w ∈ A.stratum r k) :
    w ∈ B.W ∧ B.excess w = 0 := by
  obtain ⟨a,x,hx,rfl,hf⟩ := hw
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (hk.trans_le hf)
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
  have hp := ((A.mem_face r).mp h₁).1
  refine ⟨A.base.g_mapsTo a hx,?_⟩
  rw [excess,A.base.monomial a x hx]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h₂,zero_pow (by positivity)])

theorem stratum_iff (hs : 0 ≤ s) (k : ℕ) :
    k ≤ A.remaining r s ↔ ∃ w ∈ A.stratum r k, 0 < charge u s w := by
  constructor
  · intro h
    obtain ⟨a,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun a => (A.survivors r s a).card)
    let x (j) := if j ∈ A.survivors r s a then 0 else A.base.b a
    have hx : x ∈ cube B.d (A.base.b a) := by
      refine mem_cube.mpr fun j => ?_
      unfold x
      split <;> simp [mem_Icc,(A.base.b_pos a).le]
    have hz (j) : x j = 0 ↔ j ∈ A.survivors r s a := by
      simp [x,(A.base.b_pos a).ne']
    refine ⟨A.base.g a x,⟨a,x,hx,rfl,(h.trans_eq he).trans (Finset.card_le_card ?_)⟩,
      (A.positive_iff s hs hx).mpr fun j hj => ((A.survivor_iff r s hs).mp ((hz j).mp hj)).2⟩
    exact fun j hj => Finset.mem_filter.mpr ⟨A.survivors_subset r s hs a hj,(hz j).mpr hj⟩
  rintro ⟨_,⟨a,x,hx,rfl,h⟩,hp⟩
  refine h.trans ((Finset.card_le_card ?_).trans
    (Finset.le_sup (f := fun a => (A.survivors r s a).card) (Finset.mem_univ a)))
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
  exact (A.survivor_iff r s hs).mpr ⟨h₁,(A.positive_iff s hs hx).mp hp j h₂⟩

variable [IsProbabilityMeasure q]

/-- A nonsmooth but certified density for use with
`Modification.select_iff`, including when comparing distinct models. -/
def reweight (hr : 0 ≤ r) : B.Modification where
  density := charge u r * B.φ
  integrable := ((A.charge_continuous r hr).mul B.prior.continuousOn).integrableOn_compact
    B.standing.compact
  nonneg := (ae_restrict_mem B.standing.compact.measurableSet).mono fun _ hw =>
    mul_nonneg (A.charge_nonneg r hw) (B.prior.nonneg hw)
  support := ae_of_all _ fun _ hw => by rw [Pi.mul_apply,hw,mul_zero]
  lam := A.lam r
  mult := A.mult r
  law := A.volume_law r hr

omit [IsProbabilityMeasure q] in
include A in
theorem moment_eq (hr : 0 ≤ r) (hs : 0 ≤ s) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    temperedCost B.p B.W (charge u r * B.φ) (charge u s) β Xs n ω =
      evidence B.p B.W (charge u (r + s) * B.φ) β Xs n ω /
        evidence B.p B.W (charge u r * B.φ) β Xs n ω := by
  refine congrArg (· / _) ?_
  refine setIntegral_congr_fun B.standing.compact.measurableSet fun w hw => ?_
  simp only [Pi.mul_apply,A.charge_add r s hr hs hw]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {b : ℕ × Ω → ℝ} {t : ℕ → ℝ}

/-- All real mixed moments under all real reweightings. The
effective sample scale can differ from n and the temperature
can depend on the observations. -/
theorem empirical (hr : 0 ≤ r) (hs : 0 ≤ s) (hiid : IsIIDSample q Xs P)
    (hw : Modification.Window P b (fun x => t x.1)) (ht : ∀ᶠ n in atTop, 1 < t n) :
    HasRateInProbability P
      (fun n ω => temperedCost B.p B.W (charge u r * B.φ) (charge u s) (b (n,ω)) Xs n ω)
      (fun n => t n ^ (A.lam r - A.lam (r + s)) * log (t n) ^
        ((A.mult (r + s) : ℝ) - A.mult r)) := by
  have h := (A.reweight (r + s) (add_nonneg hr hs)).ratio_rate (A.reweight r hr) hiid hw
  simp_rw [A.moment_eq r s hr hs]
  refine h.of_comparable one_pos one_pos ?_
  filter_upwards [ht] with n hn
  rw [one_mul,Real.rpow_def_of_pos (one_pos.trans hn),Real.rpow_def_of_pos (log_pos hn),
    ← exp_add]
  refine le_antisymm_iff.mp (congrArg exp ?_)
  simp only [Modification.penalty,reweight]
  ring

/-- A moment tends to zero in probability exactly when *every*
essential chart loses at least one of its tied coordinates. -/
theorem rare_iff (hr : 0 ≤ r) (hs : 0 ≤ s) (hiid : IsIIDSample q Xs P)
    (hw : Modification.Window P b (fun x => (x.1 : ℝ))) :
    TendstoInMeasure P
      (fun n ω => temperedCost B.p B.W (charge u r * B.φ) (charge u s) (b (n,ω)) Xs n ω)
      atTop (fun _ => 0) ↔ A.remaining r s < A.mult r := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_gt_atTop 1
  have h := A.empirical r s hr hs hiid (t := fun n => n) hw ht
  have hp : ∀ᶠ n : ℕ in atTop,
      0 ≤ powerLog (A.lam r - A.lam (r + s)) ((A.mult (r + s) : ℝ) - A.mult r) n :=
    ht.mono fun n hn => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (log_pos hn).le _)
  rw [h.tendstoInMeasure_zero_iff hp]
  change Tendsto (powerLog (A.lam r - A.lam (r + s))
    ((A.mult (r + s) : ℝ) - A.mult r)) atTop (𝓝 0) ↔ _
  rw [powerLog_zero_iff,sub_neg,sub_eq_zero,sub_neg,Nat.cast_lt]
  rcases (A.lam_mono r s hs).lt_or_eq with hl|hl
  · rw [(A.strict_increase r s hs).mp hl]
    exact iff_of_true (.inl hl) (A.mult_pos r)
  rw [A.remaining_of_eq r s hl.symm,or_iff_right hl.not_lt,and_iff_right hl]

/-- Pure logarithmic decay. The index counts the simultaneous
surviving ties. -/
theorem logarithmic (hr : 0 ≤ r) (hs : 0 ≤ s) (hiid : IsIIDSample q Xs P)
    (hw : Modification.Window P b (fun x => t x.1)) (ht : ∀ᶠ n in atTop, 1 < t n)
    (hp : 0 < A.remaining r s) :
    HasRateInProbability P
      (fun n ω => temperedCost B.p B.W (charge u r * B.φ) (charge u s) (b (n,ω)) Xs n ω)
      (fun n => log (t n) ^ ((A.remaining r s : ℝ) - A.mult r)) := by
  have he := (A.remaining_pos r s hs).mp hp
  simpa only [he,A.remaining_of_eq r s he,sub_self,Real.rpow_zero,one_mul] using
    A.empirical r s hr hs hiid hw ht

/-- A direct geometric criterion for a vanishing posterior cost. -/
theorem zero_iff (hr : 0 ≤ r) (hs : 0 ≤ s) (hiid : IsIIDSample q Xs P)
    (hw : Modification.Window P b (fun x => (x.1 : ℝ))) :
    TendstoInMeasure P
      (fun n ω => temperedCost B.p B.W (charge u r * B.φ) (charge u s) (b (n, ω)) Xs n ω)
      atTop (fun _ => 0) ↔ ∀ w ∈ A.stratum r (A.mult r), charge u s w = 0 := by
  rw [A.rare_iff r s hr hs hiid hw,← not_le,A.stratum_iff r s hs]
  push Not
  exact forall_congr' fun w => forall_congr' fun hw =>
    ⟨fun h => h.antisymm (A.charge_nonneg s (A.stratum_optimal r (A.mult_pos r) hw).1),
      fun h => h.le⟩

end Rati.SLT.Phase.Basin.MarkedAtlas.Family
