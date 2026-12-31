/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Panels

/-!
# Splitting a panel into marked and ordinary reports

At cells of zero background probability, keep the full ordered list
of marks. At all other cells retain the ordinary word. Their
interleaving is ancillary for an experiment that samples a single
hidden probability vector and then draws independently from it.

This section proves the exact column identity and the marked Poisson
limit of the individual word probabilities. Intensities can vary
along an arbitrary convergent net and can vanish at any subset of
the novel cells.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Marks

open Filter Topology MeasureTheory Real Set Rati.Learning

variable {Y : Type*} [Fintype Y] {m k : ℕ}

section Interleaving

variable {M : Type*} [CommSemiring M] (a d : Y → M) (f : M → ℝ)

/-- A column functional of a repeated experiment. The coefficient
ring can itself be a family of hidden likelihoods. -/
def column (m : ℕ) := ∑ w : Fin m → Y, f (∏ i, a (w i))

/-- Sum over ordered words of the two kinds. -/
def blocks (k l : ℕ) :=
  ∑ u : Fin k → Y, ∑ v : Fin l → Y, f ((∏ i, a (u i)) * ∏ i, d (v i))

theorem cons (g : (Fin (m + 1) → Y) → ℝ) :
    ∑ w, g w = ∑ y, ∑ w : Fin m → Y, g (Fin.cons y w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Y)).sum_comp g, Fintype.sum_prod_type]
  rfl

theorem columns_succ (m : ℕ) :
    column a f (m+1) = ∑ y, column a (fun z => f (a y*z)) m := by
  unfold column
  rw [cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem blocks_left (k l : ℕ) :
    blocks a d f (k+1) l = ∑ y, blocks a d (fun z => f (a y*z)) k l := by
  unfold blocks
  rw [cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem blocks_right (k l : ℕ) :
    blocks a d f k (l+1) = ∑ y, blocks a d (fun z => f (d y*z)) k l := by
  unfold blocks
  rw [Finset.sum_comm (s := Finset.univ (α := Y))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_left_comm]

/-- Exact separation of disjoint report types for a nonlinear
column functional. Even the number of rare reports is observed. -/
theorem interleaving (hf : f 0 = 0) (hd : ∀ y, a y = 0 ∨ d y = 0) (m : ℕ) :
    column (a+d) f m =
      ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ) * blocks a d f k (m - k) := by
  induction m generalizing f with
  | zero => simp [column, blocks]
  | succ m ih =>
    rw [columns_succ, Finset.sum_choose_succ_mul (blocks a d f)]
    have he (y : Y) : column (a+d) (fun z => f ((a+d) y*z)) m =
        column (a+d) (fun z => f (d y*z)) m + column (a+d) (fun z => f (a y*z)) m := by
      rcases hd y with h|h <;> simp [column, h, hf]
    have hi (v : M) := ih (fun z => f (v*z)) (by simp [hf])
    simp only [he, Finset.sum_add_distrib]
    congr 1
    · simp_rw [hi]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.mul_sum, show m+1-k = m-k+1 by
        have := Finset.mem_range.mp hk
        omega, blocks_right]
    simp_rw [hi]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.mul_sum, blocks_left]

end Interleaving

/-- An unnormalized word likelihood. -/
def word (a : Y → ℝ) (u : Fin k → Y) := ∏ i, a (u i)

def total (a : Y → ℝ) := ∑ y, a y

theorem sum_word (a : Y → ℝ) (k : ℕ) :
    ∑ u : Fin k → Y, word a u = (total a)^k := by
  simpa only [word, total, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin k) y => a y)).symm

omit [Fintype Y] in
theorem word_nonneg {a : Y → ℝ} (ha : 0 ≤ a) (u : Fin k → Y) : 0 ≤ word a u :=
  Finset.prod_nonneg fun _ _ => ha _

omit [Fintype Y] in
theorem scale_word (a : Y → ℝ) (c : ℝ) (u : Fin k → Y) :
    word (c • a) u = c^k * word a u := by
  simp [word, Finset.prod_mul_distrib]

/-- The marked subprobability of a row q relative to baseline p. -/
def rare (p q : ProbDist Y ℝ) (y : Y) := if p y = 0 then q y else 0

def ordinary (p q : ProbDist Y ℝ) (y : Y) := if p y = 0 then 0 else q y

theorem split (p q : ProbDist Y ℝ) : rare p q + ordinary p q = q.prob := by
  ext y
  by_cases h : p y = 0 <;> simp [rare, ordinary, h]

theorem rare_nonneg (p q : ProbDist Y ℝ) : 0 ≤ rare p q := by
  intro y
  exact ite_nonneg (q.nonneg _) le_rfl

theorem rare_le_one (p q : ProbDist Y ℝ) : total (rare p q) ≤ 1 := by
  rw [← q.sum_eq_one]
  refine Finset.sum_le_sum fun y _ => ?_
  unfold rare
  split
  · exact le_rfl
  exact q.nonneg y

/-- Binomial sampling gives this mass to an ordered list of marks
after summing over every possible interleaving. -/
def binomial (m : ℕ) (a : Y → ℝ) (u : Fin k → Y) :=
  (m.choose k:ℝ) * word a u * (1 - total a)^(m - k)

theorem binomial_nonneg {a : Y → ℝ} (ha : 0 ≤ a) (hs : total a ≤ 1) (m : ℕ) (u : Fin k → Y) :
    0 ≤ binomial m a u :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (word_nonneg ha u))
    (pow_nonneg (sub_nonneg.mpr hs) _)

theorem sum_binomial (a : Y → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m+1), ∑ u : Fin k → Y, binomial m a u = 1 := by
  simp only [binomial, ← Finset.sum_mul, ← Finset.mul_sum, sum_word]
  have hh := add_pow (total a) (1 - total a) m
  rw [add_sub_cancel, one_pow] at hh
  refine Eq.trans ?_ hh.symm
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem binomial_le_one {a : Y → ℝ} (ha : 0 ≤ a) (hs : total a ≤ 1)
    (m : ℕ) (u : Fin k → Y) : binomial m a u ≤ 1 := by
  by_cases hk : k ≤ m
  · have hv (k) := Finset.sum_nonneg (s := Finset.univ)
      (fun u : Fin k → Y => fun _ => binomial_nonneg ha hs m u)
    rw [← sum_binomial a m]
    exact (Finset.single_le_sum (fun u _ => binomial_nonneg ha hs m u)
      (Finset.mem_univ u)).trans
        (Finset.single_le_sum (fun k _ => hv k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  simp [binomial, Nat.choose_eq_zero_of_lt (not_le.mp hk)]

/-- Marked Poisson law, including the empty list. -/
def poisson (a : Y → ℝ) (u : Fin k → Y) :=
  exp (-total a) * word a u / k.factorial

theorem poisson_nonneg {a : Y → ℝ} (ha : 0 ≤ a) (u : Fin k → Y) : 0 ≤ poisson a u :=
  div_nonneg (mul_nonneg (exp_pos _).le (word_nonneg ha _)) (Nat.cast_nonneg _)

theorem poisson_sum (a : Y → ℝ) :
    HasSum (fun k => ∑ u : Fin k → Y, poisson a u) 1 := by
  simp only [poisson, ← Finset.sum_div, ← Finset.mul_sum, sum_word, mul_div_assoc]
  have h := (NormedSpace.expSeries_div_hasSum_exp (total a)).mul_left (exp (-total a))
  rwa [← exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero] at h

theorem poisson_le_one {a : Y → ℝ} (ha : 0 ≤ a) (u : Fin k → Y) :
    poisson a u ≤ 1 := by
  have hs (l) := Finset.sum_nonneg (s := Finset.univ)
    (fun w : Fin l → Y => fun _ => poisson_nonneg ha w)
  exact (Finset.single_le_sum (fun w _ => poisson_nonneg ha w) (Finset.mem_univ u)).trans
    (((poisson_sum a).summable.le_tsum k (fun l _ => hs l)).trans_eq (poisson_sum a).tsum_eq)

section Limit

variable {J : Type*} {l : Filter J} {N : J → ℕ}

/-- The falling factorial is asymptotic to the leading power,
including along a nonmonotone random clock. -/
theorem choose_limit (hN : Tendsto N l atTop) (k : ℕ) :
    Tendsto (fun x => ((N x).choose k:ℝ) / (N x:ℝ)^k) l (𝓝 (1/k.factorial:ℝ)) := by
  have hn : Tendsto (fun x => (N x:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h (k : ℕ) : Tendsto (fun x => ((N x).descFactorial k:ℝ) / (N x:ℝ)^k) l (𝓝 1) := by
    induction k with
    | zero => simp [tendsto_const_nhds]
    | succ k ih =>
      have hd := ((tendsto_const_nhds (x := (k:ℝ))).div_atTop hn).const_sub 1
      rw [sub_zero] at hd
      have hh := hd.mul ih
      rw [mul_one] at hh
      refine hh.congr' ?_
      filter_upwards [hN.eventually_ge_atTop k, hN.eventually_gt_atTop 0] with x hx hp
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hx, pow_succ]
      field_simp
  refine ((h k).div_const (k.factorial:ℝ)).congr fun x => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_right_comm,
    mul_div_cancel_left₀ _ (by positivity : (k.factorial:ℝ) ≠ 0)]

private theorem zero_count {a : J → ℝ} {d : ℝ} (ha : Tendsto a l (𝓝 d))
    (hN : Tendsto N l atTop) (k : ℕ) :
    Tendsto (fun x => (1-a x/N x)^(N x-k)) l (𝓝 (exp (-d))) := by
  have hn : Tendsto (fun x => (N x:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  let z := fun x => 1-a x/N x
  have hz : Tendsto z l (𝓝 1) := by simpa using (ha.div_atTop hn).const_sub 1
  have h₀ := ha.neg.div hz one_ne_zero
  rw [div_one] at h₀
  have h₁ : Tendsto (fun x => N x * log (z x)) l (𝓝 (-d)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ ha.neg ?_ ?_
    · filter_upwards [hz.eventually_const_lt zero_lt_one, hn.eventually_gt_atTop 0] with x hx hp
      have hh := log_le_sub_one_of_pos (inv_pos.mpr hx)
      rw [log_inv] at hh
      rw [Pi.div_apply, div_le_iff₀ hx]
      have he := mul_le_mul_of_nonneg_left hh (mul_pos hp hx).le
      rw [mul_sub ((N x:ℝ) * z x) (z x)⁻¹ 1, mul_one, mul_inv_cancel_right₀ hx.ne'] at he
      have hw : (N x:ℝ) * z x = N x - a x := by
        rw [show z x = 1-a x/N x from rfl, mul_sub, mul_one,
          mul_div_cancel₀ _ hp.ne']
      linarith
    filter_upwards [hz.eventually_const_lt zero_lt_one, hn.eventually_gt_atTop 0] with x hx hp
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) hp.le).trans_eq ?_
    unfold z
    rw [sub_right_comm, sub_self, zero_sub, mul_neg, mul_div_cancel₀ _ hp.ne']
  have hh := h₁.rexp.div (hz.pow k) (by simp)
  rw [one_pow, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hz.eventually_const_lt zero_lt_one, hN.eventually_ge_atTop k] with x hx hk
  rw [Pi.div_apply, ← log_pow, exp_log (pow_pos hx _), pow_sub₀ _ hx.ne' hk, div_eq_mul_inv]

theorem continuous_total : Continuous (total (Y := Y)) := by unfold total; fun_prop

theorem continuous_poisson (u : Fin k → Y) : Continuous (fun a => poisson a u) := by
  unfold poisson total word
  fun_prop

/-- Local marked limit, valid even at zero intensities. -/
theorem binomial_limit {a : J → Y → ℝ} {d : Y → ℝ} (hN : Tendsto N l atTop)
    (ha : Tendsto a l (𝓝 d)) (u : Fin k → Y) :
    Tendsto (fun x => binomial (N x) ((N x:ℝ)⁻¹ • a x) u) l (𝓝 (poisson d u)) := by
  have hw : Continuous (fun a : Y → ℝ => word a u) := by unfold word; fun_prop
  have hz := zero_count ((continuous_total.tendsto _).comp ha) hN k
  have ht := ((choose_limit hN k).mul ((hw.tendsto _).comp ha)).mul hz
  rw [show (1:ℝ) / k.factorial * word d u * exp (-total d) = poisson d u by
    unfold poisson; ring] at ht
  refine ht.congr fun x => ?_
  have hv : total ((N x:ℝ)⁻¹ • a x) = total (a x)/N x := by
    simp only [total, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
  rw [binomial, hv, scale_word, Function.comp_apply, Function.comp_apply, inv_pow]
  ring

/-- Bounded extension off the cone of feasible intensities. -/
def finiteWeight (m : ℕ) (a : Y → ℝ) (u : Fin k → Y) :=
  max 0 (min 1 (binomial m ((m:ℝ)⁻¹ • |a|) u))

def weight (a : Y → ℝ) (u : Fin k → Y) := poisson |a| u

theorem finiteWeight_mem (m : ℕ) (a : Y → ℝ) (u : Fin k → Y) :
    finiteWeight m a u ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem weight_mem (a : Y → ℝ) (u : Fin k → Y) : weight a u ∈ Icc (0:ℝ) 1 :=
  ⟨poisson_nonneg (abs_nonneg _) _, poisson_le_one (abs_nonneg _) _⟩

omit [Fintype Y] in
private theorem abs_continuous : Continuous (fun a : Y → ℝ => |a|) :=
  continuous_pi fun y => (continuous_apply y).abs

theorem continuous_finiteWeight (m : ℕ) (u : Fin k → Y) :
    Continuous (fun a => finiteWeight m a u) := by
  have hh : Continuous (fun a : Y → ℝ => (m:ℝ)⁻¹ • |a|) :=
    (continuous_const (y := (m:ℝ)⁻¹)).smul abs_continuous
  unfold finiteWeight binomial word total
  fun_prop

theorem continuous_weight (u : Fin k → Y) : Continuous (fun a => weight a u) :=
  (continuous_poisson _).comp abs_continuous

theorem weight_limit {a : J → Y → ℝ} {d : Y → ℝ} (hN : Tendsto N l atTop)
    (ha : Tendsto a l (𝓝 d)) (u : Fin k → Y) :
    Tendsto (fun x => finiteWeight (N x) (a x) u) l (𝓝 (weight d u)) := by
  have ht : Tendsto (fun x => |a x|) l (𝓝 |d|) := (abs_continuous.tendsto d).comp ha
  have hh := (tendsto_const_nhds (x := (0:ℝ))).max
    ((tendsto_const_nhds (x := (1:ℝ))).min (binomial_limit hN ht u))
  change Tendsto _ _ (𝓝 (max 0 (min 1 (weight d u)))) at hh
  rwa [min_eq_right (weight_mem d u).2, max_eq_right (weight_mem d u).1] at hh

theorem weight_eq (p q : ProbDist Y ℝ) (hm : 0 < m) (u : Fin k → Y) :
    finiteWeight m ((m:ℝ) • rare p q) u = binomial m (rare p q) u := by
  have hh := rare_nonneg p q
  have he := rare_le_one p q
  rw [finiteWeight, abs_of_nonneg (smul_nonneg (Nat.cast_nonneg _) hh),
    inv_smul_smul₀ (by positivity : (m:ℝ) ≠ 0), min_eq_right (binomial_le_one hh he m u),
    max_eq_right (binomial_nonneg hh he m u)]

end Limit

section Hidden

variable {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  {M : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (M i)]

def intensity (p : ProbDist Y ℝ) (m : ℕ) (D : Source P Y) (ω : Ω) :=
  (m:ℝ) • rare p (D.row ω)

theorem intensity_measurable (p : ProbDist Y ℝ) (m : ℕ) (D : Source P Y) :
    AEMeasurable (intensity p m D) P := by
  refine AEMeasurable.of_eval fun y => ?_
  by_cases h : p y = 0
  · simpa only [intensity, Pi.smul_apply, smul_eq_mul, rare, ite_eq_left h]
      using (D.measurable y).const_mul (m:ℝ)
  simp only [intensity, Pi.smul_apply, rare, ite_eq_right h, smul_zero]
  exact aemeasurable_const

def grouped (p : ProbDist Y ℝ) (D : Source P Y) (m : ℕ) (u : Fin k → Y)
    (v : Fin (m - k) → Y) :=
  (m.choose k:ℝ) * ∫ ω, word (rare p (D.row ω)) u * word (ordinary p (D.row ω)) v ∂P

/-- The factorization is exact at each sample size. Dependence on
the hidden parameter remains inside the integral. -/
theorem grouped_eq (p : ProbDist Y ℝ) (D O : Source P Y)
    (h : ∀ᵐ ω ∂P, ordinary p (D.row ω) = (1 - total (rare p (D.row ω))) • (O.row ω).prob)
    (hm : 0 < m) (u : Fin k → Y) (v : Fin (m - k) → Y) :
    grouped p D m u v =
      ∫ ω, finiteWeight m (intensity p m D ω) u * (O.row ω).iid (m - k) v ∂P := by
  rw [grouped, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with ω hx
  rw [hx, scale_word, intensity, weight_eq p _ hm, binomial, ProbDist.iid_apply]
  unfold word
  ring

/-- All positively homogeneous column functionals agree before and
after discarding the interleaving. The states can use unrelated
spaces of hidden parameters. -/
theorem statistic (p : ProbDist Y ℝ) (D : ∀ i, Source (M i) Y) (m : ℕ)
    {f : (I → ℝ) → ℝ}
    (hf : ∀ c : ℝ, 0 ≤ c → ∀ z : I → ℝ, 0 ≤ z → f (c • z) = c * f z) :
    ∑ w : Fin m → Y, f (fun i => ((D i).replicate m).average w) =
      ∑ k ∈ Finset.range (m+1), ∑ u : Fin k → Y, ∑ v : Fin (m - k) → Y,
        f (fun i => grouped p (D i) m u v) := by
  let a := fun y i (ω : S i) => rare p ((D i).row ω) y
  let d := fun y i (ω : S i) => ordinary p ((D i).row ω) y
  let g := fun z : (i : I) → S i → ℝ => f (fun i => ∫ ω, z i ω ∂M i)
  have h₀ : g 0 = 0 := by
    have he : f 0 = 0 := by simpa using hf 0 le_rfl 0 le_rfl
    simpa only [g, Pi.zero_apply, integral_zero] using! he
  have hd (y : Y) : a y = 0 ∨ d y = 0 := by
    by_cases hy : p y = 0
    · exact Or.inr (funext fun i => funext fun ω => ite_eq_left hy)
    exact Or.inl (funext fun i => funext fun ω => ite_eq_right hy)
  have hs (y : Y) (i : I) (ω : S i) : (a+d) y i ω = (D i).row ω y :=
    congrFun (split p ((D i).row ω)) y
  refine Eq.trans ?_ ((interleaving a d g h₀ hd m).trans ?_)
  · simp only [column, g, Finset.prod_apply, hs]
    rfl
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [blocks, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hh : 0 ≤ fun i => ∫ ω, word (rare p ((D i).row ω)) u *
      word (ordinary p ((D i).row ω)) v ∂M i := by
    intro i
    exact integral_nonneg fun ω => mul_nonneg (word_nonneg (rare_nonneg p _) _)
      (word_nonneg (fun y => ite_nonneg le_rfl (((D i).row ω).nonneg y)) _)
  simp only [g, Pi.mul_apply, Finset.prod_apply]
  exact (hf _ (Nat.cast_nonneg _) _ hh).symm

end Hidden

end Rati.SLT.Phase.Panel.Marks
