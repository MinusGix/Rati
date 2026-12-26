/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockRefinement

/-!
# Equal pairwise information at every block-rate minimum

If one gap were below the maximum, publicly time-share the proposed
auxiliary with a small amount of the description supported on that axis.
This strictly lowers the maximum.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

open Filter Topology

variable {E F B C X : Type} [Fintype E] [Fintype F]
    (μ : Law E) (x : Bool → E → X)

theorem help_nonneg (s : E → B) (i : Bool) : 0 ≤ help μ x s i := by
  apply sub_nonneg.mpr
  refine μ.given_le s ?_
  cases i
  · exact fun _ _ h => congrArg Prod.fst h
  · exact fun _ _ h => congrArg Prod.snd h

theorem residual_nonneg (s : E → B) : 0 ≤ residualInfo μ x s := by
  rw [residual_eq]
  exact sub_nonneg.mpr (μ.given_le _ fun _ _ h => congrArg Prod.snd h)

theorem help_rate (s : E → B) (i : Bool) :
    help μ x s i = μ.given (x i) s + commonRate μ x s - μ.H (x i) := by
  unfold help commonRate hiddenEntropy
  linarith only [μ.given_swap s (x i),μ.given_swap s (reports x)]

/-- Independent coin for randomizing two auxiliary descriptions. -/
def toss (a : ℝ) (h : a ∈ Ioo (0 : ℝ) 1) : Law Bool where
  p := {
    prob := fun b => if b then a else 1 - a
    nonneg := fun _ => by split <;> linarith [h.1,h.2]
    sum_eq_one := by simp }
  pos b := by
    change 0 < if b then a else 1 - a
    split <;> linarith [h.1,h.2]

/-- Public time sharing makes each of the three coordinates affine.
The two auxiliary alphabets need not be the same. -/
theorem time_share (q : E → B) (s : E → C) {a : ℝ} (h : a ∈ Ioo (0 : ℝ) 1) :
    ∃ (ν : Law (E × Bool)) (t : E × Bool → (B ⊕ C) × Bool),
      ν.Push μ Prod.fst ∧
      (∀ i, help ν (fun i => x i ∘ Prod.fst) t i =
        (1-a)*help μ x q i + a*help μ x s i) ∧
      residualInfo ν (fun i => x i ∘ Prod.fst) t =
        (1-a)*residualInfo μ x q + a*residualInfo μ x s := by
  let w := toss a h
  let ν := μ.prod w
  let tag : E × Bool → B ⊕ C := fun z => if z.2 then .inr (s z.1) else .inl (q z.1)
  let t := fun z => (tag z,z.2)
  have cond {Z : Type} (y : E → Z) : ν.given (y ∘ Prod.fst) t =
      (1-a)*μ.given y q + a*μ.given y s := by
    have l : μ.given y (fun e => tag (e,false)) = μ.given y q := μ.given_congr _ (by simp [tag])
    have r : μ.given y (fun e => tag (e,true)) = μ.given y s := μ.given_congr _ (by simp [tag])
    rw [prod_given_tag,Fintype.sum_bool]
    change a * μ.given y (fun e => tag (e,true)) + (1-a)*μ.given y (fun e => tag (e,false)) = _
    rw [l,r,add_comm]
  have j : ν.given (reports (fun i => x i ∘ Prod.fst)) t =
      (1-a)*μ.given (reports x) q + a*μ.given (reports x) s := cond (reports x)
  have joint : ν.H (reports (fun i => x i ∘ Prod.fst)) = μ.H (reports x) :=
    (μ.prod_fst w).H (reports x)
  refine ⟨ν,t,μ.prod_fst w,fun i => ?_,?_⟩
  · rw [help_rate,help_rate,help_rate,commonRate,commonRate,commonRate,cond,j,joint,
      (μ.prod_fst w).H]
    ring
  rw [residualInfo,residualInfo,residualInfo,cond,cond,j]
  ring

/-- Give the original description weight b, mixing it with a point
of height c on one axis. For b below r/v, every other coordinate is
below r. Take b up to r/v from the left, including when r = v. -/
private theorem axis_slack {u c r v : ℝ} (hr : 0 ≤ r) (hv : r ≤ v) (hc : 0 ≤ c)
    (mix : ∀ b ∈ Ioo (0 : ℝ) 1, b * v < r → r ≤ b * u + (1 - b) * c) :
    r*(v-u) ≤ (v-r)*c := by
  rcases hr.eq_or_lt with eq|pos
  · rw [← eq,zero_mul,sub_zero]
    exact mul_nonneg (hr.trans hv) hc
  have vp := pos.trans_le hv
  have a := div_pos pos vp
  have d : r/v ≤ 1 := (div_le_one vp).mpr hv
  have cont : Continuous (fun b : ℝ => b*u + (1-b)*c) := by fun_prop
  have lim : r ≤ r/v*u + (1-r/v)*c := by
    apply ge_of_tendsto (cont.continuousWithinAt (s := Iio (r/v)))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds a)] with b hb lo
    have lt : b < r/v := hb
    exact mix b ⟨lo,lt.trans_le d⟩ ((lt_div_iff₀ vp).mp lt)
  field_simp at lim
  linarith only [lim]

variable {μ} {ν : Law F} {p : F → E} {q : F → B}

theorem own_help (μ : Law E) (i : Bool) : help μ x (x i) i = 0 := by
  have f : Function.FactorsThrough (x i) (reports x) := by
    cases i
    · exact fun _ _ h => congrArg Prod.fst h
    · exact fun _ _ h => congrArg Prod.snd h
  rw [help,hiddenEntropy,(μ.given_zero_iff _ _).mpr (fun _ _ h => h),
    (μ.given_zero_iff _ _).mpr f,sub_zero]

theorem own_residual (μ : Law E) (i : Bool) : residualInfo μ x (x i) = 0 := by
  cases i
  · rw [residual_eq,(μ.given_zero_iff _ _).mpr (fun _ _ h => h),
      sub_eq_zero,eq_comm,μ.given_zero_iff]
    exact fun _ _ h => congrArg Prod.snd h
  rw [residual_eq',(μ.given_zero_iff _ _).mpr (fun _ _ h => h),
    sub_eq_zero,eq_comm,μ.given_zero_iff]
  exact fun _ _ h => congrArg Prod.snd h

private theorem silent_help (μ : Law E) (i : Bool) : help μ x (fun _ => ()) i = 0 := by
  rw [help,hiddenEntropy,(μ.given_zero_iff _ _).mpr (fun _ _ _ => rfl),
    (μ.given_zero_iff _ _).mpr (fun _ _ _ => rfl),sub_zero]

private theorem silent_residual (μ : Law E) :
    residualInfo μ x (fun _ => ()) = info μ x := by
  have h {A : Type} (y : E → A) : μ.given y (fun _ => ()) = μ.H y := by
    rw [Law.given,μ.H_const,sub_zero]
    exact μ.H_congr (by simp)
  rw [residualInfo,h,h,h,info,joint_reports]

/-- A single quantitative pinning inequality for the three coordinates,
valid on every finite extension and also at zero rate. -/
theorem tension_slack (push : ν.Push μ p) {v : ℝ}
    (h : tension ν (fun i => x i ∘ p) q ≤ v) :
    let y := fun i => x i ∘ p
    let r := singleRate μ x
    (∀ i, r*(v-help ν y q i) ≤ (v-r)*ν.given (y (!i)) (y i)) ∧
    r*(v-residualInfo ν y q) ≤ (v-r)*info ν y := by
  let y := fun i => x i ∘ p
  let r := singleRate μ x
  have hv := (singleRate_le x push q).trans h
  have hr := singleRate_nonneg μ x
  rw [tension,max_le_iff,max_le_iff] at h
  have mixed {D : Type} (s : F → D) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
      let f := fun i => b*help ν y q i + (1-b)*help ν y s i
      r ≤ max (max (f false) (f true))
        (b*residualInfo ν y q + (1-b)*residualInfo ν y s) := by
    obtain ⟨ρ,t,k,hq,j⟩ := time_share ν y q s (a := 1-b)
      ⟨sub_pos.mpr hb.2,sub_lt_self _ hb.1⟩
    have bound : r ≤ tension ρ (fun i => y i ∘ Prod.fst) t := singleRate_le x (k.comp push) t
    rwa [tension,hq,hq,j,sub_sub_cancel] at bound
  dsimp only
  refine ⟨fun i => ?_,?_⟩
  · have eq : help ν y (y (!i)) i = ν.given (y (!i)) (y i) := by
      have f : Function.FactorsThrough (y (!i)) (reports y) := by
        cases i
        · exact fun _ _ e => congrArg Prod.snd e
        · exact fun _ _ e => congrArg Prod.fst e
      rw [help,hiddenEntropy,(ν.given_zero_iff _ _).mpr f,sub_zero]
    rw [← eq]
    apply axis_slack hr hv (help_nonneg ν y (y (!i)) i)
    intro b hb lt
    have le := mixed (y (!i)) hb
    dsimp only at le
    rw [own_residual,mul_zero,add_zero,le_max_iff,le_max_iff] at le
    have keep := le.resolve_right ((mul_le_mul_of_nonneg_left h.2 hb.1.le).trans_lt lt).not_ge
    cases i
    · rw [Bool.not_false,own_help,mul_zero,add_zero] at keep
      exact keep.resolve_right ((mul_le_mul_of_nonneg_left h.1.2 hb.1.le).trans_lt lt).not_ge
    rw [Bool.not_true,own_help,mul_zero,add_zero] at keep
    exact keep.resolve_left ((mul_le_mul_of_nonneg_left h.1.1 hb.1.le).trans_lt lt).not_ge
  have pos : 0 ≤ info ν y := (residual_nonneg ν y _).trans_eq (silent_residual y ν)
  apply axis_slack hr hv pos
  intro b hb lt
  have le := mixed (fun _ => ()) hb
  dsimp only at le
  simp only [silent_help,mul_zero,add_zero,silent_residual,le_max_iff] at le
  exact le.resolve_left (not_or.mpr
    ⟨((mul_le_mul_of_nonneg_left h.1.1 hb.1.le).trans_lt lt).not_ge,
      ((mul_le_mul_of_nonneg_left h.1.2 hb.1.le).trans_lt lt).not_ge⟩)

/-- At every minimizer all three tension coordinates tie. This
includes independent, identical and deterministic reports. -/
theorem tied_minimum (push : ν.Push μ p)
    (opt : tension ν (fun i => x i ∘ p) q = singleRate μ x) :
    let y := fun i => x i ∘ p
    (∀ i, help ν y q i = singleRate μ x) ∧ residualInfo ν y q = singleRate μ x := by
  let y := fun i => x i ∘ p
  have bounds : tension ν y q ≤ singleRate μ x := opt.le
  rw [tension,max_le_iff,max_le_iff] at bounds
  rcases (tension_nonneg ν y q).trans_eq opt |>.eq_or_lt with e|pos
  · refine ⟨fun i => le_antisymm ?_ (e ▸ help_nonneg ν y q i),
      le_antisymm bounds.2 (e ▸ residual_nonneg ν y q)⟩
    cases i
    · exact bounds.1.1
    · exact bounds.1.2
  have a := tension_slack x push opt.le
  have tight {u c : ℝ} (up : u ≤ singleRate μ x)
      (b : singleRate μ x*(singleRate μ x-u) ≤ (singleRate μ x-singleRate μ x)*c) :
      u = singleRate μ x := by
    rw [sub_self,zero_mul] at b
    exact up.antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right b pos))
  refine ⟨fun i => tight ?_ (a.1 i),tight bounds.2 a.2⟩
  cases i
  · exact bounds.1.1
  · exact bounds.1.2

theorem help_gained (μ : Law E) (s : E → B) (i : Bool) :
    help μ x s i = commonRate μ x s - gained μ x s i := by
  unfold help commonRate gained hiddenEntropy
  linarith only [μ.given_swap s (reports x)]

theorem residual_gained (μ : Law E) (s : E → B) :
    residualInfo μ x s = commonRate μ x s + info μ x -
      gained μ x s false - gained μ x s true := by
  have j := joint_gap μ x s
  unfold commonRate gained
  unfold hiddenEntropy at j
  linarith only [j,μ.given_swap s (reports x)]

theorem tension_of_pinned (μ : Law E) (s : E → B)
    (h : ∀ i, gained μ x s i = info μ x) :
    tension μ x s = commonRate μ x s - info μ x := by
  rw [tension,help_gained,help_gained,residual_gained,h,h,add_sub_cancel_right,max_self,max_self]

/-- At the optimum both private rates are forced. All three pairwise
mutual informations must equal that of the two original reports. -/
theorem pinned_iff (push : ν.Push μ p) (q : F → B) :
    tension ν (fun i => x i ∘ p) q = singleRate μ x ↔
      (∀ i, gained ν (fun i => x i ∘ p) q i = info μ x) ∧
      commonRate ν (fun i => x i ∘ p) q = singleRate μ x + info μ x := by
  let y := fun i => x i ∘ p
  have eq : info ν y = info μ x := info_pull push x
  constructor
  · intro h
    obtain ⟨g,r⟩ := tied_minimum x push h
    have a := g false
    have b := g true
    rw [help_gained] at a b
    rw [residual_gained,eq] at r
    constructor
    · intro i
      cases i <;> linarith only [a,b,r]
    linarith only [a,b,r]
  rintro ⟨g,c⟩
  rw [tension_of_pinned _ _ _ (fun i => (g i).trans eq.symm),c,eq,add_sub_cancel_right]

/-- The private-rate constraints in the lossless Gray–Wyner description,
with a strict equality version for pinning. -/
theorem private_bound (μ : Law E) (s : E → B) (i : Bool) :
    (info μ x ≤ gained μ x s i ↔ μ.given (x i) s ≤ μ.given (x i) (x (!i))) ∧
    (gained μ x s i = info μ x ↔ μ.given (x i) s = μ.given (x i) (x (!i))) := by
  have h : μ.H (fun w => (x i w,x (!i) w)) = μ.H (reports x) := by
    cases i
    · rfl
    exact μ.H_congr (by simp [reports,and_comm])
  have t : gained μ x s i - info μ x = μ.given (x i) (x (!i)) - μ.given (x i) s := by
    rw [given,h,gained,info,joint_reports]
    cases i <;> simp only [Bool.not_true,Bool.not_false] <;>
      linarith only [μ.given_swap s (x true),μ.given_swap s (x false)]
  constructor <;> constructor <;> intro k <;> linarith only [t,k]

/-- No auxiliary satisfying both private-rate budgets can use a smaller
common rate. At equality both budgets necessarily bind. -/
theorem common_minimum (push : ν.Push μ p) (q : F → B)
    (cap : ∀ i, ν.given (x i ∘ p) q ≤ μ.given (x i) (x (!i))) :
    singleRate μ x + info μ x ≤ commonRate ν (fun i => x i ∘ p) q ∧
    (commonRate ν (fun i => x i ∘ p) q = singleRate μ x + info μ x →
      ∀ i, ν.given (x i ∘ p) q = μ.given (x i) (x (!i))) := by
  let y := fun i => x i ∘ p
  have eq : info ν y = info μ x := info_pull push x
  have lower (i : Bool) : info μ x ≤ gained ν y q i := by
    rw [← eq,(private_bound y ν q i).1]
    exact (cap i).trans_eq (push.given (x i) (x (!i))).symm
  have le : tension ν y q ≤ commonRate ν y q - info μ x := by
    rw [tension,help_gained,help_gained,residual_gained,max_le_iff,max_le_iff]
    exact ⟨⟨sub_le_sub_left (lower _) _,sub_le_sub_left (lower _) _⟩,
      by linarith only [eq,lower false,lower true]⟩
  have k := singleRate_le x push q
  refine ⟨le_sub_iff_add_le.mp (k.trans le),fun h i => ?_⟩
  have opt : tension ν y q = singleRate μ x := le_antisymm
    (le.trans (by rw [h,add_sub_cancel_right])) k
  have g := ((pinned_iff x push q).mp opt).1 i
  exact ((private_bound y ν q i).2.mp (g.trans eq.symm)).trans (push.given (x i) (x (!i)))

/-- The minimum common rate is attained at exactly the two private
conditional entropies on a label alphabet of size at most |E| + 2. -/
theorem pinned_minimum (μ : Law E) :
    ∃ (F : Type) (_ : Fintype F) (ν : Law F) (p : F → E) (q : F → Labels E),
      ν.Push μ p ∧ (∀ i, ν.given (x i ∘ p) q = μ.given (x i) (x (!i))) ∧
      commonRate ν (fun i => x i ∘ p) q = singleRate μ x + info μ x := by
  obtain ⟨F,_,ν,p,q,_,push,opt⟩ := singleRate_attained x μ
  obtain ⟨g,c⟩ := (pinned_iff x push q).mp opt
  refine ⟨F,inferInstance,ν,p,q,push,fun i => ?_,c⟩
  exact ((private_bound _ ν q i).2.mp ((g i).trans (info_pull push x).symm)).trans
    (push.given (x i) (x (!i)))

end Rati.Condensation.TwoReader
