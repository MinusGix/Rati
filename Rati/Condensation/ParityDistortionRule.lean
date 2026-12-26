/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionPrice

/-!
# The optimal error for a price per mistake
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise) {u v x : ℝ}

/-- Parameterize a price w by u = tanh (w/2). -/
def amount (u : ℝ) := log ((1+u)/(1-u))

def tiltOf (w : ℝ) := (exp w - 1)/(exp w + 1)

theorem tilt_mem (hw : 0 ≤ v) : tiltOf v ∈ Ico (0 : ℝ) 1 := by
  have h : 1 ≤ exp v := one_le_exp_iff.mpr hw
  refine ⟨div_nonneg (sub_nonneg.mpr h) (by positivity),?_⟩
  unfold tiltOf
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem amount_tilt (v : ℝ) : amount (tiltOf v) = v := by
  have den : 0 < exp v + 1 := by positivity
  have h : 0 < 1-tiltOf v := by
    unfold tiltOf
    rw [sub_pos,div_lt_iff₀ den]
    linarith
  have e : (1+tiltOf v)/(1-tiltOf v) = exp v := by
    rw [div_eq_iff h.ne']
    unfold tiltOf
    field_simp
    ring
  rw [amount,e,log_exp]

/-- Positive solution of u x² + p x = u (1-p), including u = 0. -/
def root (p u : ℝ) := 2*u*(1-p)/(p + √(p^2 + 4*u^2*(1-p)))

/-- The optimal correlation is the largest of three simple numbers. -/
def selected (p u : ℝ) := (1 - max (1-2*p) (max u (root p u)))/2

/-- Use a price directly in nats per error. -/
def target (p w : ℝ) := selected p (tiltOf w)

theorem root_nonneg (hu : 0 ≤ u) : 0 ≤ root n.p u := by
  have l := n.pos
  have m : 0 < 1-n.p := by linarith only [n.small]
  unfold root
  positivity

theorem root_eq (u : ℝ) :
    u * root n.p u ^ 2 + n.p * root n.p u = u * (1-n.p) := by
  let d := n.p^2 + 4*u^2*(1-n.p)
  have p := n.pos
  have h : 0 < 1-n.p := by linarith only [n.small]
  have hd : 0 ≤ d := by unfold d; positivity
  have l : 0 < n.p + √d := by positivity
  change u * (2*u*(1-n.p)/(n.p+√d))^2 + n.p * (2*u*(1-n.p)/(n.p+√d)) = _
  field_simp
  rw [show (n.p+√d)^2 = n.p^2 + 2*n.p*√d + d by nlinarith only [sq_sqrt hd]]
  unfold d
  ring

theorem root_le_iff (hu : 0 ≤ u) (hx : 0 ≤ x) :
    root n.p u ≤ x ↔ u * (1-n.p) ≤ u * x^2 + n.p * x := by
  have a : 0 < u*(root n.p u+x)+n.p := add_pos_of_nonneg_of_pos
    (mul_nonneg hu (add_nonneg (root_nonneg n hu) hx)) n.pos
  constructor
  · intro h
    linarith only [root_eq n u,mul_nonneg (sub_nonneg.mpr h) a.le]
  intro h
  by_contra! b
  linarith only [h,root_eq n u,mul_pos (sub_pos.mpr b) a]

theorem split_corr : (1-2*splitPoint n.p)^2 = 1-2*n.p := by
  linarith only [split_eq n]

theorem premium_iff {t : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc (splitPoint n.p) n.p) :
    amount u ≤ log (premium n.p t) ↔ root n.p u ≤ 1-2*t := by
  have pos := sub_pos.mpr hu.2
  have up : 0 < 1+u := by linarith only [hu.1]
  have den := mul_pos (show 0 < 1-t by linarith only [ht.2,n.small])
    (sub_pos.mpr ((split_mem n).1.trans_le ht.1))
  rw [root_le_iff n hu.1 (by linarith only [ht.2,n.small]),amount,
    log_le_log_iff (div_pos up pos) (premium_pos n ht),premium,div_le_div_iff₀ pos den]
  constructor <;> intro h <;> linarith only [h]

theorem premium_root {t : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Icc (splitPoint n.p) n.p) (h : 1 - 2 * t = root n.p u) :
    log (premium n.p t) = amount u := by
  have pos := sub_pos.mpr hu.2
  have den := mul_pos (show 0 < 1-t by linarith only [ht.2,n.small])
    (sub_pos.mpr ((split_mem n).1.trans_le ht.1))
  unfold amount premium
  congr 1
  rw [div_eq_div_iff den.ne' pos.ne']
  have r := root_eq n u
  rw [← h] at r
  linarith only [r]

theorem logarithmic (hu : u ∈ Ico (0 : ℝ) 1) :
    logOdds ((1-u)/2) = amount u := by
  have a : 0 < 1+u := by linarith only [hu.1]
  have b := sub_pos.mpr hu.2
  rw [logOdds,show 1-(1-u)/2 = (1+u)/2 by ring,
    log_div a.ne' two_ne_zero,log_div b.ne' two_ne_zero,amount,log_div a.ne' b.ne']
  ring

/-- The optimal point is either the free target p or a tangency.
The two tangency regimes join when the two roots coincide. -/
theorem selected_spec (hu : u ∈ Ico (0 : ℝ) 1) :
    let t := selected n.p u
    (t = n.p ∧ amount u ≤ entryPrice n.p) ∨
      (t ∈ Ioo 0 n.p ∧ HasDerivWithinAt (cost n.p) (-amount u) (Icc 0 n.p) t) := by
  let b := 1 - 2 * splitPoint n.p
  have a := (split_mem n).2
  have pos : 0 < b := by unfold b; linarith only [a,n.small]
  have cap : 1 - 2*n.p < b := by unfold b; linarith only [a]
  have eq : b^2 = 1-2*n.p := split_corr n
  dsimp only
  rcases le_or_gt b u with big|small
  · have le : root n.p u ≤ u := by
      rw [root_le_iff n hu.1 hu.1]
      have g : 1-2*n.p ≤ u^2 := eq.ge.trans (pow_le_pow_left₀ pos.le big _)
      linarith only [mul_le_mul_of_nonneg_left g hu.1]
    rw [selected,max_eq_left le,max_eq_right (cap.le.trans big)]
    have l := half_pos (sub_pos.mpr hu.2)
    have h : (1-u)/2 ≤ splitPoint n.p := by unfold b at big; linarith only [big]
    exact Or.inr ⟨⟨l,h.trans_lt a⟩,by rw [← logarithmic hu]; exact low_price n ⟨l,h⟩⟩
  have l : u ≤ root n.p u := by
    by_contra! low
    have h := (root_le_iff n hu.1 hu.1).mp low.le
    have g : u^2 < 1-2*n.p := (pow_lt_pow_left₀ small hu.1 (by decide : (2:ℕ) ≠ 0)).trans_eq eq
    linarith only [h,mul_lt_mul_of_pos_left g ((root_nonneg n hu.1).trans_lt low)]
  have h : root n.p u ≤ b := by
    rw [root_le_iff n hu.1 pos.le,eq]
    linarith only [mul_lt_mul_of_pos_left small n.pos]
  rw [selected,max_eq_right l]
  rcases le_or_gt (root n.p u) (1-2*n.p) with cheap|mid
  · rw [max_eq_left cheap,show (1-(1-2*n.p))/2 = n.p by ring,← price_at_free]
    exact Or.inl ⟨rfl,(premium_iff n hu ⟨a.le,le_rfl⟩).mpr cheap⟩
  rw [max_eq_right mid.le]
  have low : splitPoint n.p ≤ (1-root n.p u)/2 := by unfold b at h; linarith only [h]
  have up : (1-root n.p u)/2 < n.p := by linarith only [mid]
  have mem : (1-root n.p u)/2 ∈ Icc (splitPoint n.p) n.p := ⟨low,up.le⟩
  refine Or.inr ⟨⟨(half_pos n.pos).trans_le ((split_mem n).1.le.trans low),up⟩,?_⟩
  rw [← premium_root n hu mem (by ring)]
  exact high_price n mem

theorem target_mem (hv : 0 ≤ v) : target n.p v ∈ Ioc 0 n.p := by
  rcases selected_spec n (tilt_mem hv) with ⟨e,_⟩|⟨h,_⟩
  · rw [target,e]; exact ⟨n.pos,le_rfl⟩
  exact ⟨h.1,h.2.le⟩

theorem target_optimal (hv : 0 ≤ v) (h : x ∈ Icc 0 n.p) (ne : x ≠ target n.p v) :
    priced n.p v (target n.p v) < priced n.p v x := by
  have rule := selected_spec n (tilt_mem hv)
  dsimp only at rule
  rw [amount_tilt] at rule
  rcases rule with ⟨e,le⟩|⟨mem,d⟩
  · rw [target,e] at ne ⊢
    exact free_min n le ⟨h.1,h.2.lt_of_ne ne⟩
  exact priced_min n ⟨mem.1.le,mem.2.le⟩ d h ne

theorem target_free (hv : 0 ≤ v) : target n.p v = n.p ↔ v ≤ entryPrice n.p := by
  constructor
  · intro eq
    have rule := selected_spec n (tilt_mem hv)
    dsimp only at rule
    unfold target at eq
    rw [eq,amount_tilt] at rule
    rcases rule with h|h
    · exact h.2
    exact (lt_irrefl _ h.1.2).elim
  intro small
  by_contra ne
  have m := target_mem n hv
  exact (target_optimal n hv ⟨n.pos.le,le_rfl⟩ (Ne.symm ne)).not_ge
    (free_min n small ⟨m.1.le,m.2.lt_of_ne ne⟩).le

/-- The unique best bound, among all active error targets, given
a linear charge for mistakes. -/
theorem target_unique (hv : 0 ≤ v) :
    ∃! t, t ∈ Icc 0 n.p ∧ ∀ u ∈ Icc 0 n.p, priced n.p v t ≤ priced n.p v u := by
  have h : target n.p v ∈ Icc 0 n.p := ⟨(target_mem n hv).1.le,(target_mem n hv).2⟩
  refine ⟨target n.p v,⟨h,fun u m => ?_⟩,fun u k => ?_⟩
  · by_cases e : u = target n.p v
    · exact le_of_eq (congrArg _ e.symm)
    exact (target_optimal n hv m e).le
  exact by_contradiction fun ne => (target_optimal n hv k.1 ne).not_ge (k.2 _ h)

theorem continuous_target : Continuous (target n.p) := by
  have den (x : ℝ) : n.p + √(n.p^2 + 4*x^2*(1-n.p)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg n.pos (sqrt_nonneg _)).ne'
  have a : Continuous tiltOf := (continuous_exp.sub continuous_const).div
    (continuous_exp.add continuous_const) (fun x => by dsimp; positivity)
  have b : Continuous (root n.p) := by
    unfold root
    have num : Continuous (fun x : ℝ => 2*x*(1-n.p)) := by fun_prop
    have d : Continuous (fun x : ℝ => n.p + √(n.p^2 + 4*x^2*(1-n.p))) := by fun_prop
    exact num.div d den
  unfold target selected
  fun_prop

/-- Optimize directly over all operationally achievable pairs of
budgets. Positive prices force the same error even if larger targets
than p are allowed. -/
theorem optimal_price (hv : 0 ≤ v) :
    let t := target n.p v
    Predictable n (cost n.p t) t ∧ ∀ {w u : ℝ}, 0 ≤ u → Predictable n w u →
      priced n.p v t ≤ w + v*u ∧ (0 < v → priced n.p v t = w + v*u → u = t) := by
  let t := target n.p v
  have m := target_mem n hv
  refine ⟨(cost_iff n m.1.le).mpr le_rfl,?_⟩
  intro w u hl a
  have bound := (cost_iff n hl).mp a
  have active (b : ℝ) (h : b ∈ Icc 0 n.p) (e : cost n.p b ≤ w) :
      priced n.p v t ≤ w + v*b ∧ (priced n.p v t = w + v*b → b = t) := by
    by_cases ne : b = t
    · exact ⟨by rw [priced,← ne]; gcongr,fun _ => ne⟩
    have strict := (target_optimal n hv h ne).trans_le (add_le_add e (le_refl (v*b)))
    exact ⟨strict.le,fun eq => (strict.ne eq).elim⟩
  rcases le_or_gt u n.p with lo|hi
  · have p := active u ⟨hl,lo⟩ bound
    exact ⟨p.1,fun _ => p.2⟩
  rw [cost,ite_eq_left hi.le] at bound
  have b := (active n.p ⟨n.pos.le,le_rfl⟩ ((cost_free n).trans_le bound)).1
  refine ⟨b.trans (by gcongr),fun pos eq => ?_⟩
  exact ((b.trans_lt (by gcongr : w + v*n.p < w + v*u)).ne eq).elim

end Rati.Condensation.NoisyParity.Words.Distortion
