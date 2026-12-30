/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogRateArithmetic

/-! # Comparing positive sequences at a common exponential scale

An explicit positivity condition keeps totalized logarithms
of zero from creating artificial limits. The scale can grow
arbitrarily slowly.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Filter Set Asymptotics
open scoped Topology
variable {T X Y : ℕ → ℝ} {x y a b u v s k : ℝ}

structure LogRate (T X : ℕ → ℝ) (x : ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < X n
  limit : Tendsto (fun n => log (X n) / T n) atTop (𝓝 x)

theorem LogRate.congr (h : LogRate T X x) (he : X =ᶠ[atTop] Y) : LogRate T Y x :=
  ⟨(h.positive.and he).mono fun _ hn => hn.1.trans_eq hn.2,
    h.limit.congr' (he.mono fun _ hn => by rw [hn])⟩

theorem LogRate.fixed (ht : Tendsto T atTop atTop) (ha : 0 < a) :
    LogRate T (fun _ => a) 0 :=
  ⟨.of_forall fun _ => ha, tendsto_const_nhds.div_atTop ht⟩

theorem LogRate.scale (ht : Tendsto T atTop atTop) : LogRate T T 0 :=
  ⟨ht.eventually (eventually_gt_atTop 0), isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht⟩

theorem LogRate.exponential (ht : Tendsto T atTop atTop) (x : ℝ) :
    LogRate T (fun n => exp (x * T n)) x := by
  refine ⟨.of_forall fun _ => exp_pos _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  rw [log_exp, mul_div_cancel_right₀ _ hn.ne']

theorem LogRate.mul (h : LogRate T X x) (g : LogRate T Y y) :
    LogRate T (fun n => X n * Y n) (x + y) := by
  refine ⟨(h.positive.and g.positive).mono fun _ hn => mul_pos hn.1 hn.2,
    (h.limit.add g.limit).congr' ?_⟩
  filter_upwards [h.positive, g.positive] with n hn he
  rw [log_mul hn.ne' he.ne', add_div]

theorem LogRate.div (h : LogRate T X x) (g : LogRate T Y y) :
    LogRate T (fun n => X n / Y n) (x - y) := by
  refine ⟨(h.positive.and g.positive).mono fun _ hn => div_pos hn.1 hn.2,
    (h.limit.sub g.limit).congr' ?_⟩
  filter_upwards [h.positive, g.positive] with n hn he
  rw [log_div hn.ne' he.ne', sub_div]

theorem LogRate.add (h : LogRate T X x) (g : LogRate T Y y) (ht : Tendsto T atTop atTop) :
    LogRate T (fun n => X n + Y n) (max x y) :=
  ⟨(h.positive.and g.positive).mono fun _ hn => add_pos hn.1 hn.2,
    log_rate_add ht h.positive g.positive h.limit g.limit⟩

theorem LogRate.maximum (h : LogRate T X x) (g : LogRate T Y y) (ht : Tendsto T atTop atTop) :
    LogRate T (fun n => max (X n) (Y n)) (max x y) :=
  ⟨h.positive.mono fun _ hn => lt_max_of_lt_left hn,
    log_rate_max ht h.positive g.positive h.limit g.limit⟩

theorem LogRate.vanishes (h : LogRate T X x) (ht : Tendsto T atTop atTop) (hx : x < 0) :
    Tendsto X atTop (𝓝 0) :=
  negative_log_rate ht h.positive h.limit hx

end Rati.SLT.Switch
