/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.GridProjection
import Mathlib.Tactic.Linarith

/-!
# Interior and exterior nodes

The interior nodes are exactly the physical biases. The product
weights of an exterior node have strictly increasing total variation.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
open scoped ComplexConjugate ComplexOrder
variable {Q : ℤ[X]} {p : ℝ}

def Visible (i : Node Q) := ((point Q i).re : ℂ) = point Q i ∧
  (point Q i).re ∈ Set.Ioo (0:ℝ) 1

abbrev Interior (Q : ℤ[X]) := {i : Node Q // Visible i}

open scoped Classical in
noncomputable instance (Q : ℤ[X]) : Fintype (Interior Q) :=
  inferInstanceAs (Fintype {i : Node Q // Visible i})

theorem Bias.visible (h : Bias Q p) : Visible h.main := ⟨rfl,h.inside⟩

def Bias.center (h : Bias Q p) : Interior Q := ⟨h.main,h.visible⟩

theorem Visible.gain_eq {i : Node Q} (v : Visible i) : gain (point Q i) = 1 := by
  unfold gain
  rw [← v.1,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg v.2.1.le,
    Complex.norm_of_nonneg (sub_nonneg.mpr v.2.2.le),add_sub_cancel]

theorem Bias.gain_gt (h : Bias Q p) {i : Node Q} (v : ¬ Visible i) :
    1 < gain (point Q i) := by
  by_contra! b
  set z := point Q i
  have c := Complex.re_le_norm z
  have d := Complex.re_le_norm (1-z)
  have a : z.re = ‖z‖ := by
    rw [Complex.sub_re,Complex.one_re] at d
    unfold gain at b
    linarith
  have e : (1-z).re = ‖1-z‖ := by
    rw [Complex.sub_re,Complex.one_re] at d ⊢
    unfold gain at b
    linarith
  exact v ⟨Complex.ext rfl (Complex.nonneg_iff.mp (Complex.re_eq_norm.mp a)).2,
    a.symm ▸ norm_pos_iff.mpr (h.nonzero i),by
      have f : 0 < (1-z).re := e.symm ▸ norm_pos_iff.mpr (sub_ne_zero.mpr (h.ne_one i).symm)
      simpa only [Complex.sub_re,Complex.one_re,sub_pos] using f⟩

def bar (i : Node Q) : Node Q := ⟨conj (point Q i), Multiset.mem_toFinset.mpr (mem_aroots.mpr
  ⟨(mem_aroots.mp (Multiset.mem_toFinset.mp i.property)).1,
    (aeval_algHom_apply ((starRingEnd ℂ).toIntAlgHom) (point Q i) Q).trans
      (by rw [node_root,map_zero])⟩)⟩

@[simp] theorem point_bar (i : Node Q) : point Q (bar i) = conj (point Q i) := rfl
@[simp] theorem bar_bar (i : Node Q) : bar (bar i) = i :=
  node_inj Q (Complex.conj_conj (point Q i))

def bars (Q : ℤ[X]) : Equiv.Perm (Node Q) := ⟨bar,bar,bar_bar,bar_bar⟩

theorem Visible.fixed {i : Node Q} (v : Visible i) : bar i = i :=
  node_inj Q (Complex.conj_eq_iff_re.mpr v.1)

def reflect (u : Node Q → ℂ) (i : Node Q) := conj (u (bar i))

theorem moment_reflect (u : Node Q → ℂ) (k : ℕ) :
    moment (point Q) (reflect u) k = conj (moment (point Q) u k) := by
  unfold moment
  conv_rhs => rw [← Equiv.sum_comp (bars Q)]
  simp only [map_sum,map_mul,map_pow,reflect,
    show ⇑(bars Q) = bar from rfl,point_bar,Complex.conj_conj]

theorem Bias.real_of_grid (h : Bias Q p) {N : ℕ} (l : 0 < N) {u : Node Q → ℂ}
    (w : ∀ k < Q.natDegree, Mesh N (moment (point Q) u k)) {i : Node Q} (v : Visible i) :
    ((u i).re : ℂ) = u i := by
  have a : window (d := Q.natDegree) (point Q) 0 (reflect u) = window (point Q) 0 u := by
    funext j
    rw [window,window,moment_reflect]
    exact Complex.conj_eq_iff_re.mpr ((w _ (by simp)).real l)
  have t := congrArg (recover (point Q) 0) a
  rw [recover_window (node_inj Q) h.nonzero h.count,
    recover_window (node_inj Q) h.nonzero h.count] at t
  apply Complex.conj_eq_iff_re.mp
  simpa only [reflect,v.fixed] using congrFun t i

end Rati.Condensation.Law.Marginal.Consensus
