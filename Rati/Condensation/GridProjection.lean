/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.RootCoins
import Mathlib.Tactic.FunProp

/-!
# Interpolating the identity matrix with normalized grid moments

The raw prefix tests give the correct averages at each root. An
affine projection preserves those averages and fixes the sum on
every input word.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {p : ℝ} {L g N : ℕ}

def hit {I : Type} [DecidableEq I] (i j : I) : ℂ := if i = j then 1 else 0

@[simp] theorem hit_total {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    ∑ j, hit i j = 1 := by simp [hit]

namespace Anchor

variable (a : Anchor Q L g)

def correct (u : Node Q → ℂ) (i : Node Q) := u i + (1 - ∑ j, u j) * a.value i

theorem correct_total (u : Node Q → ℂ) : ∑ i, a.correct u i = 1 := by
  simp only [correct,sum_add_distrib,← mul_sum,a.total,mul_one,add_sub_cancel]

theorem correct_eq {u : Node Q → ℂ} (w : ∑ j, u j = 1) : a.correct u = u := by
  ext1 i
  rw [correct,w,sub_self,zero_mul,add_zero]

def project (v : Fin Q.natDegree → ℂ) := a.correct (recover (point Q) L v)

theorem project_window (h : Bias Q p) {u : Node Q → ℂ} (w : ∑ j, u j = 1) :
    a.project (window (point Q) L u) = u := by
  rw [project,recover_window (node_inj Q) h.nonzero h.count,a.correct_eq w]

theorem continuous_project : Continuous a.project := by
  unfold project correct recover
  fun_prop

theorem project_grid (h : Bias Q p) {v : Fin Q.natDegree → ℂ} (t : ∀ j, Mesh N (v j))
    (k : ℕ) (l : k < L + Q.natDegree) :
    Mesh (N*g) (moment (point Q) (a.project v) k) := by
  let u := recover (point Q) L v
  have w : ∀ j : Fin Q.natDegree, Mesh N (window (point Q) L u j) := by
    rw [show window (d := Q.natDegree) (point Q) L u = v from
      window_recover (node_inj Q) h.nonzero h.count _ _]
    exact t
  have e : moment (point Q) (a.project v) k =
      moment (point Q) u k + (1 - ∑ j, u j) * moment (point Q) a.value k := by
    simp only [project,correct,moment,add_mul,sum_add_distrib,u,mul_assoc,mul_sum]
  rw [e]
  exact ((h.grid w k l).scale (dvd_mul_right _ _)).add
    ((Mesh.one.sub (h.grid_sum w)).mul (h.grid a.grid k l))

def retract (x : Input (L + Q.natDegree)) := a.project (fun j => prefixOn (L+j.val) x)

theorem retract_grid (h : Bias Q p) (x : Input (L + Q.natDegree)) (k : ℕ)
    (l : k < L + Q.natDegree) : Mesh g (moment (point Q) (a.retract x) k) := by
  simpa only [retract,one_mul] using a.project_grid h (fun j => prefix_grid (L+j.val) x) k l

theorem retract_total (x : Input (L + Q.natDegree)) : ∑ i, a.retract x i = 1 :=
  a.correct_total _

theorem retract_avg (h : Bias Q p) (i j : Node Q) :
    avg (point Q i) (fun x => a.retract x j) = hit i j := by
  have t (j : Node Q) : avg (point Q i) (fun x : Input (L + Q.natDegree) =>
      recover (point Q) L (fun k : Fin Q.natDegree => prefixOn (L+k.val) x) j) = hit i j := by
    simp only [recover,avg_sum,avg_mul,prefix_avg (Nat.add_le_add_left (Fin.isLt _).le L)]
    rw [left_dual (node_inj Q) h.nonzero h.count]
    simp [hit,eq_comm]
  unfold retract project correct
  rw [avg_add,avg_mul,avg_sub,avg_const,avg_sum]
  simp_rw [t,hit_total]
  simp

end Anchor

end Rati.Condensation.Law.Marginal.Consensus
