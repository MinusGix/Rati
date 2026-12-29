/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedObjective

/-!
# Unknown noise and a prescribed fraction of disagreement errors

One table for all noise and mask laws at each block length and
requested fraction. The price is within the same logarithmic
allowance for all fractions from zero (excluded) to one half.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Universal Masks.Frozen

open Filter Topology

variable {n : ℕ} {c v : ℝ} {s : Input n → Input n}

theorem target (x : Noise) (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    c * x.p ∈ Ioc (0 : ℝ) x.p ∧
      Distortion.cost x.p (c*x.p) = binEntropy x.p - binEntropy (c*x.p) := by
  have h := mul_le_mul_of_nonneg_right hc.2 x.pos.le
  have h' : c*x.p ≤ x.p := by linarith only [h,x.pos]
  exact ⟨⟨mul_pos hc.1 x.pos,h'⟩,
    Distortion.cost_product x h' (by nlinarith only [h,sq_nonneg (c*x.p)])⟩

/-- One public record of the two forecast words and the disagreement
count. The mask spaces, mask laws, and noise are arbitrary. -/
def Meets (s : Input n → Input n) (c v : ℝ) : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V),
    Same (Block.archive μ ν (publish s)) (Block.reports μ ν n) ∧
    Decodes (words n Masks.obs) (raw (words n Masks.obs) (publish (U:=U) (V:=V) s)) ∧
    ∀ x : Noise,
      (∀ i, forecasts s x i ≤ n * (c * x.p)) ∧
      bill s μ ν x ∈ Ioc (n * Distortion.cost x.p (c*x.p))
        (n * Distortion.cost x.p (c*x.p) + v)

theorem Meets.mono {v' : ℝ} (b : Meets s c v) (h : v ≤ v') : Meets s c v' := by
  refine fun {_ _} _ _ μ ν => ⟨(b μ ν).1,(b μ ν).2.1,fun x => ?_⟩
  obtain ⟨e,l,u⟩ := (b μ ν).2.2 x
  exact ⟨e,l,u.trans (add_le_add le_rfl h)⟩

theorem fitted (hn : 0 < n) (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ s : Input n → Input n, Meets s c (bound n) := by
  obtain ⟨s,b⟩ := Fitted.common_table hn hc
  refine ⟨s,fun {_ _} _ _ μ ν => ⟨supplies s μ ν,raw_decodes _ _,fun x => ?_⟩⟩
  obtain ⟨u,h⟩ := b x
  obtain ⟨ht,eq⟩ := target x hc
  refine ⟨h,above s μ ν x hn ht.1 h,(under s μ ν x ht h u).trans_eq ?_⟩
  rw [eq,base]
  ring

theorem small {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, bound n < n * ε := by
  have u : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have v : Tendsto (fun n : ℕ => (3.43 + 4*log 2) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := v.add (u.const_mul 4)
  rw [mul_zero,add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n hε h₀
  have p : (0:ℝ) < n := by positivity
  have l : log (n+1:ℝ) ≤ log 2 + log n := by
    rw [← log_mul two_ne_zero p.ne']
    exact log_le_log (by positivity) (by linarith only [show (1:ℝ) ≤ n by exact_mod_cast h₀])
  have a : 3.43 + 4*log 2 + 4*log n < n*ε := by
    rw [mul_comm (n:ℝ),← div_lt_iff₀ p,add_div,mul_div_assoc]
    exact hε
  rw [bound]
  linarith only [l,a]

/-- Even the error fraction can vary with length. The table is
chosen for that fraction and length alone. -/
theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c ∈ Ioc (0 : ℝ) (1 / 2),
      ∃ s : Input n → Input n, Meets s c (n*ε) := by
  filter_upwards [small he,eventually_gt_atTop 0] with n h hn
  intro c hc
  obtain ⟨s,b⟩ := fitted hn hc
  exact ⟨s,b.mono h.le⟩

end Rati.Condensation.NoisyParity.Words.Fitted
