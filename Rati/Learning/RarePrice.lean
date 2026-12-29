/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AbundantInput

/-!
# Pair discrimination can underprice a stream by any factor

There are three input symbols. With small probabilities a and b
for the first two, the desired event has probability a + c b.
Limit b to a narrow cone so the pair rate never exceeds three.
The actual cost can be any c ≥ 3, or exceed every finite rate
when c is negative.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

namespace RarePrice

variable {c r : ℝ} {M N : ℕ → ℕ}

structure State (c : ℝ) where
  a : ℝ
  b : ℝ
  nonneg : 0 ≤ b
  upper : a ≤ 1/4
  narrow : 2 * (1 + c^2) * b ≤ a

def origin (c : ℝ) : State c := ⟨0,0,le_rfl,by norm_num,by simp⟩

instance (c : ℝ) : Nonempty (State c) := ⟨origin c⟩

def edge (c : ℝ) : State c := ⟨1/4,0,le_rfl,le_rfl,by norm_num⟩
def corner (c : ℝ) : State c :=
  ⟨1/4,1 / (8 * (1 + c^2)),by positivity,le_rfl,by field_simp; linarith⟩

theorem bounds (x : State c) :
    0 ≤ x.a ∧ x.a + x.b ≤ 1 ∧ 0 ≤ x.a + c*x.b ∧ x.a + c*x.b ≤ 1 ∧
    x.a + c^2*x.b ≤ 2 * (x.a + c*x.b) ∧ x.a + c^2*x.b ≤ 1 - (x.a + c*x.b) := by
  have h₁ := mul_nonneg (sq_nonneg (c+1)) x.nonneg
  have h₂ := mul_nonneg (sq_nonneg (c-1)) x.nonneg
  have h₃ := mul_nonneg (sq_nonneg c) x.nonneg
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,x.nonneg,x.upper,x.narrow]

def input (c : ℝ) : Channel (State c) (Fin 3) ℝ where
  kernel x := {
    prob := ![x.a,x.b,1 - (x.a + x.b)]
    nonneg := by
      intro i
      fin_cases i
      · exact (bounds x).1
      · exact x.nonneg
      exact sub_nonneg.mpr (bounds x).2.1
    sum_eq_one := by simp [Fin.sum_univ_succ]; ring }

def output (c : ℝ) : Channel (State c) Bool ℝ where
  kernel x := Rare.coin (x.a + c*x.b) ⟨(bounds x).2.2.1,(bounds x).2.2.2.1⟩

theorem mean (x : State c) : output c x true = x.a + c*x.b := by
  simp [output,Rare.coin]

theorem affine (c : ℝ) : JointlyAffine (input c) (output c) := by
  intro x y t ht
  have hu := sub_nonneg.mpr ht.2
  let z : State c := ⟨(1-t)*x.a + t*y.a,(1-t)*x.b + t*y.b,
    add_nonneg (mul_nonneg hu x.nonneg) (mul_nonneg ht.1 y.nonneg),
    by linarith only [mul_le_mul_of_nonneg_left x.upper hu,
      mul_le_mul_of_nonneg_left y.upper ht.1],
    by linarith only [mul_le_mul_of_nonneg_left x.narrow hu,
      mul_le_mul_of_nonneg_left y.narrow ht.1]⟩
  refine ⟨z,fun i => ?_,fun j => ?_⟩
  · fin_cases i <;> simp [input,z]
    ring
  cases j <;> simp [mean,complement,z] <;> ring

def score (c : ℝ) : Fin 3 → ℝ := ![1,c,0]

theorem score_mean (x : State c) : (input c x).expect (score c) = output c x true := by
  simp [input,score,expect,Fin.sum_univ_succ,mean]
  ring

theorem score_second (x : State c) :
    (input c x).expect (fun i => score c i ^ 2) = x.a + c^2*x.b := by
  simp [input,score,expect,Fin.sum_univ_succ]
  ring

/-- The pairwise certificate stays bounded independently of c. -/
theorem comparison (c : ℝ) : Comparison (input c) (output c) 3 := by
  intro x y
  have h₁ := signed_cell (input c x) (input c y) (score c)
    ((output c x).nonneg true) ((output c y).nonneg true) (by norm_num : (0:ℝ) < 2)
    (by rw [score_mean,score_mean]) (by
      rw [score_second,score_second,mean,mean]
      linarith only [(bounds x).2.2.2.2.1,(bounds y).2.2.2.2.1])
  have h₂ := signed_cell (input c x) (input c y) (score c)
    ((output c y).nonneg false) ((output c x).nonneg false) zero_lt_one
    (by rw [score_mean,score_mean,complement,complement];ring) (by
      rw [score_second,score_second,complement,complement,mean,mean]
      linarith only [(bounds x).2.2.2.2.2,(bounds y).2.2.2.2.2])
  rw [triangular,Fintype.sum_bool,Rati.Math.Triangular.term_comm (output c x false)]
  linarith only [h₁,h₂]

theorem forced {f : Fin 3 → ℝ} (h : ∀ x, (input c x).expect f = output c x true) :
    f 1 = c := by
  have hz : f 2 = 0 := by simpa [input,mean,expect,Fin.sum_univ_succ,origin] using h (origin c)
  have hu : 1/4 * f 0 = 1/4 := by
    simpa [input,mean,expect,Fin.sum_univ_succ,edge,hz] using h (edge c)
  have ha : f 0 = 1 := by linarith only [hu]
  have hv : (corner c).b * f 1 = (corner c).b * c := by
    simpa [input,mean,expect,Fin.sum_univ_succ,hz,ha,mul_comm c] using h (corner c)
  exact mul_left_cancel₀ (by unfold corner; simp only; positivity : (corner c).b ≠ 0) hv

theorem constraint (h : Boundary (input c) (output c) r) : c ∈ Icc (0 : ℝ) r := by
  rcases h true with ⟨d,hd,hp⟩|⟨f,hf,he⟩
  · have hh : d ≤ 0 := by simpa [mean,origin] using hp (origin c)
    exact False.elim (hd.not_ge hh)
  rw [← forced he]
  exact hf 1

theorem allowed (hc : 3 ≤ c) : Boundary (input c) (output c) c := by
  intro a
  cases a
  · left
    refine ⟨1/4,by norm_num,fun x => ?_⟩
    rw [complement,mean]
    linarith only [x.upper,x.nonneg,x.narrow,mul_nonneg (sq_nonneg (c-1)) x.nonneg,
      mul_nonneg (sq_nonneg c) x.nonneg]
  right
  refine ⟨score c,fun i => ?_,score_mean⟩
  fin_cases i
  · exact ⟨zero_le_one, by change (1:ℝ) ≤ c; linarith⟩
  · exact ⟨by change 0 ≤ c; linarith,le_rfl⟩
  exact ⟨le_rfl,by change 0 ≤ c; linarith⟩

/-- Every prescribed rate c ≥ 3 is attained even though the
pair comparison always holds at 3. -/
theorem price (hc : 3 ≤ c) (hn : Tendsto N atTop atTop) :
    Vanishing (input c) (output c) M N ↔ AtLeast M N c := by
  constructor
  · intro h r hr hl
    exact h.exceeds (affine c) hn hr (fun hb => hl.not_ge (constraint hb).2)
  exact (allowed hc).sufficient (affine c) ((comparison c).mono hc)
    (by linarith) hn

/-- Subtraction makes every finite ratio impossible. Any ratio
tending to infinity suffices, however slowly it diverges. -/
theorem subtraction (hc : c < 0) (hn : Tendsto N atTop atTop) :
    Vanishing (input c) (output c) M N ↔
      Tendsto (fun i => (M i : ℝ) / N i) atTop atTop := by
  rw [← abundant_iff hn]
  exact ⟨fun h => h.abundant (affine c) hn (fun _ _ hb => hc.not_ge (constraint hb).1),
    (comparison c).abundant (by norm_num)⟩

end RarePrice

end Rati.Learning.SampleConversion
