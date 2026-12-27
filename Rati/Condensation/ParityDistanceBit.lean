/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorInterpolation
import Rati.Condensation.ParityRigidityStability
import Rati.Condensation.ParityOrderChannel
import Rati.Condensation.ParityCoverRate

/-!
# Uniform two-way simulation from the support defect

On a spike with orientation b, the first report is b flipped with
probability p. Inverting this two-by-two matrix interpolates arbitrary
decision values. Pinsker and quadratic stability then pay for replacing
the spikes by the actual posteriors.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distance
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

variable (p : Noise) {D F S Y : Type} [Fintype F] [Fintype D] [Fintype S]
    {ν : Law F} {n r : ℕ} {C ε v : ℝ} {K : Channel State D ℝ}
    {z : F → Fin n → State} {s : F → S} {x : F → State} {y : Bool → F → Y}

theorem interpolate (L : ℝ) : Interpolates (raised p) L (L / (1 - 2*p.p)) := by
  have d : 0 < 1 - 2*p.p := by linarith only [p.small]
  intro u m
  let f := fun x : State => ((1-p.p) * u x.1 - p.p * u (!x.1)) / (1-2*p.p)
  refine ⟨f,fun x => ?_,fun b => ?_⟩
  · have k := p.pos
    have a := show 0 < 1-p.p by linarith only [p.small]
    have t (i : Bool) := mul_le_mul_of_nonneg_left (m i).2 k.le
    have j (i : Bool) := mul_le_mul_of_nonneg_left (m i).2 a.le
    have l := (m x.1).1.trans (m x.1).2
    unfold f
    rw [abs_div,abs_of_pos d]
    apply div_le_div_of_nonneg_right _ d.le
    exact abs_le.mpr ⟨by
      linarith only [t (!x.1),mul_nonneg a.le (m x.1).1,mul_nonneg a.le l],
      by linarith only [j x.1,mul_nonneg k.le (m (!x.1)).1,mul_nonneg k.le l]⟩
  · simp only [ProbDist.expect,f,← mul_div_assoc,← Finset.sum_div,div_eq_iff d.ne']
    cases b <;> norm_num [Fintype.sum_prod_type,raised,spike] <;> ring

theorem near_spike (a : LossBound p C) (q : ProbDist State ℝ) :
    ∃ b, tvDist q (raised p b).p ^ 2 ≤ C * defect p q.prob := by
  have h : q.prob ∈ Seed.weights State := by
    refine ⟨⟨q.nonneg,q.le_one⟩,mem_iInter.mpr fun i => ?_⟩
    cases i
    change Weighted.mass q.prob (fun _ => ()) () = 1
    simpa [Weighted.mass] using q.sum_eq_one
  obtain ⟨b,hb⟩ := a _ h
  have w : AbsCont q (raised p b).p := fun x _ => ((raised p b).pos x).ne'
  rw [Relative.equal_kl w] at hb
  exact ⟨b,le_trans (by linarith only [sq_nonneg (tvDist q (raised p b).p)])
    ((pinsker_ineq _ _ w).trans hb)⟩

/-- One constant works for all finite alphabets, priors, and action menus. -/
def Controls (C : ℝ) :=
  ∀ {D : Type} [Fintype D] [Nonempty D] (K : Channel State D ℝ),
    (bitChannel p).deficiency K ^ 2 ≤ C * channelDefect p K ∧
    K.deficiency (bitChannel p) ^ 2 ≤ C * channelDefect p K

theorem controls : ∃ C, 0 < C ∧ Controls p C := by
  obtain ⟨c,j,a⟩ := stability p
  let L := 2 / p.p
  have l : 0 < L := div_pos (by norm_num) p.pos
  have d : 0 < 1 - 2*p.p := by linarith only [p.small]
  refine ⟨(L + 2*(L / (1-2*p.p)))^2 * c,by positivity,?_⟩
  intro D i t K
  have k (x : State) : 1 ≤ L * (square p).p x := by
    rw [show L = 2 / p.p from rfl,div_mul_eq_mul_div,le_div_iff₀ p.pos,one_mul]
    exact minimum_cell p x
  have w := (interpolate p L).deficiency_sq (h := triple_push p) (s := label) k
    (triple_extremal p) (d := fun q => c * defect p q) (near_spike p a) K
  simpa only [channelDefect,posteriorMean,ProbDist.expect_const_mul,mul_assoc,bitChannel] using w

end Rati.Condensation.NoisyParity.Words.Distance
