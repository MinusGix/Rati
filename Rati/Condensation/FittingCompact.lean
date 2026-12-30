/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingIdentification

/-!
# Uniform agreement near the optimum

On a fixed alphabet, the probability vectors and the two
scaled scores have simultaneous convergent subsequences.
Agreement on the limiting support makes the second moment
of their difference small, uniformly over reference laws.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

variable {ν : ℕ → Law E} {s : ℕ → E → ℝ} {v : E → ℝ}

variable {r : ℕ → E → ℝ}

theorem extract_scores (c : ∀ j, Score f (ν j) (s j)) (d : ∀ j, Score f (ν j) (r j)) :
    ∃ (P : ProbDist E ℝ) (v w : E → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ i, Tendsto (fun j => (ν (φ j)).p i) atTop (𝓝 (P i))) ∧
      (∀ i, Tendsto (fun j => scale (ν (φ j)) (s (φ j)) i) atTop (𝓝 (v i))) ∧
      (∀ i, Tendsto (fun j => scale (ν (φ j)) (r (φ j)) i) atTop (𝓝 (w i))) := by
  let B := Icc (fun _ : E => (-3:ℝ)) (fun _ => 3)
  let C := Icc (fun _ : E => (0:ℝ)) (fun _ => 1)
  let x := fun j => ((ν j).p.prob, scale (ν j) (s j), scale (ν j) (r j))
  have u {μ : Law E} {l : E → ℝ} (k : Score f μ l) : scale μ l ∈ B :=
    ⟨fun i => (abs_le.mp (k.scaled i)).1,fun i => (abs_le.mp (k.scaled i)).2⟩
  have a (j) : x j ∈ C ×ˢ B ×ˢ B :=
    ⟨⟨(ν j).p.nonneg,(ν j).p.le_one⟩,u (c j),u (d j)⟩
  obtain ⟨⟨p,v,w⟩,m,φ,k,t⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq a
  rw [nhds_prod_eq,nhds_prod_eq] at t
  have l : ∀ i, Tendsto (fun j => (ν (φ j)).p i) atTop (𝓝 (p i)) :=
    tendsto_pi_nhds.mp t.fst
  have b : ∑ i, p i = 1 := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => l i)
    simp only [sum_eq_one] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  exact ⟨⟨p,m.1.1,b⟩,v,w,φ,k,l,tendsto_pi_nhds.mp t.snd.fst,tendsto_pi_nhds.mp t.snd.snd⟩

theorem scale_square (μ : Law E) (l g : E → ℝ) :
    μ.p.expect (fun i => (l i - g i)^2) = ∑ i, (scale μ l i - scale μ g i)^2 := by
  exact Finset.sum_congr rfl fun i _ => by
    rw [scale,scale,← mul_sub,mul_pow,sq_sqrt (μ.p.nonneg _)]

/-- A single allowed gap works over all positive laws, with no
lower bound on their smallest probability. -/
theorem uniform_alignment_of_agreement (h : Envelope f) (a : ∀ P, Agrees f P)
    {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (μ : Law E) (l g : E → ℝ), Score f μ l → Score f μ g →
      μ.p.expect g = f μ.p → f μ.p - μ.p.expect l ≤ δ →
      μ.p.expect (fun i => (l i - g i) ^ 2) ≤ ε := by
  by_contra! no
  choose ν s r c d o k bad using
    fun n : ℕ => no (1 / ((n:ℝ)+1)) (by positivity)
  obtain ⟨P,v,w,φ,m,t,u,z⟩ := extract_scores c d
  have b : Tendsto (fun j => f (ν (φ j)).p - (ν (φ j)).p.expect (s (φ j))) atTop (𝓝 0) :=
    squeeze_zero (fun j => sub_nonneg.mpr (c (φ j)).below) (fun j => k (φ j))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp m.tendsto_atTop)
  have y : Tendsto (fun j => f (ν (φ j)).p - (ν (φ j)).p.expect (r (φ j))) atTop (𝓝 0) := by
    simp only [o,sub_self,tendsto_const_nhds]
  obtain ⟨l,c',u'⟩ := contact_limit h t (fun j => c (φ j)) b u
  obtain ⟨g,d',z'⟩ := contact_limit h t (fun j => d (φ j)) y z
  have eq : v = w := by
    funext i
    rw [u',z']
    rcases (P.nonneg i).eq_or_lt with r|r
    · simp [← r]
    rw [a P c' d' i r]
  have l := tendsto_finsetSum Finset.univ (fun i _ => ((u i).sub (z i)).pow 2)
  simp only [eq,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    Finset.sum_const_zero] at l
  have r' := l.eventually (gt_mem_nhds e)
  obtain ⟨j,hj⟩ := r'.exists
  exact (bad (φ j)).not_ge ((scale_square _ _ _).trans_le hj.le)

theorem uniform_alignment (h : Envelope f) (a : ∀ P, ∃ g, Tangent f P g)
    {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (μ : Law E) (l g : E → ℝ), Score f μ l → Score f μ g →
      μ.p.expect g = f μ.p → f μ.p - μ.p.expect l ≤ δ →
      μ.p.expect (fun i => (l i - g i) ^ 2) ≤ ε :=
  uniform_alignment_of_agreement h (fun P => (a P).choose_spec.agrees) e

end Rati.Condensation.TwoReader.Histogram.Fitting
