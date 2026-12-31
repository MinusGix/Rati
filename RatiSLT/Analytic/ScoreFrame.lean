/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.VectorComparison
import RatiSLT.Analytic.GroupDistance

/-!
# Orthogonal frames for finite sets of likelihood contrasts

A frame here consists of actual random variables. Each is a linear
combination of the supplied scores pointwise, and each supplied score
is recovered in the frame almost surely. This asymmetry keeps the
empirical linear identities usable on any iid realization.

Orthogonalization may start with a prescribed unit score. It discards
zero-variance remainders, so the number of directions is exactly the
rank of the original Gram operator. No nonsingularity, atomlessness or
choice of representative in an L² quotient is required.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {A I J X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {G : A → X → ℝ} {F : I → X → ℝ} {Y : J → X → ℝ} {f g h : X → ℝ}

open Hull

/-- Exact linear combinations of the supplied representatives. -/
def synthesis [Fintype I] (F : I → X → ℝ) : (I → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun := combination F
  map_add' x y := by ext; simp [combination,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [combination,Finset.mul_sum,mul_assoc]

omit [MeasurableSpace X] in
theorem synthesis_mem [Fintype I] (F : I → X → ℝ) (i : I) :
    F i ∈ (synthesis F).range := by
  classical
  exact ⟨Pi.single i 1,point ..⟩

omit [MeasurableSpace X] in
theorem combination_mem [Fintype I] {S : Submodule ℝ (X → ℝ)}
    (hF : ∀ i, F i ∈ S) (u : I → ℝ) : combination F u ∈ S := by
  rw [show combination F u = ∑ i, u i • F i by ext; simp [combination, Finset.sum_apply]]
  exact S.sum_mem fun i _ => S.smul_mem _ (hF i)

omit [IsProbabilityMeasure q] in
theorem combination_third [Fintype I] (h₃ : ∀ i, MemLp (F i) 3 q) (u : I → ℝ) :
    MemLp (combination F u) 3 q :=
  memLp_finsetSum _ fun i _ => (h₃ i).const_mul _

omit [IsProbabilityMeasure q] in
theorem cross_left_scale (q : Measure X) (f g : X → ℝ) (a : ℝ) :
    cross q (fun x => a * f x) g = a * cross q f g := by
  rw [cross_comm,cross_mul,cross_comm]

/-- An orthogonality test for containment in the covariance span. -/
def Covered (q : Measure X) (F : I → X → ℝ) (g : X → ℝ) : Prop :=
  ∀ h, Score q h → (∀ i, cross q (F i) h = 0) → cross q g h = 0

omit [IsProbabilityMeasure q] in
theorem Covered.mono (hg : Covered q F g) (he : ∀ i, ∃ j, F i = Y j) :
    Covered q Y g := by
  intro h hh hY
  refine hg h hh fun i => ?_
  obtain ⟨j,hj⟩ := he i
  rw [hj,hY]

omit [IsProbabilityMeasure q] in
theorem covered_mem [Fintype I] (hF : ∀ i, Score q (F i)) (hg : g ∈ (synthesis F).range) :
    Covered q F g := by
  obtain ⟨u,rfl⟩ := hg
  intro h hh he
  change cross q (combination F u) h = 0
  rw [cross_combination hF hh]
  simp [he]

def projection [Fintype I] (q : Measure X) (F : I → X → ℝ) (g : X → ℝ) :=
  combination F (fun i => cross q g (F i))

def remainder [Fintype I] (q : Measure X) (F : I → X → ℝ) (g : X → ℝ) :=
  g - projection q F g

namespace OrthonormalScores

variable [Fintype I] (H : OrthonormalScores q F)
include H

omit [IsProbabilityMeasure q] in
theorem coeff (u : I → ℝ) (i : I) : cross q (combination F u) (F i) = u i := by
  rw [cross_combination H.score (H.score i),Finset.sum_eq_single i]
  · rw [H.unit,mul_one]
  · intro j _ he
    rw [H.perp _ _ he,mul_zero]
  simp

theorem proj_score (g : X → ℝ) : Score q (projection q F g) :=
  combination_score H.score _

theorem rem_score (hg : Score q g) : Score q (remainder q F g) :=
  hg.sub (H.proj_score _)

omit [IsProbabilityMeasure q] in
theorem rem_third (hg : MemLp g 3 q) : MemLp (remainder q F g) 3 q :=
  hg.sub (combination_third H.third _)

theorem rem_perp (hg : Score q g) (i : I) : cross q (remainder q F g) (F i) = 0 := by
  rw [remainder, cross_sub hg (H.proj_score _) (H.score _),projection,H.coeff,sub_self]

theorem expand (hg : Score q g) (hc : Covered q F g) : g =ᵐ[q] projection q F g := by
  have hr := H.rem_score hg
  have hp (i) : cross q (F i) (remainder q F g) = 0 := by
    rw [cross_comm,H.rem_perp hg]
  have he : cross q (remainder q F g) (remainder q F g) = 0 := by
    conv_lhs => arg 2; unfold remainder
    rw [cross_sub hg (H.proj_score _) hr, hc _ hr hp,
      covered_mem H.score (show projection q F g ∈ (synthesis F).range from ⟨_,rfl⟩) _ hr hp,
      sub_zero]
  filter_upwards [(cross_eq_zero hr).mp he] with x hx
  exact sub_eq_zero.mp hx

theorem rem_pos (hg : Score q g) (hc : ¬ Covered q F g) :
    0 < cross q (remainder q F g) (remainder q F g) := by
  refine lt_of_le_of_ne (cross_nonneg ..) fun he => hc ?_
  have hz := (cross_eq_zero (H.rem_score hg)).mp he.symm
  have hh : g =ᵐ[q] projection q F g := hz.mono fun _ hx => sub_eq_zero.mp hx
  intro h h₁ he
  rw [cross_congr hh, projection,cross_combination H.score h₁]
  simp [he]

omit [Fintype I] [IsProbabilityMeasure q] in
theorem adjoin (hg : Score q g) (h₃ : MemLp g 3 q) (hn : cross q g g = 1)
    (hp : ∀ i, cross q g (F i) = 0) :
    OrthonormalScores q (fun i : Option I => Option.elim i g F) where
  score := by
    rintro (_|i)
    · exact hg
    · exact H.score i
  third := by
    rintro (_|i)
    · exact h₃
    · exact H.third i
  unit := by
    rintro (_|i)
    · exact hn
    · exact H.unit i
  perp := by
    rintro (_|i) (_|j) he
    · exact (he rfl).elim
    · exact hp j
    · exact (cross_comm ..).trans (hp i)
    · exact H.perp _ _ fun h => he (congrArg some h)

omit [Fintype I] [IsProbabilityMeasure q] in
theorem join (H' : OrthonormalScores q Y) (hp : ∀ i j, cross q (F i) (Y j) = 0) :
    OrthonormalScores q (Sum.elim F Y) where
  score := by
    rintro (i|j)
    · exact H.score i
    · exact H'.score j
  third := by
    rintro (i|j)
    · exact H.third i
    · exact H'.third j
  unit := by
    rintro (i|j)
    · exact H.unit i
    · exact H'.unit j
  perp := by
    rintro (i|k) (j|l) he
    · exact H.perp _ _ fun h => he (congrArg Sum.inl h)
    · exact hp i l
    · exact (cross_comm ..).trans (hp j k)
    · exact H'.perp _ _ fun h => he (congrArg Sum.inr h)

theorem cover_adjoin (hg : Score q g) {c : ℝ} (hc : c ≠ 0) :
    Covered q (fun i : Option I => Option.elim i (fun x => c * remainder q F g x) F) g := by
  intro h hh he
  have hr : cross q (fun x => c * remainder q F g x) h = 0 := he none
  have hp (i) : cross q (F i) h = 0 := he (some i)
  rw [cross_left_scale,remainder,cross_sub hg (H.proj_score _) hh,projection,
    cross_combination H.score hh] at hr
  simpa [hp] using (mul_eq_zero.mp hr).resolve_left hc

end OrthonormalScores

/-- Exact generation from a family of representatives and a complete
orthogonal expansion of that family modulo null sets. -/
structure ScoreFrame [Fintype A] (q : Measure X) (G : A → X → ℝ) (F : I → X → ℝ)
    : Prop extends OrthonormalScores q F where
  generated : ∀ i, F i ∈ (synthesis G).range
  covers : ∀ a, Covered q F (G a)

namespace ScoreFrame

variable [Fintype A] (hG : ∀ a, Score q (G a)) (h₃ : ∀ a, MemLp (G a) 3 q)
include hG h₃

private theorem complete {B : Type} [Finite B] {L : B → X → ℝ} (hL : OrthonormalScores q L)
    (hgen : ∀ j, L j ∈ (synthesis G).range) (s : Finset A) :
    ∃ (I : Type) (_ : Fintype I) (F : I → X → ℝ), OrthonormalScores q F ∧
      (∀ j, F j ∈ (synthesis G).range) ∧ (∀ i, ∃ j, L i = F j) ∧
      ∀ a ∈ s, Covered q F (G a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨B,Fintype.ofFinite B,L,hL,hgen,fun i => ⟨i,rfl⟩,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨I,fi,F,H,hF,he,hs⟩ := ih
    by_cases hc : Covered q F (G a)
    · exact ⟨I,fi,F,H,hF,he,(Finset.forall_mem_insert _ _ _).mpr ⟨hc,hs⟩⟩
    let g := remainder q F (G a)
    let c := (√(cross q g g))⁻¹
    have hp : 0 < cross q g g := H.rem_pos (hG _) hc
    have hc' : 0 < c := inv_pos.mpr (sqrt_pos.mpr hp)
    have hn : cross q (fun x => c*g x) (fun x => c*g x) = 1 := by
      rw [cross_scale]
      unfold c
      rw [inv_pow,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
    let Y (j : Option I) := Option.elim j (fun x => c * g x) F
    have hy (i) : ∃ j, F i = Y j := ⟨some i,rfl⟩
    refine ⟨Option I,inferInstance,Y,
      H.adjoin ((H.rem_score (hG a)).scale c) ((H.rem_third (h₃ a)).const_mul c)
        hn (fun i => by rw [cross_left_scale, show g = remainder q F (G a) from rfl,
          H.rem_perp (hG a) i,mul_zero]),?_,?_,?_⟩
    · rintro (_|i)
      · exact (synthesis G).range.smul_mem c ((synthesis G).range.sub_mem
          (synthesis_mem _ _) (combination_mem hF _))
      · exact hF i
    · intro i
      obtain ⟨j,hj⟩ := he i
      exact ⟨some j,hj⟩
    exact (Finset.forall_mem_insert _ _ _).mpr ⟨H.cover_adjoin (hG a) hc'.ne',
      fun b hb => (hs b hb).mono hy⟩

theorem exists_frame :
    ∃ (I : Type) (_ : Fintype I) (F : I → X → ℝ), ScoreFrame q G F := by
  have he : OrthonormalScores q (fun _ : Empty => (0 : X → ℝ)) :=
    ⟨nofun,nofun,nofun,nofun⟩
  obtain ⟨I,fi,F,H,hF,_,hc⟩ := complete hG h₃ he nofun Finset.univ
  exact ⟨I,fi,F,H,hF,fun a => hc a (Finset.mem_univ _)⟩

theorem anchored (hg : g ∈ (synthesis G).range) (hn : cross q g g = 1) :
    ∃ (I : Type) (_ : Fintype I) (F : I → X → ℝ), ScoreFrame q G F ∧ ∃ i, F i = g := by
  have hs : Score q g ∧ MemLp g 3 q := by
    obtain ⟨u,rfl⟩ := hg
    exact ⟨combination_score hG _,combination_third h₃ _⟩
  have he : OrthonormalScores q (fun _ : Unit => g) :=
    ⟨fun _ => hs.1,fun _ => hs.2,fun _ => hn,
      fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨I,fi,F,H,hF,hl,hc⟩ := complete hG h₃ he (fun _ => hg) Finset.univ
  obtain ⟨i,hi⟩ := hl ()
  exact ⟨I,fi,F,⟨H,hF,fun a => hc a (Finset.mem_univ _)⟩,i,hi.symm⟩

omit h₃
variable [Fintype I] (H : ScoreFrame q G F)
include H

theorem expansion (a : A) : G a =ᵐ[q] projection q F (G a) :=
  H.expand (hG _) (H.covers _)

theorem complete_combination (u : A → ℝ) :
    combination G u =ᵐ[q] projection q F (combination G u) := by
  apply H.expand (combination_score hG _)
  intro h hh hF
  rw [cross_combination hG hh]
  exact Finset.sum_eq_zero fun i _ => by rw [H.covers _ _ hh hF,mul_zero]

/-- A frame maps independent coordinates to the original covariance
range. Its components are the covariances with the original family. -/
def analysisMap (q : Measure X) (G : A → X → ℝ) (F : I → X → ℝ) :
    (I → ℝ) →ₗ[ℝ] A → ℝ where
  toFun u a := ∑ i, u i * cross q (F i) (G a)
  map_add' u v := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c u := by ext; simp [Finset.mul_sum,mul_assoc]

section
omit H
variable (B : OrthonormalScores q F) (hs : ∀ i, F i ∈ (synthesis G).range)
include B

omit [IsProbabilityMeasure q] [Fintype A] in
theorem analysis_eq (u : I → ℝ) (a : A) :
    analysisMap q G F u a = cross q (combination F u) (G a) :=
  (cross_combination B.score (hG _) _).symm

include hs

theorem injective : Injective (analysisMap q G F) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  have he (a : A) : cross q (G a) (combination F u) = 0 := by
    rw [cross_comm, ← analysis_eq hG B, hu]
    rfl
  ext i
  rw [Pi.zero_apply,← B.coeff u i, cross_comm]
  exact covered_mem hG (hs i) _ (combination_score B.score _) he

omit [IsProbabilityMeasure q] in
theorem range_le : (analysisMap q G F).range ≤ (gram q G).range := by
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,hv⟩ := combination_mem hs u
  change combination G v = _ at hv
  exact ⟨v,funext fun a => by rw [gram_eq hG,hv,cross_comm,analysis_eq hG B]⟩

theorem card_le : Fintype.card I ≤ Module.finrank ℝ (gram q G).range := by
  have hr := Submodule.finrank_mono (range_le hG B hs)
  rwa [LinearMap.finrank_range_of_inj (injective hG B hs), Module.finrank_pi] at hr

end

theorem range_eq : (analysisMap q G F).range = (gram q G).range := by
  refine le_antisymm (range_le hG H.toOrthonormalScores H.generated) ?_
  rintro _ ⟨v,rfl⟩
  refine ⟨fun i => cross q (combination G v) (F i),funext fun a => ?_⟩
  rw [analysis_eq hG H.toOrthonormalScores,gram_eq hG,cross_comm _ (G a),
    cross_congr (H.complete_combination hG v)]
  rfl

/-- The number of independent score directions is read off from the
Gram operator even if observations satisfy exact affine constraints. -/
theorem card_eq : Fintype.card I = Module.finrank ℝ (gram q G).range := by
  rw [← H.range_eq hG,
    LinearMap.finrank_range_of_inj (injective hG H.toOrthonormalScores H.generated),
    Module.finrank_pi]

omit H in
include h₃ in
theorem rank_mono [Fintype J] (hY : ∀ j, Score q (Y j))
    (hsub : ∀ a, G a ∈ (synthesis Y).range) :
    Module.finrank ℝ (gram q G).range ≤ Module.finrank ℝ (gram q Y).range := by
  obtain ⟨I,fi,F,B⟩ := exists_frame hG h₃
  rw [← B.card_eq hG]
  apply card_le hY B.toOrthonormalScores
  intro i
  obtain ⟨u,hu⟩ := B.generated i
  rw [← hu]
  exact combination_mem hsub u

/-- Recover all empirical contrasts simultaneously at all sample sizes. -/
theorem readings {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xs : ℕ → Ω → X}
    (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ a n, reading (G a) n (fun k => Xs k ω) =
      ∑ i, cross q (G a) (F i) * reading (F i) n (fun k => Xs k ω) := by
  have he : ∀ᵐ ω ∂P, ∀ a k, G a (Xs k ω) = projection q F (G a) (Xs k ω) :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun k =>
      (hiid.measurePreserving k).quasiMeasurePreserving.ae (H.expansion hG a)
  filter_upwards [he] with ω h a n
  have heq : reading (G a) n (fun k => Xs k ω) =
      reading (projection q F (G a)) n (fun k => Xs k ω) :=
    congrArg (· / radius n) (Finset.sum_congr rfl fun k (_ : k ∈ Finset.range n) => h a k)
  rw [heq,projection,reading_combination]
  rfl

end ScoreFrame

end Rati.SLT.Phase.Stream.LIL
