/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueCosts
import Rati.Condensation.ParityParallelBlackwell
import Rati.Condensation.IndependentSeed
import Rati.Learning.Tagged

/-!
# Experiments on both bits induced by a public record
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local Parallel TwoReader

open Rati.Learning

variable {U V S T A B : Type} [Fintype U] [Fintype V] [Fintype S] [Fintype T]
  [Fintype A] [Fintype B] (μ : Law U) (ν : Law V)

open Classical in
/-- Fix the two bits and average out the independent masks.
This channel is independent of the choice of prior on the bits. -/
def signal (s : World U V → S) : Channel (Bool × Bool) S ℝ :=
  ⟨fun x => (μ.p.prod ν.p).map fun w => s ((x.1, w.1), (x.2, w.2))⟩

theorem signal_apply (s : World U V → S) (x : Bool × Bool) (z : S) :
    signal μ ν s x z =
      (μ.prod ν).mass (fun w => s ((x.1, w.1), (x.2, w.2))) z := rfl

theorem signal_talk (f : Bool × U → A) (g : A → Bool × V → B) :
    signal μ ν (talk f g) = (experiment μ f).tagged (fun a => experiment ν (g a)) := by
  classical
  ext ⟨x,y⟩ ⟨a,b⟩
  simp only [signal_apply,Channel.tagged_apply,experiment_apply,Law.mass,Law.prod_apply,
    Fintype.sum_prod_type,talk,Prod.mk.injEq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : f (x, i) = a <;> simp [h,Finset.mul_sum,mul_ite]

theorem signal_swap (s : World U V → S) :
    signal ν μ (s ∘ Prod.swap) = ⟨fun x => signal μ ν s x.swap⟩ := by
  ext x z
  simp only [signal_apply,Function.comp_apply,Law.mass,Law.prod_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem signal_comp (s : World U V → S) (d : S → T) [DecidableEq T] :
    signal μ ν (d ∘ s) = (Channel.ofDet d).comp (signal μ ν s) := by
  classical
  ext x z
  simp only [signal_apply,Channel.comp_apply,Channel.ofDet_apply,Law.mass,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := S))]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  simp [eq_comm]

theorem signal_refine {s : World U V → S} {t : World U V → T}
    (h : Function.FactorsThrough t s) :
    (signal μ ν s).BlackwellDominates (signal μ ν t) := by
  classical
  obtain ⟨z,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (((signal μ ν t) (false, false)).sum_eq_one.trans_ne one_ne_zero)
  let r := fun _ : S => z
  exact ⟨Channel.ofDet (Function.extend s t r),
    (signal_comp μ ν s _).symm.trans (congrArg (signal μ ν) (h.extend_comp r))⟩

/-- Every transcript possible at x is still possible at y. -/
def SupportSubset (s : World U V → S) (x y : Bool × Bool) :=
  ∀ w : U × V, ∃ v : U × V,
    s ((x.1, w.1), (x.2, w.2)) = s ((y.1, v.1), (y.2, v.2))

instance (s : World U V → S) [DecidableEq S] (x y : Bool × Bool) :
    Decidable (SupportSubset s x y) := by unfold SupportSubset; infer_instance

variable {μ ν} {s : World U V → S} {t : World U V → T} {x y : Bool × Bool}

theorem supportSubset_iff (μ : Law U) (ν : Law V) :
    SupportSubset s x y ↔ ∀ z, 0 < signal μ ν s x z → 0 < signal μ ν s y z := by
  simp only [signal_apply,Law.mass_pos_iff]
  exact ⟨fun h z ⟨w,e⟩ => by
    obtain ⟨v,d⟩ := h w
    exact ⟨v,d.symm.trans e⟩,
    fun h w => by
      obtain ⟨v,d⟩ := h _ ⟨w,rfl⟩
      exact ⟨v,d.symm⟩⟩

theorem SupportSubset.garble (a : SupportSubset s x y)
    (h : (signal μ ν s).BlackwellDominates (signal μ ν t)) : SupportSubset t x y := by
  rw [supportSubset_iff μ ν] at a ⊢
  obtain ⟨G,e⟩ := h
  intro z
  rw [← e,Channel.comp_apply,Channel.comp_apply]
  intro pos
  obtain ⟨u,m,e⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
  have b := lt_of_le_of_ne (mul_nonneg ((signal μ ν s x).nonneg u)
    ((G u).nonneg z)) (Ne.symm e)
  exact Finset.sum_pos' (fun i _ => mul_nonneg ((signal μ ν s y).nonneg i) ((G i).nonneg z))
    ⟨u,m,mul_pos (a u (pos_of_mul_pos_left b ((G u).nonneg z)))
      (pos_of_mul_pos_right b ((signal μ ν s x).nonneg u))⟩

theorem signal_snd (μ : Law U) (ν : Law V) (g : Bool × V → S) :
    signal μ ν (g ∘ Prod.snd) = ⟨fun x => experiment ν g x.2⟩ := by
  ext x z
  change _ = experiment ν g x.2 z
  simp only [signal_apply,experiment_apply,Function.comp_apply,Law.mass,Law.prod_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : g (x.2, v) = z <;> simp [h,← Finset.sum_mul,ProbDist.sum_eq_one]

theorem compare_swap :
    (signal ν μ (s ∘ Prod.swap)).BlackwellDominates (signal ν μ (t ∘ Prod.swap)) ↔
      (signal μ ν s).BlackwellDominates (signal μ ν t) := by
  rw [signal_swap,signal_swap]
  constructor <;> rintro ⟨G,h⟩ <;> refine ⟨G,?_⟩ <;>
    ext ⟨a,b⟩ z <;> exact congrArg (fun K : Channel (Bool × Bool) T ℝ => K (b, a) z) h

end Rati.Condensation.NoisyParity.Masks.Dialogue
