/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCheapFlags
import Rati.Condensation.RefinementEvent

/-!
# Large atoms force a constant shared record

A deterministic table obtained by revealing the independent seed can
only have flagged rows if the right mask has no small atoms. The cost
of hiding the seed then forces a small atom in the original left mask.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader RareEvent

variable {n : Noise} {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V} {s : E → S}

/-- Every mask atom exceeds the sufficient size for a one-sided
disclosure by a small relative margin. -/
def Coarse (n : Noise) (μ : Law U) : Prop :=
  ∀ i, 2 * scale n ≤ (1 - 96 * information n) * μ.p i

theorem info_regime (weak : corr n ≤ 1 / 32) :
    2 * information n < binEntropy n.p := by
  have h := info_small weak
  unfold information at *
  linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

private theorem common (weak : corr n ≤ 1 / 32) (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ information n) :
    ∃ z, 1 - ρ.mass s z ≤ 2 * information n := by
  have ne : Nonempty E := by by_contra! empty; simpa using ρ.p.sum_eq_one
  obtain ⟨w,_,minim⟩ := Finset.univ.exists_min_image (fun e => -log (ρ.mass s (s e)))
    Finset.univ_nonempty
  refine ⟨s w,?_⟩
  by_contra! gt
  rw [objective,max_le_iff,max_le_iff] at cheap
  obtain ⟨e,h⟩ := common_label_of_le push s
    (min_le_left (binEntropy n.p) (-log (ρ.mass s (s w))))
    (lt_min (by linarith only [info_regime weak,cheap.1.1,cheap.1.2])
      (by linarith only [gt,cheap.1.1,cheap.1.2,log_le_sub_one_of_pos (ρ.mass_pos s w)]))
  exact (minim e (Finset.mem_univ _)).not_gt (h.trans_le (min_le_right _ _))

private theorem complement (ρ : Law E) (s : E → S) (z : S) {X : Type} (x : E → X) (u : X) :
    ρ.mass x u - ρ.mass (fun t => (s t,x t)) (z,u) ≤ 1 - ρ.mass s z := by
  classical
  rw [← ρ.p.sum_eq_one]
  simp only [Law.mass,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  by_cases h : s t = z <;> by_cases e : x t = u <;> simp [h,e,ρ.p.nonneg]

private theorem constant_of_mass (ρ : Law E) (s : E → S) (z : S)
    (full : 1 ≤ ρ.mass s z) : ∀ t, s t = z := by
  intro t
  by_contra ne
  have a : ρ.mass s z < ∑ i, ρ.p i := by
    refine Finset.sum_lt_sum (fun w _ => ?_) ⟨t,Finset.mem_univ t,?_⟩
    · split <;> simp [ρ.p.nonneg]
    simp [ne,ρ.pos]
  exact a.not_ge (ρ.p.sum_eq_one.trans_le full)

/-- For a nonconstant shared record at the silence budget there is a
label whose complement has positive, small mass on the original extension. -/
theorem dominant_of_nonconstant (weak : corr n ≤ 1 / 32) (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ information n)
    (vary : ¬ ∃ z, ∀ w, s w = z) :
    ∃ z, 1 - ρ.mass s z ∈ Ioc (0 : ℝ) (2 * information n) := by
  obtain ⟨z,hz⟩ := common weak push cheap
  exact ⟨z,sub_pos.mpr (lt_of_not_ge fun full =>
    vary ⟨z,constant_of_mass ρ s z full⟩),hz⟩

variable {I J : Type} [Fintype I] [Fintype J] {x : Axis I} {y : Axis J}
    {gap : ℝ} {t : I × J → S} {z : S}

private theorem no_columns {t' : I × (Bool × V) → S} (right : Coarse n ν)
    (h : (away n x (Axis.ofMask ν) t' z).Affordable gap) :
    (away n x (Axis.ofMask ν) t' z).swap.size = 0 := by
  let D := away n x (Axis.ofMask ν) t' z
  have low : 0 < 1 - 88 * information n := by linarith only [info_small h.weak]
  have off (j : Bool × V) : D.swap.majority j = 0 := by
    rcases D.swap.majority_binary j with zero|one
    · exact zero
    have a : D.swap.x.marginal.p j ≤ D.swap.size := by
      have u := Finset.single_le_sum
        (f := fun i => D.swap.x.marginal.p i * D.swap.majority i)
        (fun i _ => mul_nonneg (D.swap.x.marginal.p.nonneg i) (D.swap.majority_mem i).1)
        (Finset.mem_univ j)
      rwa [one,mul_one] at u
    have b : D.swap.x.marginal.p j = ν.p j.2 / 2 := by
      change (Axis.ofMask ν).marginal.p j = _
      rw [← Axis.snd n (Axis.ofMask ν) (Axis.ofMask ν) j,
        ← right_mass n ν ν j,← (Axis.ofMask_push n ν ν).mass]
      rfl
    rw [b] at a
    have le := (mul_le_mul_of_nonneg_left (a.trans (le_max_right D.size D.swap.size))
      low.le).trans h.size_cap
    linarith only [right j.2,le,mul_pos (info_pos n) (ν.pos j.2)]
  change D.swap.x.marginal.p.expect D.swap.majority = _
  rw [show D.swap.majority = fun _ => 0 from funext off,ProbDist.expect_const]

open Classical in
private theorem silent_error (n : Noise) (x : Axis I) (y : Axis J)
    (t : I × J → S) (z : S) :
    let D := away n x y t z
    D.P.expect (fun w => if t w = z then D.majority w.1 else 0) ≤ D.error := by
  let D := away n x y t z
  apply ProbDist.expect_mono
  intro w
  by_cases same : t w = z
  · have e : D.d w = 0 := by simp [D,away,same]
    change (if t w = z then D.majority w.1 else 0) ≤ |D.d w - D.union w|
    rw [ite_eq_left same,e,zero_sub,abs_neg]
    rcases D.majority_binary w.1 with a|a <;>
      rcases D.swap.majority_binary w.2 with b|b <;> simp [RareEvent.union,a,b]
  exact (ite_eq_right same).trans_le (abs_nonneg _)

private theorem silent_floor (left : Coarse n μ) (weak : corr n ≤ 1 / 32)
    (push : ρ.Push (law n μ ν) proj)
    (bound : (1 - 61 * information n) * (1 - ρ.mass s z) ≤ scale n) (a : E) :
    let u := obs false ∘ proj
    35 * information n * ρ.mass u (u a) ≤ ρ.mass (fun t => (s t,u t)) (z,u a) := by
  let u := obs false ∘ proj
  have b : ρ.mass u (u a) = μ.p (proj a).1.2 / 2 := by
    rw [push.mass (obs false) (u a),← left_mass n μ ν (proj a).1]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : w.1 = (proj a).1 <;> simp [u,obs,h]
  have le : 1 - ρ.mass s z ≤ (1 - 35 * information n) * ρ.mass u (u a) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 - 61 * information n by
      linarith only [info_small weak])
    rw [b]
    linarith only [bound,left (proj a).1.2,
      mul_nonneg (sq_nonneg (information n)) (μ.p.nonneg (proj a).1.2)]
  dsimp only
  linarith only [le,complement ρ s z u (u a)]

private theorem of_reveal [Finite S] (weak : corr n ≤ 1 / 32)
    (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ information n)
    (small : 1 - ρ.mass s z ≤ 2 * information n)
    {e : I × J → E} (lift : (Axis.table n x y).Push ρ e)
    (reads : Function.FactorsThrough ((obs false ∘ proj) ∘ e) Prod.fst)
    (second : Function.FactorsThrough ((obs true ∘ proj) ∘ e) Prod.snd) :
    (away n x y (s ∘ e) z).Affordable
      (ρ.given s (obs false ∘ proj) - (Axis.table n x y).given (s ∘ e) Prod.fst) := by
  have a := lift.refine_given s reads
  have b := lift.refine_given s second
  rw [objective,info_reports push,max_le_iff,max_le_iff] at cheap
  refine ⟨weak,?_,(singleton_le _ _ _ _ _).trans (a.trans cheap.1.1),
    (swap_singleton_le _ _ _ _ _).trans (b.trans cheap.1.2),sub_nonneg.mpr a,?_⟩
  · rw [away_mass,lift.mass]
    exact small
  have l := retained_le_joint n x y (s ∘ e) z
  dsimp only at l
  rw [lift.H] at l
  unfold information at *
  linarith only [l,b,cheap.2]

private theorem coarse_finite [Finite S] (weak : corr n ≤ 1 / 32)
    (left : Coarse n μ) (right : Coarse n ν)
    (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ information n) :
    ∃ z, ∀ a, s a = z := by
  classical
  obtain ⟨z,small⟩ := common weak push cheap
  obtain ⟨I,_,x,e,lift,reads,second,_⟩ := Axis.reveal push s
  let τ := Axis.table n x (Axis.ofMask ν)
  let D := away n x (Axis.ofMask ν) (s ∘ e) z
  let u := (obs false ∘ proj) ∘ e
  let Δ := ρ.given s (obs false ∘ proj) - τ.given (s ∘ e) Prod.fst
  have h : D.Affordable Δ := of_reveal weak push cheap small lift reads (by
    intro w v eq
    simp only [Function.comp_apply, obs, ↓reduceIte, second,eq])
  have off := no_columns right h
  obtain ⟨budget,m⟩ := h.one_side off
  have mass : D.mass = 1 - ρ.mass s z := (away_mass n x _ _ z).trans (by rw [lift.mass])
  have floor (a) : 35 * information n * τ.mass u (u a) ≤
      τ.mass (fun t => ((s ∘ e) t,u t)) (z,u a) := by
    have base := lift.comp push
    exact silent_floor (s := s ∘ e) (z := z) left weak base
      (by rw [lift.mass,← mass]; exact m) a
  have r := τ.refinement_event (s ∘ e) z reads (Axis.fst n x (Axis.ofMask ν)).surjective
    D.majority D.majority_binary floor
  have prob : τ.p.expect (D.majority ∘ Prod.fst) = D.size := D.mean_fst D.majority
  rw [prob,lift.given] at r
  have cost : 35 * information n / 2 * D.size ≤ Δ + D.error :=
    r.trans (add_le_add le_rfl (silent_error n x (Axis.ofMask ν) (s ∘ e) z))
  have zero : D.size ≤ 0 := by
    apply le_of_mul_le_mul_left _ (info_pos n)
    linarith only [cost,budget]
  refine ⟨z,constant_of_mass ρ s z ?_⟩
  linarith only [mass,D.mass_le,off,zero,h.nonneg,budget,
    mul_nonpos_of_nonneg_of_nonpos (info_pos n).le zero]

/-- With only large atoms, no nonconstant record can even tie silence.
All finite extensions and arbitrary shared alphabets are allowed. -/
theorem Coarse.constant (left : Coarse n μ) (right : Coarse n ν)
    (weak : corr n ≤ 1 / 32) (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ information n) :
    ∃ z, ∀ a, s a = z := by
  let t := Set.rangeFactorization s
  have same (a b : E) : s a = s b ↔ t a = t b := by simp [t,Set.rangeFactorization]
  have c {X : Type} (f : E → X) : ρ.given s f = ρ.given t f :=
    congrArg (· - ρ.H f) (ρ.H_congr (by simp [same]))
  rw [objective,c,c,ρ.H_congr same] at cheap
  obtain ⟨z,h⟩ := coarse_finite weak left right push (s := t) cheap
  exact ⟨z.val,fun a => congrArg Subtype.val (h a)⟩

end Rati.Condensation.NoisyParity.Masks.Weak
