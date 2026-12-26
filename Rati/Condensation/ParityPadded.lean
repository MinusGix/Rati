/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityThreshold

/-!
# Four-by-four tables including zero weights

Embed each axis into four positions and extend the labeling arbitrarily.
Conversely, remove the zero positions to recover positive laws. Writing
entropy as a sum over the output alphabet makes the score continuous
even when some positions disappear.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Padded
open Real Set

abbrev Position := Fin 4
abbrev Bits := Position → Bool
abbrev Weights := Position → ℝ
abbrev Grid := Position × Position
abbrev Labels := Grid → Fin 16

/-- Actual marginal probabilities. The checker uses twice these weights. -/
def allowed (b : Bits) : Set Weights :=
  Icc 0 (fun _ => 1) ∩ ⋂ d : Bool, {x | (∑ i, if b i = d then x i else 0) = 1/2}

theorem compact (b : Bits) : IsCompact (allowed b) := by
  refine isCompact_Icc.inter_right (isClosed_iInter fun d => isClosed_eq ?_ continuous_const)
  apply continuous_finsetSum
  intro i _
  split <;> fun_prop

variable {I J : Type} [Fintype I] [Fintype J]

structure Represents (x : Axis I) (b : Bits) (w : Weights) (e : I ↪ Position) : Prop where
  bit : ∀ i, b (e i) = x.bit i
  mass : ∀ i, x.marginal.mass e i = w i

theorem pad (x : Axis I) (small : Fintype.card I ≤ 4) :
    ∃ (b : Bits) (w : Weights) (e : I ↪ Position), w ∈ allowed b ∧ Represents x b w e := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card Position by simpa [Position])
  let b := Function.extend e x.bit (fun _ => false)
  have bit (i : I) : b (e i) = x.bit i := e.injective.extend_apply _ _ _
  refine ⟨b,x.marginal.mass e,e,⟨⟨x.marginal.mass_nonneg e,?_⟩,?_⟩,⟨bit,fun _ => rfl⟩⟩
  · intro i
    change x.marginal.mass e i ≤ 1
    rw [← x.marginal.p.sum_eq_one]
    exact Finset.sum_le_sum fun j _ => by split <;> simp [x.marginal.p.nonneg]
  · apply mem_iInter.mpr
    intro d
    have h := x.marginal.group_on e Finset.univ (fun _ => Finset.mem_univ _)
      (fun i => if b i = d then 1 else 0)
    rw [← x.fair d]
    simp only [mul_ite, mul_one, mul_zero, bit] at h
    refine h.trans (Finset.sum_congr rfl ?_)
    intro i _
    cases x.bit i <;> cases d <;> simp

theorem restrict {b : Bits} {w : Weights} (ok : w ∈ allowed b) :
    ∃ (I : Type) (_ : Fintype I) (x : Axis I) (e : I ↪ Position),
      Fintype.card I ≤ 4 ∧ Represents x b w e := by
  classical
  let A := {i // 0 < w i}
  let e : A ↪ Position := Function.Embedding.subtype _
  have fair (d : Bool) := mem_iInter.mp ok.2 d
  have sum : ∑ i, w i = 1 := by
    have split : ∑ i, w i = (∑ i, if b i = true then w i else 0) +
        ∑ i, if b i = false then w i else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases b i <;> simp
    rw [split, fair true, fair false]
    norm_num
  have keep (f : Position → ℝ) (zero : ∀ i, w i = 0 → f i = 0) :
      ∑ i : A, f (e i) = ∑ i, f i := by
    change (∑ i : {i // 0 < w i}, f i.val) = ∑ i, f i
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => 0 < w i) (fun _ => by simp) f,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases (show 0 ≤ w i from ok.1.1 i).eq_or_lt with h | h
    · simp [← h, zero i h.symm]
    · simp [h]
  let μ : Law A := {
    p := {
      prob := fun i => w (e i)
      nonneg := fun i => i.property.le
      sum_eq_one := (keep w fun _ h => h).trans sum }
    pos := fun i => i.property }
  have eq (d : Bool) : μ.mass (b ∘ e) d = 1/2 := by
    simpa [μ, Law.mass] using (keep (fun i => if b i = d then w i else 0)
      (by intro i hi; simp [hi])).trans (fair d)
  refine ⟨A,inferInstance,⟨μ,b ∘ e,eq⟩,e,?_,fun _ => rfl,?_⟩
  · simpa [Position] using Fintype.card_le_of_injective e e.injective
  · intro i
    have h := keep (fun j => if j = i then w j else 0) (by
      intro j hj
      simp [hj])
    simpa [Law.mass, μ] using h

variable (n : Noise) (b c : Bits)

def prob (x : Weights × Weights) (w : Grid) :=
  x.1 w.1 * x.2 w.2 * (4 * cell n (b w.1) (c w.2))

def H {S : Type} [Fintype S] [DecidableEq S] (f : Grid → S) (x : Weights × Weights) :=
  ∑ z, negMulLog (∑ w, if f w = z then prob n b c x w else 0)

def cost (s : Labels) (x : Weights × Weights) :=
  let a := H n b c (fun w => (s w,w.1)) x - H n b c Prod.fst x
  let d := H n b c (fun w => (s w,w.2)) x - H n b c Prod.snd x
  max (max a d) (log 2 - binEntropy n.p + a + d - H n b c s x)

theorem continuous_H {S : Type} [Fintype S] [DecidableEq S] (f : Grid → S) :
    Continuous (H n b c f) := by
  apply continuous_finsetSum
  intro z _
  apply continuous_negMulLog.comp
  apply continuous_finsetSum
  intro w _
  unfold prob
  split <;> fun_prop

theorem continuous_cost (s : Labels) : Continuous (cost n b c s) := by
  have a := (continuous_H n b c (fun w => (s w,w.1))).sub (continuous_H n b c Prod.fst)
  have d := (continuous_H n b c (fun w => (s w,w.2))).sub (continuous_H n b c Prod.snd)
  exact (a.max d).max (((continuous_const.add a).add d).sub (continuous_H n b c s))

section
variable {b c : Bits} {x : Axis I} {y : Axis J} {u v : Weights}
    {e : I ↪ Position} {f : J ↪ Position}
    (l : Represents x b u e) (r : Represents y c v f)

include l r

theorem prob_eq (w : Grid) :
    prob n b c (u,v) w = (Axis.table n x y).mass (Prod.map e f) w := by
  rcases w with ⟨a,d⟩
  dsimp only [prob]
  rw [← l.mass, ← r.mass, Law.mass, Law.mass, Law.mass, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : e i = a
  · subst a
    by_cases k : f j = d
    · subst d
      simp [Axis.table_apply, l.bit, r.bit]
    · simp [k]
  · simp [h]

theorem mass_eq {S : Type} [DecidableEq S] (s : Grid → S) (z : S) :
    (∑ w, if s w = z then prob n b c (u,v) w else 0) =
      (Axis.table n x y).mass (s ∘ Prod.map e f) z := by
  let μ := Axis.table n x y
  simp_rw [prob_eq n l r]
  have h := μ.group_on (Prod.map e f) Finset.univ (fun _ => Finset.mem_univ _)
    (fun w => if s w = z then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  refine h.trans (Finset.sum_congr rfl ?_)
  intro i _
  by_cases eq : s (Prod.map e f i) = z <;> simp [eq, μ]

theorem H_eq {S : Type} [Fintype S] [DecidableEq S] (s : Grid → S) :
    H n b c s (u,v) = (Axis.table n x y).H (s ∘ Prod.map e f) := by
  let μ := Axis.table n x y
  unfold H Law.H
  simp_rw [mass_eq n l r]
  rw [← μ.group_on (s ∘ Prod.map e f) Finset.univ (fun _ => Finset.mem_univ _)
    (fun z => -log (μ.mass (s ∘ Prod.map e f) z))]
  simp [negMulLog, μ]

theorem cost_eq (s : Labels) :
    cost n b c s (u,v) = Axis.cost n x y (s ∘ Prod.map e f) := by
  let μ := Axis.table n x y
  have a : H n b c (fun w => (s w,w.1)) (u,v) - H n b c Prod.fst (u,v) =
      μ.given (s ∘ Prod.map e f) Prod.fst := by
    rw [H_eq n l r, H_eq n l r, Law.given]
    exact congrArg₂ (· - ·) (μ.H_congr (by simp)) (μ.H_congr (by simp))
  have d : H n b c (fun w => (s w,w.2)) (u,v) - H n b c Prod.snd (u,v) =
      μ.given (s ∘ Prod.map e f) Prod.snd := by
    rw [H_eq n l r, H_eq n l r, Law.given]
    exact congrArg₂ (· - ·) (μ.H_congr (by simp)) (μ.H_congr (by simp))
  dsimp only [cost, Axis.cost]
  rw [a,d,H_eq n l r]

end

/-- A finite union of continuous images of products of compact simplices. -/
def scores : Set ℝ :=
  ⋃ b : Bits, ⋃ c : Bits, ⋃ s : Labels, cost n b c s '' (allowed b ×ˢ allowed c)

theorem compact_scores : IsCompact (scores n) :=
  isCompact_iUnion fun b => isCompact_iUnion fun c => isCompact_iUnion fun s =>
    ((compact b).prod (compact c)).image (continuous_cost n b c s)

theorem mem_scores {w : ℝ} : w ∈ scores n ↔
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : Axis I) (y : Axis J)
      (s : I × J → Fin 16), Fintype.card I ≤ 4 ∧ Fintype.card J ≤ 4 ∧ Axis.cost n x y s = w := by
  simp only [scores, mem_iUnion, mem_image]
  constructor
  · rintro ⟨b,c,s,⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨I,_,x,e,hi,l⟩ := restrict hu
    obtain ⟨J,_,y,f,hj,r⟩ := restrict hv
    exact ⟨I,J,inferInstance,inferInstance,x,y,_,hi,hj,(cost_eq n l r s).symm⟩
  · rintro ⟨I,J,_,_,x,y,s,hi,hj,rfl⟩
    obtain ⟨b,u,e,hu,l⟩ := pad x hi
    obtain ⟨c,v,f,hv,r⟩ := pad y hj
    let t := Function.extend (Prod.map e f) s (fun _ => 0)
    have same : t ∘ Prod.map e f = s :=
      funext fun i => (e.injective.prodMap f.injective).extend_apply s (fun _ => 0) i
    exact ⟨b,c,t,(u,v),⟨hu,hv⟩,by rw [cost_eq n l r, same]⟩

/-- Equivalent form of the four-report bound with fixed index types and no
positivity convention. Unused positions and labels have zero probability. -/
theorem four_iff : FourReportBound ↔
    ∀ (n : Noise), 0.11 ≤ n.p → n.p ≤ Priority.star.p →
      ∀ (b c : Bits) (u v : Weights) (s : Labels), u ∈ allowed b → v ∈ allowed c →
        ∀ z, 1 - (∑ w, if s w = z then prob n b c (u,v) w else 0) < 0.356 →
          binEntropy n.p / 2 ≤ cost n b c s (u,v) := by
  constructor
  · intro bound n lo hi b c u v s hu hv z rare
    obtain ⟨I,_,x,e,hi',l⟩ := restrict hu
    obtain ⟨J,_,y,f,hj,r⟩ := restrict hv
    rw [cost_eq n l r]
    rw [mass_eq n l r] at rare
    exact bound n lo hi x y _ hi' hj ⟨z,rare⟩
  · rintro bound n lo hi I J _ _ x y s hi' hj ⟨z,rare⟩
    obtain ⟨b,u,e,hu,l⟩ := pad x hi'
    obtain ⟨c,v,f,hv,r⟩ := pad y hj
    let t := Function.extend (Prod.map e f) s (fun _ => 0)
    have same : t ∘ Prod.map e f = s :=
      funext fun i => (e.injective.prodMap f.injective).extend_apply s (fun _ => 0) i
    have le := bound n lo hi b c u v t hu hv z
    rwa [mass_eq n l r, cost_eq n l r, same, imp_iff_right rare] at le

end Rati.Condensation.NoisyParity.Masks.Padded
