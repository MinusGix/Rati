/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockLower
import Rati.Condensation.MixtureEntropy

/-!
# A finite minimum for the regularized two-reader value

It suffices to optimize a fixed-size joint probability table. First
sparsify a mixture of posterior laws. Then allow zero entries to take
a minimum and restrict the winning table to its positive support.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E F B X : Type} [Fintype E] [Fintype F]
    (μ : Law E) (x : Bool → E → X)

theorem tension_rates (q : E → B) :
    tension μ x q = max
      (max (μ.given (x false) q + commonRate μ x q - μ.H (x false))
           (μ.given (x true) q + commonRate μ x q - μ.H (x true)))
      (μ.given (x false) q + μ.given (x true) q + commonRate μ x q - μ.H (reports x)) := by
  apply le_antisymm
  · rw [tension_le_iff,← and_assoc,← max_le_iff,← max_le_iff]
  · rw [max_le_iff,max_le_iff,and_assoc]
    exact (tension_le_iff μ x q).mp le_rfl

/-- At most two more auxiliary symbols than source atoms. -/
abbrev Labels (E : Type) [Fintype E] := Fin (Fintype.card E + 2)

variable {μ} {ν : Law F} {p : F → E}

/-- Retain the two conditional entropies and increase the joint one
weakly. This improves all three coordinates by the same amount. -/
theorem reduce_auxiliary (push : ν.Push μ p) (q : F → B) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → Labels E),
      ρ.Push μ r ∧ tension ρ (fun i => x i ∘ r) s ≤ tension ν (fun i => x i ∘ p) q := by
  obtain ⟨K,_,w,A,_,σ,u,h,_,split⟩ := ν.decompose q
  let c := fun {T : Type} (a : E → T) k => (σ k).H (fun v => a (p (u ⟨k,v⟩)))
  obtain ⟨L,_,τ,e,card,law,keep,le⟩ := w.compound_thin σ (h.comp push)
    (fun i => c (x i)) (fun k => -c (reports x) k)
  let G := Σ l, A (e l)
  let ρ := τ.compound (fun l => σ (e l))
  let r := fun z : G => p (u ⟨e z.1,z.2⟩)
  have small : Fintype.card L ≤ Fintype.card (Labels E) := by simpa [Labels] using card
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le small
  let s := fun z : G => j z.1
  have cond {T : Type} (a : E → T) :
      ρ.given (a ∘ r) s = τ.p.expect (c a ∘ e) := by
    rw [ρ.given_congr _ (t := Sigma.fst) (fun _ _ => j.injective.eq_iff)]
    exact τ.compound_given (fun l => σ (e l)) (a ∘ r)
  have priv (i : Bool) : ρ.given (x i ∘ r) s = ν.given (x i ∘ p) q :=
    (cond _).trans ((keep i).trans (split (x i ∘ p)).symm)
  have joint : ν.given (reports x ∘ p) q ≤ ρ.given (reports x ∘ r) s := by
    rw [split,cond]
    simpa [ProbDist.expect,c,Finset.sum_neg_distrib] using le
  refine ⟨G,inferInstance,ρ,r,s,law,?_⟩
  rw [tension_rates,tension_rates]
  have jr : ρ.H (reports (fun i => x i ∘ r)) = μ.H (reports x) := law.H (reports x)
  have jp : ν.H (reports (fun i => x i ∘ p)) = μ.H (reports x) := push.H (reports x)
  have common : commonRate ρ (fun i => x i ∘ r) s ≤ commonRate ν (fun i => x i ∘ p) q := by
    rw [commonRate,commonRate,jr,jp]
    exact sub_le_sub_left joint _
  rw [priv,priv,jr,jp,show ρ.H (x false ∘ r) = _ from law.H (x false),
    show ρ.H (x true ∘ r) = _ from law.H (x true),push.H,push.H]
  exact max_le_max (max_le_max (by gcongr) (by gcongr)) (by gcongr)

variable (μ)

private def tableTension (w : E × Labels E → ℝ) : ℝ :=
  let cond := fun {T : Type} (f : E → T) =>
    Weighted.entropy w (fun z => (f z.1,z.2)) - Weighted.entropy w Prod.snd
  let common := μ.H (reports x) - cond (reports x)
  max (max (cond (x false) + common - μ.H (x false))
      (cond (x true) + common - μ.H (x true)))
    (cond (x false) + cond (x true) + common - μ.H (reports x))

private theorem continuous_table : Continuous (tableTension μ x) := by
  unfold tableTension
  have c {T : Type} (f : E → T) := (Weighted.continuous_entropy
    (fun z : E × Labels E => (f z.1,z.2))).sub (Weighted.continuous_entropy Prod.snd)
  have j := continuous_const (y := μ.H (reports x)) |>.sub (c (reports x))
  exact (((c (x false)).add j |>.sub continuous_const).max
    ((c (x true)).add j |>.sub continuous_const)).max
    ((((c (x false)).add (c (x true))).add j).sub continuous_const)

variable {μ}

private theorem table_eq {w : E × Labels E → ℝ} {e : F → E × Labels E}
    (h : ν.Push μ (Prod.fst ∘ e)) (m : ∀ i, ν.mass e i = w i) :
    tableTension μ x w =
      tension ν (fun i => x i ∘ (Prod.fst ∘ e)) (Prod.snd ∘ e) := by
  have j : ν.H (reports (fun i => x i ∘ (Prod.fst ∘ e))) = μ.H (reports x) := h.H (reports x)
  rw [tension_rates,commonRate,j,h.H,h.H]
  simp only [tableTension,Weighted.entropy_eq m,given]
  rfl

/-- The infimum is attained. The bounds refer to source atoms and
are independent of the output alphabets of the two reports. -/
theorem singleRate_attained (μ : Law E) :
    ∃ (F : Type) (_ : Fintype F) (ν : Law F) (p : F → E) (q : F → Labels E),
      Fintype.card F ≤ Fintype.card E * (Fintype.card E + 2) ∧ ν.Push μ p ∧
      tension ν (fun i => x i ∘ p) q = singleRate μ x := by
  let «π» : E × Labels E → E := Prod.fst
  have ne : (Weighted.allowed μ «π»).Nonempty :=
    ⟨_,Weighted.pad (e := fun a => (a,0)) («π» := «π») μ.push_id⟩
  obtain ⟨w,hw,min⟩ := (Weighted.compact μ «π»).exists_isMinOn ne
    (continuous_table μ x).continuousOn
  obtain ⟨F,_,ν,e,card,law,m⟩ := Weighted.restrict hw
  refine ⟨F,inferInstance,ν,«π» ∘ e,Prod.snd ∘ e,by simpa [Labels] using card,law,
    le_antisymm ?_ (singleRate_le x law _)⟩
  rw [← table_eq x law m]
  apply le_csInf (values_nonempty μ x)
  rintro _ ⟨D,_,ρ,p,B,q,h,rfl⟩
  obtain ⟨G,_,τ,r,s,k,le⟩ := reduce_auxiliary x h q
  let m' := fun a => (r a,s a)
  have push : τ.Push μ («π» ∘ m') := k
  have l := min (Weighted.pad push)
  exact (l.trans_eq (table_eq x push (fun _ => rfl))).trans le

end Rati.Condensation.TwoReader
