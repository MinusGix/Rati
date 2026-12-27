/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockLower
import Rati.Condensation.PosteriorBound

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

/-- Preserve two private entropies, weakly increase one further conditional
entropy, and retain selected statistics of the source and the label. -/
theorem reduce_conditionals {Y : Type} (y : E → Y) (push : ν.Push μ p) (q : F → B)
    {J : Type} [Fintype J]
    (cost : J → E → B → ℝ) {L : Type} [Fintype L]
    (size : Fintype.card E + 2 + Fintype.card J ≤ Fintype.card L) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → L) (d : L → B),
      ρ.Push μ r ∧ (∀ i, ρ.given (x i ∘ r) s = ν.given (x i ∘ p) q) ∧
      ν.given (y ∘ p) q ≤ ρ.given (y ∘ r) s ∧
      (∀ a, ρ.posterior r s (s a) = ν.posterior p q (d (s a))) ∧
      ∀ i, ρ.p.expect (fun a => cost i (r a) (d (s a))) =
        ν.p.expect (fun a => cost i (p a) (q a)) := by
  obtain ⟨K,_,w,A,_,σ,u,h,same,split⟩ := ν.decompose q
  let c := fun {T : Type} (a : E → T) k => (σ k).H (fun v => a (p (u ⟨k,v⟩)))
  let f := fun i k => (σ k).p.expect (fun v => cost i (p (u ⟨k,v⟩)) (q (u ⟨k,v⟩)))
  obtain ⟨M,_,τ,e,card,law,keep,le⟩ := w.compound_thin σ (h.comp push)
    (Sum.elim (fun i => c (x i)) f) (fun k => -c y k)
  let G := Σ l, A (e l)
  let ρ := τ.compound (fun l => σ (e l))
  let r := fun z : G => p (u ⟨e z.1,z.2⟩)
  have small : Fintype.card M ≤ Fintype.card L :=
    card.trans (by simpa [add_assoc] using size)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le small
  let s := fun z : G => j z.1
  let b : M → B := fun l => q (u ⟨e l,Classical.choice (σ (e l)).nonempty⟩)
  let d := Function.extend j b (fun _ => q (Classical.choice ν.nonempty))
  have recover (z : G) : d (s z) = q (u ⟨e z.1,z.2⟩) := by
    rw [show d (s z) = b z.1 from j.injective.extend_apply _ _ _]
    exact (same _ _).mpr rfl
  have avg (i : J) : ρ.p.expect (fun a => cost i (r a) (d (s a))) =
      ν.p.expect (fun a => cost i (p a) (q a)) := by
    simp_rw [recover]
    rw [compound_expect,← (w.compound_mixture σ h) (fun a => cost i (p a) (q a))]
    exact keep (.inr i)
  have cond {T : Type} (a : E → T) :
      ρ.given (a ∘ r) s = τ.p.expect (c a ∘ e) := by
    rw [ρ.given_congr _ (t := Sigma.fst) (fun _ _ => j.injective.eq_iff)]
    exact τ.compound_given (fun l => σ (e l)) (a ∘ r)
  have priv (i : Bool) : ρ.given (x i ∘ r) s = ν.given (x i ∘ p) q :=
    (cond _).trans ((keep (.inl i)).trans (split (x i ∘ p)).symm)
  have joint : ν.given (y ∘ p) q ≤ ρ.given (y ∘ r) s := by
    rw [split,cond]
    simpa [ProbDist.expect,c,Finset.sum_neg_distrib] using le
  have post (a : G) : ρ.posterior r s (s a) = ν.posterior p q (d (s a)) := by
    have tag (v w : G) : s v = s w ↔ v.1 = w.1 := j.injective.eq_iff
    rw [recover]
    exact (τ.posterior_compound (fun l => σ (e l)) ρ r s ρ.push_id tag a).trans
      (w.posterior_compound σ ν p q h same ⟨e a.1,a.2⟩).symm
  exact ⟨G,inferInstance,ρ,r,s,d,law,priv,joint,post,avg⟩

/-- Include a finite family of statistics in the sparsification.
Each surviving symbol has the same posterior on the source
as the original symbol to which it maps. -/
theorem reduce_auxiliary_posteriors (push : ν.Push μ p) (q : F → B) {J : Type} [Fintype J]
    (cost : J → E → B → ℝ) {L : Type} [Fintype L]
    (size : Fintype.card E + 2 + Fintype.card J ≤ Fintype.card L) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → L) (d : L → B),
      ρ.Push μ r ∧ tension ρ (fun i => x i ∘ r) s ≤ tension ν (fun i => x i ∘ p) q ∧
      (∀ a, ρ.posterior r s (s a) = ν.posterior p q (d (s a))) ∧
      ∀ i, ρ.p.expect (fun a => cost i (r a) (d (s a))) =
        ν.p.expect (fun a => cost i (p a) (q a)) := by
  obtain ⟨G,i,ρ,r,s,d,law,priv,joint,post,avg⟩ :=
    reduce_conditionals x (reports x) push q cost size
  refine ⟨G,i,ρ,r,s,d,law,?_,post,avg⟩
  rw [tension_rates,tension_rates]
  have jr : ρ.H (reports (fun i => x i ∘ r)) = μ.H (reports x) := law.H (reports x)
  have jp : ν.H (reports (fun i => x i ∘ p)) = μ.H (reports x) := push.H (reports x)
  have common : commonRate ρ (fun i => x i ∘ r) s ≤ commonRate ν (fun i => x i ∘ p) q := by
    rw [commonRate,commonRate,jr,jp]
    exact sub_le_sub_left joint _
  rw [priv,priv,jr,jp,show ρ.H (x false ∘ r) = _ from law.H (x false),
    show ρ.H (x true ∘ r) = _ from law.H (x true),push.H,push.H]
  exact max_le_max (max_le_max (by gcongr) (by gcongr)) (by gcongr)

/-- Include a finite family of statistics in the sparsification.
Every new symbol can be read as one of the old ones. -/
theorem reduce_auxiliary_costs (push : ν.Push μ p) (q : F → B) {J : Type} [Fintype J]
    (cost : J → E → B → ℝ) {L : Type} [Fintype L]
    (size : Fintype.card E + 2 + Fintype.card J ≤ Fintype.card L) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → L) (d : L → B),
      ρ.Push μ r ∧ tension ρ (fun i => x i ∘ r) s ≤ tension ν (fun i => x i ∘ p) q ∧
      ∀ i, ρ.p.expect (fun a => cost i (r a) (d (s a))) =
        ν.p.expect (fun a => cost i (p a) (q a)) := by
  obtain ⟨G,i,ρ,r,s,d,h,b,_,f⟩ := reduce_auxiliary_posteriors x push q cost size
  exact ⟨G,i,ρ,r,s,d,h,b,f⟩

/-- Retain the two conditional entropies and increase the joint one
weakly. This improves all three coordinates by the same amount. -/
theorem reduce_auxiliary (push : ν.Push μ p) (q : F → B) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → Labels E),
      ρ.Push μ r ∧ tension ρ (fun i => x i ∘ r) s ≤ tension ν (fun i => x i ∘ p) q := by
  obtain ⟨G,_,ρ,r,s,_,law,le,_⟩ := reduce_auxiliary_costs x push q
    (fun (_ : Empty) _ _ => 0) (L := Labels E) (by simp [Labels])
  exact ⟨G,inferInstance,ρ,r,s,law,le⟩

variable (μ) {L : Type} [Fintype L]

/-- Use the common information rate for a chosen state variable.
Taking the pair of reports gives tension. Taking the entire state
also accounts for what both reports forget. -/
def tableRates {Y : Type} (y : E → Y) (w : E × L → ℝ) : ℝ :=
  let cond := fun {T : Type} (f : E → T) =>
    Weighted.entropy w (fun z => (f z.1,z.2)) - Weighted.entropy w Prod.snd
  let common := μ.H y - cond y
  max (max (cond (x false) + common - μ.H (x false))
      (cond (x true) + common - μ.H (x true)))
    (cond (x false) + cond (x true) + common - μ.H (reports x))

theorem continuous_tableRates {Y : Type} (y : E → Y) :
    Continuous (tableRates (L := L) μ x y) := by
  unfold tableRates
  have c {T : Type} (f : E → T) := (Weighted.continuous_entropy
    (fun z : E × L => (f z.1,z.2))).sub (Weighted.continuous_entropy Prod.snd)
  have j := continuous_const (y := μ.H y) |>.sub (c y)
  exact (((c (x false)).add j |>.sub continuous_const).max
    ((c (x true)).add j |>.sub continuous_const)).max
    ((((c (x false)).add (c (x true))).add j).sub continuous_const)

def tableTension (w : E × L → ℝ) := tableRates μ x (reports x) w

theorem continuous_table : Continuous (tableTension (L := L) μ x) :=
  continuous_tableRates μ x (reports x)

variable {μ}

theorem table_eq {w : E × L → ℝ} {e : F → E × L}
    (h : ν.Push μ (Prod.fst ∘ e)) (m : ∀ i, ν.mass e i = w i) :
    tableTension μ x w =
      tension ν (fun i => x i ∘ (Prod.fst ∘ e)) (Prod.snd ∘ e) := by
  have j : ν.H (reports (fun i => x i ∘ (Prod.fst ∘ e))) = μ.H (reports x) := h.H (reports x)
  rw [tension_rates,commonRate,j,h.H,h.H]
  simp only [tableTension,tableRates,Weighted.entropy_eq m,given]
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
    (continuous_table (L := Labels E) μ x).continuousOn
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
