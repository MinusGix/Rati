/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SeedMinimum

/-!
# One compact search for all input probabilities

Choose a deterministic code and the weights of an independent
hidden seed. Only the loss depends on the input probabilities.
The finite list of codes and the seed simplex stay fixed.
-/

noncomputable section
namespace Rati.Condensation
open Set

variable {I E F U K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype F]
  [Fintype U] [Fintype K] {X : I → Type}

omit [Fintype E] [Fintype K] in
/-- Product weights remain products after naming positions separately. -/
theorem Law.prod_mass (μ : Law F) (κ : Law U) (e : F → E) (j : U → K) (z : E × K) :
    (μ.prod κ).mass (Prod.map e j) z = μ.mass e z.1 * κ.mass j z.2 := by
  classical
  rcases z with ⟨x,y⟩
  rw [mass,Fintype.sum_prod_type,mass,mass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases l : e i = x <;> by_cases r : j k = y <;> simp [l,r,prod_apply]

namespace Seed
open Weighted

private def point : Law Unit where
  p := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  pos _ := zero_lt_one

/-- The simplex of seed weights, including its faces. -/
def weights (K : Type) [Fintype K] := allowed point (fun _ : K => ())

theorem weights_compact (K : Type) [Fintype K] : IsCompact (weights K) :=
  compact _ _

theorem in_weights (κ : Law U) (j : U → K) : κ.mass j ∈ weights K := by
  apply pad (π := fun _ : K => ())
  intro i
  cases i
  simp [Law.mass,point,κ.p.sum_eq_one]

abbrev Key (I : Type) [Fintype I] := Fin (seedBound I)
abbrev Code (I E : Type) [Fintype I] := Finset I → E × Key I → E × Key I

variable (obs : (i : I) → E → X i)

/-- The maps that decode every position. No probability appears here. -/
def choices : Set ((Key I → ℝ) × Code I E) :=
  weights (Key I) ×ˢ {c | Decodes (fun i => obs i ∘ Prod.fst) c}

def loss (w : E → ℝ) (s : (Key I → ℝ) × Code I E) :=
  overrun (fun A => entropy w (block obs A))
    (scores s.2 (fun x => w x.1 * s.1 x.2))

/-- A single finite optimization problem on *all* weights of the
ambient alphabet. Interpret it on probability vectors. -/
def value (w : E → ℝ) := sInf (loss obs w '' choices obs)

omit [DecidableEq I] in
private theorem continuous_difference {P : Type} [TopologicalSpace P]
    {b v : P → Finset I → ℝ} (hb : Continuous b) (hv : Continuous v) :
    Continuous fun p => overrun (b p) (v p) :=
  Continuous.finset_sup'_apply (f := fun A p => v p A - b p A) Finset.univ_nonempty fun A _ =>
    ((continuous_apply A).comp hv).sub ((continuous_apply A).comp hb)

private theorem continuous_minimum {P W C : Type} [TopologicalSpace P] [TopologicalSpace W]
    [Finite C] {S : Set W} (hS : IsCompact S) (T : Set C)
    (f : P → W × C → ℝ) (hf : ∀ c, Continuous fun z : P × W => f z.1 (z.2,c)) :
    Continuous fun p => sInf (f p '' (S ×ˢ T)) := by
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have hc := hS.prod (Set.toFinite T).isCompact
  have h : Continuous (fun z : (P × W) × C => f z.1.1 (z.1.2,z.2)) :=
    continuous_prod_of_discrete_right.mpr hf
  exact hc.continuous_sInf (f := f) (h.comp
    (show Continuous fun z : P × (W × C) => ((z.1,z.2.1),z.2.2) by fun_prop))

theorem continuous_loss (c : Code I E) :
    Continuous (fun z : (E → ℝ) × (Key I → ℝ) => loss obs z.1 (z.2,c)) := by
  have pw : Continuous (fun (z : (E → ℝ) × (Key I → ℝ)) (x : E × Key I) => z.1 x.1 * z.2 x.2) :=
    continuous_pi fun x => ((continuous_apply _).comp continuous_fst).mul
      ((continuous_apply _).comp continuous_snd)
  have b : Continuous (fun (z : (E → ℝ) × (Key I → ℝ)) A => entropy z.1 (block obs A)) :=
    continuous_pi fun A => (continuous_entropy (block obs A)).comp continuous_fst
  exact continuous_difference b ((continuous_scores c).comp pw)

/-- One common compact parameter space works even when the input
loses atoms. Each fixed code has continuous scores on this space. -/
theorem continuous_value : Continuous (value obs) :=
  continuous_minimum (weights_compact (Key I))
    {c : Code I E | Decodes (fun i => obs i ∘ Prod.fst) c} (loss obs) (continuous_loss obs)

variable (μ : Law F) (e : F → E)

/-- On a probability vector this is exactly the loss of the
corresponding code on the product with the hidden seed. -/
theorem loss_eq (κ : Law U) (j : U → Key I) (c : Code I E) :
    loss obs (μ.mass e) (κ.mass j,c) =
      overrun (μ.joint (fun i => obs i ∘ e))
        ((μ.prod κ).score (fun B => c B ∘ Prod.map e j)) := by
  have eq : (fun A => entropy (μ.mass e) (block obs A)) = μ.joint (fun i => obs i ∘ e) :=
    funext fun A => entropy_eq (ρ := μ) (e := e) (fun _ => rfl) (block obs A)
  unfold loss
  rw [eq,scores_eq (μ.prod_mass κ e j) c]

/-- Recover an actual finite model, including the law of its shared
label. The observations may be recoded on their positive support. -/
theorem readout {z} (h : z ∈ choices obs) {Y : I → Type} (y : (i : I) → F → Y i)
    (same : ∀ i j k, obs i (e j) = obs i (e k) ↔ y i j = y i k) :
    ∃ (D : Type) (_ : Fintype D) (ρ : Law D) (π : D → F) (a : Finset I → D → E × Key I),
      ρ.Push μ π ∧ Decodes (fun i => y i ∘ π) a ∧
      overrun (μ.joint y) (ρ.score a) = loss obs (μ.mass e) z ∧
      ∀ l, ρ.mass (a Finset.univ) l =
        Weighted.mass (fun x => μ.mass e x.1 * z.1 x.2) (z.2 Finset.univ) l := by
  rcases z with ⟨w,c⟩
  obtain ⟨p,d⟩ := h
  change w ∈ weights (Key I) at p
  change Decodes (fun i => obs i ∘ Prod.fst) c at d
  obtain ⟨U,inst,κ,j,_,_,hj⟩ := Weighted.restrict p
  have dec : Decodes (fun i => (obs i ∘ e) ∘ Prod.fst) (fun B => c B ∘ Prod.map e j) :=
    d.pull (Prod.map e j)
  have target : μ.joint (fun i => obs i ∘ e) = μ.joint y := by
    funext A
    apply μ.H_congr
    intro u v
    simp only [block_eq,Function.comp_apply,same]
  refine ⟨F × U,inferInstance,μ.prod κ,Prod.fst,fun B => c B ∘ Prod.map e j,
    μ.prod_fst κ,fun i u v eq => (same i u.1 v.1).mp (dec i eq),?_,?_⟩
  · rw [← show κ.mass j = w from funext hj,loss_eq,target]
  intro l
  rw [← show κ.mass j = w from funext hj]
  exact (Weighted.mass_eq (μ.prod_mass κ e j) (c Finset.univ) l).symm

/-- Any seed and code give an upper bound on the unrestricted optimum. -/
theorem lower {z} (h : z ∈ choices obs) :
    μ.bestExcess (fun i => obs i ∘ e) ≤ loss obs (μ.mass e) z := by
  obtain ⟨_,_,_,_,_,push,d,eq,_⟩ := readout obs μ e h (fun i => obs i ∘ e) (fun _ _ _ => Iff.rfl)
  exact (d.bestExcess_le push).trans_eq eq

/-- If e embeds the positive base support, the loss bound is attained.
Use separate labels on unused base or seed positions to keep decoding. -/
theorem least (inj : Function.Injective e) :
    IsLeast (loss obs (μ.mass e) '' choices obs) (μ.bestExcess (fun i => obs i ∘ e)) := by
  constructor
  · obtain ⟨K,inst,κ,Y,a,size,d,eq⟩ := μ.seed_minimum (fun i => obs i ∘ e)
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card K ≤ Fintype.card (Key I) by simpa [Key] using size)
    let g : F × K ↪ E × Key I := ⟨Prod.map e j,by
      intro x y he
      exact Prod.ext (inj (congrArg Prod.fst he)) (j.injective (congrArg Prod.snd he))⟩
    obtain ⟨c,h,same⟩ := Decodes.extend (x := fun i => obs i ∘ Prod.fst) g d
    refine ⟨(κ.mass j,c),⟨in_weights κ j,h⟩,?_⟩
    rw [loss_eq,(μ.prod κ).recode (c := fun B => c B ∘ Prod.map e j) (a := a) same]
    exact eq
  rintro _ ⟨z,h,rfl⟩
  exact lower obs μ e h

/-- Equality includes the boundary of the simplex. No multiplicity or
positive lower bound on the ambient weights is required. -/
theorem value_eq (inj : Function.Injective e) :
    value obs (μ.mass e) = μ.bestExcess (fun i => obs i ∘ e) :=
  (least obs μ e inj).csInf_eq

theorem value_eq_full (ν : Law E) : value obs ν.p = ν.bestExcess obs := by
  have h := value_eq obs ν id Function.injective_id
  rw [show ν.mass id = ν.p from funext ν.push_id] at h
  exact h

/-- Vary the base probabilities on a fixed set of observations. -/
theorem continuous_bestExcess {P : Type*} [TopologicalSpace P] {ν : P → Law E}
    (h : ∀ i, Continuous fun p => (ν p).p i) :
    Continuous fun p => (ν p).bestExcess obs := by
  simp_rw [← value_eq_full obs]
  exact (continuous_value obs).comp (continuous_pi h)

end Seed

end Rati.Condensation
