/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ObservationLaw
import Rati.Condensation.ContinuousMinimum
import Rati.Condensation.ConditionalCharge

/-!
# Finite mixtures and conditional entropy

Separating a finite law by any label, and assembling laws on disjoint
fibres, give inverse descriptions of the same conditional entropies.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {K E X S : Type} [Fintype K] [Fintype E] {A : K → Type} [∀ k, Fintype (A k)]
    (w : Law K) (ν : ∀ k, Law (A k))

/-- Draw an index and then an outcome from its own finite probability space. -/
def compound : Law (Σ k, A k) where
  p := {
    prob := fun z => w.p z.1 * (ν z.1).p z.2
    nonneg := fun z => mul_nonneg (w.p.nonneg _) ((ν z.1).p.nonneg _)
    sum_eq_one := by
      rw [Fintype.sum_sigma]
      simp [← Finset.mul_sum,show ∀ j, ∑ i, (ν j).p i = 1 from fun j => (ν j).p.sum_eq_one,
        w.p.sum_eq_one] }
  pos z := mul_pos (w.pos _) ((ν z.1).pos _)

theorem compound_expect (f : (Σ k, A k) → ℝ) :
    (w.compound ν).p.expect f =
      w.p.expect (fun k => (ν k).p.expect (fun a => f ⟨k,a⟩)) := by
  simp [compound,ProbDist.expect,Fintype.sum_sigma,mul_assoc,Finset.mul_sum]

theorem compound_mass (f : (Σ k, A k) → X) (x : X) :
    (w.compound ν).mass f x =
      w.p.expect (fun k => (ν k).mass (fun a => f ⟨k,a⟩) x) := by
  classical
  simpa [ProbDist.expect,mass,mul_ite] using w.compound_expect ν (fun z => if f z = x then 1 else 0)

theorem compound_fst : (w.compound ν).Push w Sigma.fst := by
  intro k
  rw [compound_mass,ProbDist.expect,Finset.sum_eq_single k]
  · simp [mass,(ν k).p.sum_eq_one]
  · intro j _ ne
    simp [mass,ne]
  · simp

theorem compound_pair (f : (Σ k, A k) → X) (x : X) (k : K) :
    (w.compound ν).mass (fun z => (f z,z.1)) (x,k) =
      w.p k * (ν k).mass (fun a => f ⟨k,a⟩) x := by
  rw [compound_mass,ProbDist.expect,Finset.sum_eq_single k]
  · apply congrArg (w.p k * ·)
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : f ⟨k,a⟩ = x <;> simp [h]
  · intro j _ ne
    simp [mass,ne]
  · simp

theorem compound_given (f : (Σ k, A k) → X) :
    (w.compound ν).given f Sigma.fst =
      w.p.expect (fun k => (ν k).H (fun a => f ⟨k,a⟩)) := by
  rw [← expect_charge,compound_expect]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (w.p k * ·)
  apply Finset.sum_congr rfl
  intro a _
  change (ν k).p a * (w.compound ν).charge f Sigma.fst ⟨k,a⟩ = _
  simp only [charge]
  rw [w.compound_fst ν k,compound_pair,log_mul (w.pos k).ne'
    ((ν k).mass_pos (fun b => f ⟨k,b⟩) a).ne']
  ring

theorem given_congr (μ : Law E) (x : E → X) {s : E → S} {T : Type} {t : E → T}
    (h : ∀ a b, s a = s b ↔ t a = t b) : μ.given x s = μ.given x t := by
  rw [given,given,μ.H_congr h]
  congr 1
  exact μ.H_congr (by simp [h])

/-- Splitting by a label is exact. We take the realized label set, so the
statement also works for an infinite ambient label type or unused labels. -/
theorem decompose (μ : Law E) (s : E → S) :
    ∃ (K : Type) (_ : Fintype K) (w : Law K) (A : K → Type) (_ : ∀ k, Fintype (A k))
      (ν : ∀ k, Law (A k)) (p : (Σ k, A k) → E),
      (w.compound ν).Push μ p ∧
      (∀ a b, s (p a) = s (p b) ↔ a.1 = b.1) ∧
      ∀ {T : Type} (x : E → T), μ.given x s =
        w.p.expect (fun k => (ν k).H (fun a => x (p ⟨k,a⟩))) := by
  classical
  let K := range s
  let q : E → K := rangeFactorization s
  obtain ⟨w,hw⟩ := μ.to_range s
  let A := fun k => {a // q a = k}
  let prob := fun (k : K) (a : A k) => μ.p a.val / w.p k
  have pos (k : K) (a : A k) : 0 < prob k a := div_pos (μ.pos _) (w.pos _)
  have total (k : K) : ∑ a, prob k a = 1 := by
    unfold prob
    rw [← Finset.sum_div,div_eq_iff (w.pos k).ne',one_mul,← hw k,mass]
    change ∑ i : {a // q a = k}, μ.p i.val = _
    rw [← Finset.sum_subtype (Finset.univ.filter (fun a => q a = k)) (fun _ => by simp) μ.p,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases e : q a = k <;> simp [show rangeFactorization s = q from rfl,e]
  let ν : ∀ k, Law (A k) := fun k => ⟨⟨prob k,fun a => (pos k a).le,total k⟩,pos k⟩
  let p : (Σ k, A k) → E := Equiv.sigmaFiberEquiv q
  have h : (w.compound ν).Push μ p := by
    intro a
    rw [mass,Finset.sum_eq_single (⟨q a,⟨a,rfl⟩⟩ : Σ k, A k)]
    · rw [ite_eq_left (show p ⟨q a,⟨a,rfl⟩⟩ = a from rfl)]
      exact mul_div_cancel₀ _ (w.pos (q a)).ne'
    · intro z _ ne
      exact ite_eq_right (fun eq => ne ((Equiv.sigmaFiberEquiv q).injective eq))
    · simp
  have same (a b : Σ k, A k) : s (p a) = s (p b) ↔ a.1 = b.1 := by
    rw [← a.2.property,← b.2.property]
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  refine ⟨K,inferInstance,w,A,inferInstance,ν,p,h,same,?_⟩
  intro T x
  rw [← h.given x s,(w.compound ν).given_congr (x ∘ p) (s := s ∘ p) (t := Sigma.fst) same]
  exact w.compound_given ν (x ∘ p)

/-- Splitting into a disjoint union is a mixture in the sense of
conditional surprise bounds. -/
theorem compound_mixture {μ : Law E} {p : (Σ k, A k) → E} (h : (w.compound ν).Push μ p) :
    μ.Mixture w.p ν (fun k a => p ⟨k,a⟩) := by
  intro f
  exact (w.compound_expect ν (f ∘ p)).symm.trans (h.expect f)

/-- Compress the list of conditional laws while preserving its barycenter
and the selected averages. Each retained fibre is reused unchanged. -/
theorem compound_thin {μ : Law E} {p : (Σ k, A k) → E}
    (push : (w.compound ν).Push μ p) {J : Type} [Fintype J]
    (keep : J → K → ℝ) (cost : K → ℝ) :
    ∃ (L : Type) (_ : Fintype L) (ρ : Law L) (e : L → K),
      Fintype.card L ≤ Fintype.card E + Fintype.card J ∧
      (ρ.compound (fun l => ν (e l))).Push μ (fun z => p ⟨e z.1,z.2⟩) ∧
      (∀ i, ρ.p.expect (keep i ∘ e) = w.p.expect (keep i)) ∧
      ρ.p.expect (cost ∘ e) ≤ w.p.expect cost := by
  classical
  obtain ⟨a⟩ := μ.nonempty
  let f := fun k (j : E ⊕ J) =>
    j.elim (fun i => if i = a then 1 else (ν k).mass (fun u => p ⟨k,u⟩) i)
      (fun i => keep i k)
  obtain ⟨L,inst,e,u,card,pos,h,le⟩ :=
    sparsify f cost (.inl a) (fun _ => by simp [f]) w.p w.pos
  let ρ : Law L := ⟨⟨u,fun l => (pos l).le,by simpa [f,w.p.sum_eq_one] using h (.inl a)⟩,pos⟩
  refine ⟨L,inst,ρ,e,by simpa using card,?_,fun i => h (.inr i),le⟩
  let τ := ρ.compound (fun l => ν (e l))
  let g := fun z : Σ l, A (e l) => p ⟨e z.1,z.2⟩
  have other (i : E) (hi : i ≠ a) : τ.mass g i = μ.p i := by
    rw [← push i,compound_mass,compound_mass]
    simpa [ProbDist.expect,ρ,g,f,hi] using h (.inl i)
  have total : ∑ i, (τ.mass g i - μ.p i) = 0 := by
    simpa [Finset.sum_sub_distrib,μ.p.sum_eq_one,τ.p.sum_eq_one,sub_eq_zero] using
      τ.group_on g Finset.univ (fun _ => Finset.mem_univ _) (fun _ => 1)
  rw [Finset.sum_eq_single a (fun i _ hi => sub_eq_zero.mpr (other i hi)) (by simp)] at total
  intro i
  exact (eq_or_ne i a).elim (fun eq => eq.symm ▸ sub_eq_zero.mp total) (other i)

end Rati.Condensation.Law
