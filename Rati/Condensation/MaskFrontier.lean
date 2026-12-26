/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskProfile
import Rati.Condensation.SeedLabel

/-!
# The exact finite decision region with arbitrary private refinements
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E X U V S J A : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype J]
  (μ : Law E) (x : Bool → E → X) (loss : J → X × X → A → ℝ)

/-- A finite encoder and decoder with the requested budget and tests.
The observations may be refined in any way retaining the original
readings at the same mutual information. Arbitrary extensions, messages
and private slots are included. -/
def Meets (v : ℝ) (t : J → ℝ) : Prop :=
  ∃ (D Y : Type) (_ : Fintype D) (ν : Law D) (p : D → E)
    (y : Bool → D → Y) (W : Finset Bool → Type) (a : (B : Finset Bool) → D → W B)
    (d : W Finset.univ → A),
    ν.Push μ p ∧ (∀ i, Function.FactorsThrough (x i ∘ p) (y i)) ∧
    info ν y ≤ info μ x ∧ Decodes y a ∧ worst ν y a ≤ v ∧
    ∀ j, ν.p.expect (fun w => loss j (reports x (p w)) (d (a Finset.univ w))) = t j

variable {μ x loss} {v : ℝ} {t : J → ℝ}

omit [Fintype J] in
theorem of_mask (α : Law U) (β : Law V) (s : E × U × V → S) (d : S → A)
    (cost : objective (μ.prod (α.prod β)) (masked x) s ≤ v)
    (keep : ∀ j, (μ.prod (α.prod β)).p.expect
      (fun w => loss j (reports x w.1) (d (s w))) = t j) :
    Meets μ x loss v t := by
  obtain ⟨w⟩ := (μ.prod (α.prod β)).nonempty
  refine ⟨_,_,inferInstance,μ.prod (α.prod β),Prod.fst,masked x,_,raw (masked x) s,
    Sum.elim d (fun _ => d (s w)),μ.prod_fst _,fun _ _ _ h => congrArg Prod.fst h,
    (info_masked _ _ _ _).le,raw_decodes _ _,by rwa [raw_worst],?_⟩
  simpa only [raw,↓reduceIte,Sum.elim_inl] using keep

theorem Small.meets (ok : Small μ x loss v t) : Meets μ x loss v t := by
  obtain ⟨_,_,_,_,α,β,_,s,d,_,_,c,k⟩ := ok
  exact of_mask α β s d c.le k

theorem Meets.small (h : Meets μ x loss v t) : ∃ c ≤ v, Small μ x loss c t := by
  obtain ⟨_,_,_,ν,p,y,_,a,d,push,reads,same,dec,b,k⟩ := h
  obtain ⟨U,V,_,_,α,β,s,l,r,le,test⟩ :=
    reduce push reads same (a Finset.univ) (fun j z u => loss j z (d u))
  exact ⟨_,le.trans ((lower ν dec).trans b),U,V,inferInstance,inferInstance,α,β,_,s,d,l,r,rfl,
    fun j => (test j).trans (k j)⟩

theorem Meets.common (h : Meets μ x loss v t) :
    ∃ (K : Type) (_ : Fintype K) (γ : Law K) (S : Type) (s : E × K × K → S) (d : S → A),
      Fintype.card K ≤ 2 * Fintype.card J + 5 ∧
      objective (μ.prod (γ.prod γ)) (masked x) s ≤ v ∧
      ∀ j, (μ.prod (γ.prod γ)).p.expect
        (fun w => loss j (reports x w.1) (d (s w))) = t j := by
  obtain ⟨_,_,_,ν,p,y,_,a,d,push,reads,same,dec,b,k⟩ := h
  obtain ⟨K,_,γ,s,size,le,test⟩ :=
    reduce_common push reads same (a Finset.univ) (fun j z u => loss j z (d u))
  exact ⟨K,inferInstance,γ,_,s,d,size,le.trans ((lower ν dec).trans b),fun j =>
    (test j).trans (k j)⟩

/-- Exact finite counterpart to the auxiliary description of the
asymptotic decision region. The affordable set is the upward closure
in cost of a compact set for finite action and test sets. -/
theorem meets_iff : Meets μ x loss v t ↔ ∃ c ≤ v, (c,t) ∈ profiles μ x loss := by
  constructor
  · intro h
    obtain ⟨c,b,k⟩ := h.small
    exact ⟨c,b,k.profile⟩
  rintro ⟨c,b,k⟩
  obtain ⟨_,_,_,_,α,β,_,s,d,_,_,le,test⟩ := small_iff.mpr k
  exact of_mask α β s d (le.trans_le b) test

/-- Every nonempty closed constraint on the loss vector admits a
cheapest code, with a deterministic label and two small masks. -/
theorem minimum [Finite A] {C : Set (J → ℝ)} (closed : IsClosed C) (mem : t ∈ C)
    (ok : Meets μ x loss v t) :
    ∃ c y, y ∈ C ∧ Small μ x loss c y ∧
      ∀ r z, z ∈ C → Meets μ x loss r z → c ≤ r := by
  obtain ⟨b,_,k⟩ := meets_iff.mp ok
  have compact := (compact_profiles μ x loss).inter_right (closed.preimage continuous_snd)
  obtain ⟨⟨c,y⟩,⟨h,j⟩,opt⟩ := compact.exists_isMinOn
    (show (profiles μ x loss ∩ Prod.snd ⁻¹' C).Nonempty from ⟨(b,t),k,mem⟩)
    continuous_fst.continuousOn
  refine ⟨c,y,j,small_iff.mpr h,fun r z hz test => ?_⟩
  obtain ⟨l,le,g⟩ := meets_iff.mp test
  exact (opt (show (l,z) ∈ profiles μ x loss ∩ Prod.snd ⁻¹' C from ⟨g,hz⟩)).trans le

theorem Meets.least [Finite A] (ok : Meets μ x loss v t) :
    ∃ c, Small μ x loss c t ∧ IsLeast {r | Meets μ x loss r t} c := by
  obtain ⟨c,y,hy,h,le⟩ := minimum (isClosed_singleton (x := t)) rfl ok
  obtain rfl : y = t := hy
  exact ⟨c,h,h.meets,fun _ k => le _ _ rfl k⟩

omit [Fintype J] in
/-- A limit of budgets and exact loss vectors remains attainable.
This allows a sequence of experiments on different supports. -/
theorem closed_meets [Finite A] [Finite J] (μ : Law E) (x : Bool → E → X)
    (loss : J → X × X → A → ℝ) :
    IsClosed {z : ℝ × (J → ℝ) | Meets μ x loss z.1 z.2} := by
  let := Fintype.ofFinite J
  let P := ℝ × (J → ℝ)
  let r (z w : P) := w.1 ≤ z.1 ∧ w.2 = z.2
  have eq : {z : ℝ × (J → ℝ) | Meets μ x loss z.1 z.2} =
      {z | ∃ w ∈ profiles μ x loss, r z w} := by
    ext ⟨v,t⟩
    constructor
    · intro h
      obtain ⟨u,b,k⟩ := meets_iff.mp h
      exact ⟨(u,t),k,b,rfl⟩
    rintro ⟨⟨c,y⟩,h,b,a⟩
    change y = t at a
    subst t
    exact meets_iff.mpr ⟨c,b,h⟩
  rw [eq]
  refine Seed.closed_exists (r := r) (compact_profiles μ x loss) ?_
  exact (isClosed_le continuous_snd.fst continuous_fst.fst).inter
    (isClosed_eq continuous_snd.snd continuous_fst.snd)

end Rati.Condensation.TwoReader.Private
