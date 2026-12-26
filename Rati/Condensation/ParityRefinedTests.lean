/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRefinement
import Rati.Condensation.ParityRiskPin

/-!
# The pinned events on the actual report space
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority Weak
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}
  {U D : Type} [Fintype U] [Fintype D] {α : Law U} {ρ : Law D}
  {proj : D → Masks.World U U} {q : D → E}

/-- Probability that a local event occurs conditional on bit value j.
The original bit is fair. -/
def markRate (μ : Law E) (b : E → Bool × Bool) (i : Bool) (u : E → Bool) (j : Bool) :=
  2 * μ.mass (fun w => (Words.read i (b w),u w)) (j,true)

/-- The two tests are local to the actual reports. The marked bit value
is the same on both sides, and the two rates are the prescribed roots. -/
def Tests (n : Noise) (μ : Law E) (x : Bool → E → X) (b : E → Bool × Bool)
    (i : Bool) (u v : E → Bool) :=
  Function.FactorsThrough u (x i) ∧ Function.FactorsThrough v (x (!i)) ∧
  Local.Aligned (Risk.first n) (Risk.second n)
    (markRate μ b i u false) (markRate μ b i u true)
    (markRate μ b (!i) v false) (markRate μ b (!i) v true)

def announce (u v : E → Bool) (w : E) := (u w,!u w && v w)

/-- The actual shared partition, allowing either reader to have priority. -/
def Flags (n : Noise) (μ : Law E) (x : Bool → E → X) (b : E → Bool × Bool)
    (s : E → S) : Prop :=
  ∃ i u v, Tests n μ x b i u v ∧ ∀ a c, s a = s c ↔ announce u v a = announce u v c

/-- Select a side of a pair of reports using a common mask law. -/
def side (i : Bool) (w : Masks.World U U) := if i then w.2 else w.1

omit [Fintype U] in
theorem side_eq (i : Bool) (w v : Masks.World U U) :
    side i w = side i v ↔ Masks.obs i w = Masks.obs i v := by
  cases i <;> simp [side,Masks.obs]

theorem side_push (h : ρ.Push (Masks.law n α α) proj) (i : Bool) :
    ρ.Push (Axis.ofMask α).marginal (side i ∘ proj) := by
  apply h.comp
  intro j
  have t := Axis.ofMask_push n α α
  rw [← t.mass (side i)]
  cases i
  · exact Axis.fst n (Axis.ofMask α) (Axis.ofMask α) j
  exact Axis.snd n (Axis.ofMask α) (Axis.ofMask α) j

/-- Ordered flags written directly on the independent simulation. -/
def OnMasks (n : Noise) (α : Law U) (proj : D → Masks.World U U)
    (s : D → S) : Prop :=
  ∃ (i : Bool) (u v : Bool × U → Bool),
    Local.Aligned (Risk.first n) (Risk.second n)
      (Local.rate (Axis.ofMask α) u false) (Local.rate (Axis.ofMask α) u true)
      (Local.rate (Axis.ofMask α) v false) (Local.rate (Axis.ofMask α) v true) ∧
    ∀ a c, s a = s c ↔
      announce (u ∘ side i ∘ proj) (v ∘ side (!i) ∘ proj) a =
        announce (u ∘ side i ∘ proj) (v ∘ side (!i) ∘ proj) c

omit [Fintype D] in
theorem onMasks_iff {t : D → S} (onto : Function.Surjective proj) :
    OnMasks n α proj t ↔ PinnedShared n α α proj t := by
  constructor
  · rintro ⟨i,u,v,rates,same⟩
    let g := Function.surjInv onto
    have e : t = (t ∘ g) ∘ proj := by
      funext w
      change t w = t (g (proj w))
      rw [same]
      simp [g,announce,Function.surjInv_eq]
    refine ⟨t ∘ g,?_,e⟩
    cases i
    · left
      refine ⟨u,v,rates,fun a c => ?_⟩
      simpa [g,announce,side,Function.surjInv_eq,Local.flags,Local.reply] using same (g a) (g c)
    right
    refine ⟨u,v,rates,fun a c => ?_⟩
    simpa [g,announce,side,Function.surjInv_eq,Local.flags,Local.reply] using
      same (g a.swap) (g c.swap)
  rintro ⟨f,⟨u,v,rates,same⟩|⟨u,v,rates,same⟩,rfl⟩
  · exact ⟨false,u,v,rates,fun a c => same (proj a) (proj c)⟩
  exact ⟨true,u,v,rates,fun a c => same (proj a).swap (proj c).swap⟩

namespace Model

variable (h : Model n μ x b α ρ proj q)
include h

theorem rate {i : Bool} {u : E → Bool} {f : Bool × U → Bool}
    (e : ∀ w, u (q w) = f (side i (proj w))) (j : Bool) :
    markRate μ b i u j = Local.rate (Axis.ofMask α) f j := by
  rw [markRate,Local.rate,← h.lift.mass,← (side_push h.push i).mass]
  congr 2
  funext w
  simp only [Function.comp_apply,e,← h.agree]
  cases i <;> rfl

theorem splice (i : Bool) {w v : D} (e : x i (q w) = x i (q v)) :
    ∃ t, q w = q t ∧ side i (proj t) = side i (proj v) := by
  have eq : ρ.given (id ∘ q) (Masks.obs i ∘ proj) = ρ.given (id ∘ q) (x i ∘ q) :=
    (h.signal id i).trans (h.lift.given _ _).symm
  obtain ⟨t,a,c⟩ := ((ρ.given_refinement _ (h.reports i)).2.mp eq).splice (x := w) (y := v) e
  exact ⟨t,congrArg Prod.fst a,(side_eq i _ _).mpr c⟩

end Model

end Rati.Condensation.NoisyParity.Refined
