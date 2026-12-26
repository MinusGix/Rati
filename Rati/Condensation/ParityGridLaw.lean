/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventGrid

/-!
# Realizing a full grid with a small mask
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Weak Rati.Learning

namespace EventGrid

variable {U : Type} [Fintype U] {μ : Law U} {d k : ℕ}

/-- A law may supply every required fraction and additional events. -/
def Covers (μ : Law U) (d : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ d → HasEvent μ (i / (d : ℝ))

theorem covers (g : EventGrid μ d) : Covers μ d :=
  fun i hi => (g.2 _).mpr ⟨i,hi,rfl⟩

theorem Covers.card (h : Covers μ d) (pos : 0 < d) : d < 2 ^ Fintype.card U := by
  classical
  choose f hf using fun i : Fin (d+1) => h i.val (Nat.le_of_lt_succ i.isLt)
  have inj : Function.Injective f := by
    intro i j e
    have eq := (hf i).symm.trans ((congrArg (fun u => μ.mass u true) e).trans (hf j))
    apply Fin.ext
    exact Nat.cast_injective (R := ℝ) ((div_left_inj₀ (by positivity : (d : ℝ) ≠ 0)).mp eq)
  simpa [Fintype.card_fun,Nat.succ_le_iff] using Fintype.card_le_of_injective f inj

/-- Add one outcome, of weight b, to d units of mass. The old
probabilities are scaled by d/(d+b). -/
theorem extend (g : EventGrid μ d) {b : ℕ} (pos : 0 < b) (le : b ≤ d + 1) :
    ∃ ν : Law (Option U), EventGrid ν (d+b) ∧
      ((d+b : ℕ) : ℝ) * ν.p none = b ∧
      ∀ i, ((d+b : ℕ) : ℝ) * ν.p (some i) = d * μ.p i := by
  have hd := g.1
  let D : ℝ := ((d+b : ℕ) : ℝ)
  have dp : 0 < D := by unfold D; positivity
  let w : Option U → ℝ
    | none => b / D
    | some i => d / D * μ.p i
  have hp : ∀ i, 0 < w i := by
    rintro (_|i)
    · simp only [w]
      positivity
    exact mul_pos (by positivity) (μ.pos i)
  let ν : Law (Option U) := {
    p := {
      prob := w
      nonneg := fun i => (hp i).le
      sum_eq_one := by
        rw [Fintype.sum_option]
        simp only [w,← Finset.mul_sum,μ.p.sum_eq_one,mul_one,← add_div,add_comm]
        rw [← Nat.cast_add]
        exact div_self dp.ne' }
    pos := hp }
  have mass (u : Option U → Bool) : ν.mass u true =
      (if u none then (b : ℝ) / D else 0) + d / D * μ.mass (u ∘ some) true := by
    rw [Law.mass,Fintype.sum_option,Law.mass,Finset.mul_sum]
    refine congrArg₂ (· + ·) (by simp [ν,w]) ?_
    apply Finset.sum_congr rfl
    intro i _
    cases e : u (some i) <;> simp [ν,w,e]
  have scaled (i : ℕ) : d / D * (i / (d : ℝ)) = i / D := by field_simp
  refine ⟨ν,⟨by omega,fun q => ?_⟩,?_,?_⟩
  · constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨i,hi,eq⟩ := (g.2 _).mp (show HasEvent μ (μ.mass (u ∘ some) true) from ⟨_,rfl⟩)
      rw [mass,eq,scaled]
      cases u none
      · exact ⟨i,by omega,by simp [D]⟩
      exact ⟨b+i,by omega,by simp [D,add_div]⟩
    rintro ⟨i,hi,rfl⟩
    rcases le_or_gt i d with small|large
    · obtain ⟨u,hu⟩ := g.covers i small
      refine ⟨(Option.elim · false u),?_⟩
      rw [mass]
      change 0 + d / D * μ.mass u true = i / D
      rw [hu,scaled,zero_add]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ i)
    obtain ⟨u,hu⟩ := g.covers j (by omega)
    refine ⟨(Option.elim · true u),?_⟩
    rw [mass]
    change (b : ℝ) / D + d / D * μ.mass u true = ((b+j : ℕ) : ℝ) / D
    rw [hu,scaled,Nat.cast_add,add_div]
  · change D * (b / D) = (b : ℝ)
    field_simp
  intro i
  change D * (d / D * μ.p i) = _
  field_simp

/-- Repeatedly take the larger half of the remaining units. Evaluate
any additive statistic of these integer weights. -/
def halves (f : ℝ → ℝ) (d : ℕ) : ℝ :=
  if _ : d = 0 then 0
  else f ↑(d - d/2) + halves f (d/2)
termination_by d
decreasing_by omega

theorem construct (d : ℕ) (hd : 0 < d) :
    ∃ (U : Type) (_ : Fintype U) (μ : Law U), EventGrid μ d ∧
      (∀ k : ℕ, d < 2 ^ k → Fintype.card U ≤ k) ∧
      ∀ f : ℝ → ℝ, ∑ i, f (d * μ.p i) = halves f d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases (show 1 ≤ d from hd).eq_or_lt with e|lt
    · subst d
      refine ⟨Unit,inferInstance,uniform Unit,by simpa using uniform_grid Unit,?_,?_⟩
      · rintro (_|k) a
        · simp at a
        simp
      intro f
      rw [halves,dite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      simp [uniform,show ∀ f, halves f 0 = 0 by intro f; rw [halves]; simp]
    obtain ⟨U,_,μ,g,card,cost⟩ := ih (d/2) (by omega) (by omega)
    obtain ⟨ν,grid,a,b⟩ := extend g (b := d - d/2) (by omega) (by omega)
    rw [show d/2 + (d - d/2) = d by omega] at grid a b
    refine ⟨Option U,inferInstance,ν,grid,?_,?_⟩
    · rintro (_|k) hk
      · simp at hk
        omega
      rw [pow_succ] at hk
      rw [Fintype.card_option]
      exact Nat.succ_le_succ (card k (by omega))
    intro f
    rw [Fintype.sum_option,a,halves,dite_eq_right hd.ne']
    simp_rw [b]
    rw [cost]

theorem size_iff (hd : 0 < d) (k : ℕ) :
    (∃ (U : Type) (_ : Fintype U) (μ : Law U), EventGrid μ d ∧ Fintype.card U ≤ k) ↔
      d < 2 ^ k := by
  constructor
  · rintro ⟨_,_,_,g,h⟩
    exact (g.covers.card hd).trans_le (Nat.pow_le_pow_right (by decide) h)
  intro h
  obtain ⟨U,i,μ,g,c,_⟩ := construct d hd
  exact ⟨U,i,μ,g,c k h⟩

end EventGrid

end Rati.Condensation.NoisyParity.Masks
