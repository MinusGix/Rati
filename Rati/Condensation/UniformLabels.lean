/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.UniformSampler
import Rati.Condensation.TagUniform

/-!
# Deterministic labels over a uniform common part

With q common values, integer counts at denominator q^(m + 1)
are enough to sample the correct label given one common value
and an independent uniform word of length m.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {F G J D : Type} [Fintype F] [Fintype G] [Fintype J] [Finite D]
    {ρ : Law G} {σ : Law J} {κ : Law F} {b : G → J} {t : G → D}
    {n r m : ℕ}

omit [Finite D] [Fintype F] in
theorem LabelMap.denominator (a : LabelMap σ ρ b t n r) (u : σ.IsUniform)
    (k : 1 ≤ r) (p : 0 < n) : HasDenominator (Fintype.card J ^ n) (ρ.mass t) := by
  obtain ⟨f,l⟩ := a
  have v := (l.letter k ⟨0,p⟩).map Prod.snd
  have w := (u.iid n).denominator (fun z => f z ⟨0,p⟩)
  rw [Fintype.card_fun,Fintype.card_fin] at w
  intro d
  rw [← show (σ.iid n).mass (fun z => f z ⟨0,p⟩) d = ρ.mass t d from v d]
  exact w d

omit [Finite D] in
theorem Supplies.labels (a : Supplies σ κ n r) {f : J × F → D}
    (h : (σ.prod κ).SameLaw (fun w => (w.1, f w)) ρ (fun g => (b g, t g))) :
    LabelMap σ ρ b t n r := by
  obtain ⟨d,l⟩ := a
  let g := fun w : J × F => (w.1, f w)
  refine ⟨fun z i => f (z i,d z i),fun {k} {i} p v s => ?_⟩
  refine ((l p v).map (word k g) s).trans ?_
  change ((σ.prod κ).iid k).mass (word k g) s = _
  rw [iid_mass,iid_mass]
  exact Finset.prod_congr rfl fun j _ => h (s j)

omit [Finite D] in
private theorem rows [Fintype D] (w : ρ.Push σ b) (t : G → D) (j : J) :
    ∑ d, ρ.mass (fun z => (b z,t z)) (j,d) = σ.p j := by
  classical
  rw [← w j]
  simp only [mass,Prod.mk.injEq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases e : b g = j <;> simp [e]

theorem sample_rows (w : ρ.Push σ b) (u : σ.IsUniform) (read : FactorsThrough b t)
    (p : HasDenominator (Fintype.card J ^ (m + 1)) (ρ.mass t)) :
    ∃ f : J × (Fin m → J) → D,
      (σ.prod (σ.iid m)).SameLaw (fun z => (z.1,f z)) ρ (fun g => (b g, t g)) := by
  classical
  let _ := Fintype.ofFinite D
  have := σ.nonempty
  let M := ρ.mass (fun g => (b g, t g))
  let P := fun j d => (Fintype.card J : ℝ) * M (j,d)
  have h (j) : ∑ d, P j d = 1 := by
    unfold P M
    rw [← Finset.mul_sum,rows w,u.value,mul_inv_cancel₀ (by positivity)]
  have c (j) : HasDenominator (Fintype.card (Fin m → J)) (P j) := by
    intro d
    rw [Fintype.card_fun,Fintype.card_fin]
    rcases (ρ.mass_nonneg (fun g => (b g, t g)) (j,d)).eq_or_lt with a|a
    · exact ⟨0,by simp [P,M,← a]⟩
    obtain ⟨z,e⟩ := (ρ.mass_pos_iff _ _).mp a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have l : M (b z,t z) = ρ.mass t (t z) :=
      mass_congr fun g => ⟨fun e => (Prod.mk.inj e).2,fun e => Prod.ext (read e) e⟩
    obtain ⟨k,v⟩ := p (t z)
    exact ⟨k,by rw [v,pow_succ,Nat.cast_mul,mul_assoc,← l]⟩
  choose g v using fun j => (u.iid m).sample (h j) (c j)
  refine ⟨fun z => g z.1 z.2,?_⟩
  rintro ⟨j,d⟩
  calc
    _ = (σ.prod (σ.iid m)).mass (Prod.map id (g j)) (j,d) := by
      apply mass_congr
      rintro ⟨i,z⟩
      by_cases e : i = j <;> simp [e]
    _ = _ := by
      rw [prod_mass,v]
      change σ.mass id j * P j d = M (j,d)
      rw [σ.push_id j,u.value]
      exact inv_mul_cancel_left₀ (by positivity) _

theorem uniform_labels (w : ρ.Push σ b) (u : σ.IsUniform) (read : FactorsThrough b t)
    (p : HasDenominator (Fintype.card J ^ (m + 1)) (ρ.mass t)) (l : r ≤ n)
    (c : n.choose r * (Fintype.card J ^ m) ^ r < 2 ^ (n - r)) :
    LabelMap σ ρ b t n r := by
  obtain ⟨f,h⟩ := sample_rows w u read p
  exact (supplies_uniform u l c).labels h

end Rati.Condensation.TwoReader.Experiment
