/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MarkedLaw

/-!
# A public output with a private mark

Remove unused public letters, represent the conditional mark by
a common random tape, and then sample the state from the mark.
The observation still has its original, possibly larger alphabet.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Marked
open Real Set Rati.Learning

variable {E F U D M : Type} [Fintype E] [Fintype F] [Fintype U] [Fintype D] [Fintype M]
    {μ : Law E} {κ : Law U} {w : Law F} {t : F → D} {v : F → U → M}
    {α : D → M → ℝ} {R : M → Law E} {K : Channel E D ℝ}

open Classical in
def Presents (w : Law F) (t : F → D) (κ : Law U) (v : F → U → M) (α : D → M → ℝ) :=
  ∀ d (g : M → ℝ), w.p.expect (fun i => if t i = d then κ.p.expect (g ∘ v i) else 0) =
    ∑ j, α d j * g j

theorem present (k : ∀ i j, 0 ≤ α i j) (s : ∑ i, ∑ j, α i j = 1) :
    ∃ (F : Type) (_ : Fintype F) (w : Law F) (t : F ↪ D)
      (U : Type) (_ : Fintype U) (κ : Law U) (v : F → U → M), Presents w t κ v α := by
  classical
  let q : ProbDist D ℝ := ⟨fun i => ∑ j, α i j,fun i => Finset.sum_nonneg fun j _ => k i j,s⟩
  have h : q.prob ∈ Seed.weights D := by
    refine ⟨⟨q.nonneg,q.le_one⟩,mem_iInter.mpr fun i => ?_⟩
    cases i
    change Weighted.mass q.prob (fun _ => ()) () = 1
    simpa [Weighted.mass] using q.sum_eq_one
  obtain ⟨F,inst,w,t,e⟩ := Seed.support h
  have m (i) : w.p i = q (t i) := by
    rw [← e]
    simp [mass,t.injective.eq_iff]
  let A : Channel F M ℝ := ⟨fun i => ⟨fun j => α (t i) j / w.p i,
    fun j => div_nonneg (k _ _) (w.p.nonneg _),by
      rw [← Finset.sum_div]
      exact (div_eq_iff (w.pos _).ne').mpr (by rw [one_mul]; exact (m i).symm)⟩⟩
  obtain ⟨U,inst',κ,v,r⟩ := Law.Push.rule_law A
  refine ⟨F,inst,w,t,U,inst',κ,fun i u => v (i,u),fun d g => ?_⟩
  by_cases o : 0 < q d
  · obtain ⟨i,rfl⟩ := (w.mass_pos_iff t d).mp (e.symm ▸ o)
    have z : κ.p.expect (fun u => g (v (i,u))) = (A i).expect g := by
      have a := κ.group_on (fun u => v (i,u)) Finset.univ (fun _ => Finset.mem_univ _) g
      rw [show κ.mass (fun u => v (i,u)) = (A i).prob from funext (r i)] at a
      exact a.symm
    change w.p.expect (fun j => if t j = t i then κ.p.expect (fun u => g (v (j,u))) else 0) = _
    rw [ProbDist.expect,Finset.sum_eq_single i]
    · rw [ite_eq_left rfl,z,ProbDist.expect,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [A,← mul_assoc,mul_div_cancel₀ _ (w.pos i).ne']
    · intro j _ h
      simp [t.injective.ne h]
    simp
  have y (i) : t i ≠ d := fun j => o (j ▸ (w.pos i).trans_eq (m i))
  have u (i) : α d i = 0 := le_antisymm ((Finset.single_le_sum
    (f := α d) (fun j _ => k d j) (Finset.mem_univ i)).trans (le_of_not_gt o)) (k d i)
  simp [y,u,ProbDist.expect_const]

theorem mixture_exists (κ : Law U) (R : U → Law E) : ∃ P, Mixture κ R P := by
  let f := fun x => κ.p.expect (fun i => (R i).p x)
  have l (x) : 0 < f x := by
    obtain ⟨i⟩ := κ.nonempty
    exact Finset.sum_pos' (fun i _ => mul_nonneg (κ.p.nonneg _) ((R i).p.nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (κ.pos _) ((R i).pos _)⟩
  have s : ∑ x, f x = 1 := by
    unfold f
    rw [κ.sum_expect]
    simp only [ProbDist.sum_eq_one,ProbDist.expect_const]
  exact ⟨⟨⟨f,fun x => (l x).le,s⟩,l⟩,fun _ => rfl⟩

theorem Presents.average (a : Presents w t κ v α) (g : M → ℝ) :
    w.p.expect (fun i => κ.p.expect (g ∘ v i)) = ∑ d, ∑ j, α d j * g j := by
  classical
  simp_rw [← a _ g]
  rw [w.sum_expect]
  simp

theorem Presents.realize (a : Presents w t κ v α)
    (h : ∀ x d, ∑ j, α d j * (R j).p x = μ.p x * K x d) :
    ∃ (P : F → Law E) (m : Mixture w P μ),
      (∀ i, Mixture κ (R ∘ v i) (P i)) ∧ m.push.observe (t ∘ Sigma.fst) = K := by
  classical
  choose P z using fun i => mixture_exists κ (R ∘ v i)
  have law (i x) : (P i).p x = κ.p.expect ((fun j => (R j).p x) ∘ v i) := (z i x).symm
  have m : Mixture w P μ := by
    intro x
    simp only [law,a.average,h,← Finset.mul_sum,ProbDist.sum_eq_one,mul_one]
  refine ⟨P,m,z,?_⟩
  ext x d
  apply mul_left_cancel₀ (μ.pos x).ne'
  rw [m.push.observe_mass,← h,← a d (fun j => (R j).p x),compound_mass]
  apply ProbDist.expect_congr
  intro i
  by_cases e : t i = d
  · rw [ite_eq_left e,← law]
    refine Eq.trans ?_ ((P i).push_id x)
    simp [mass,e]
  simp [mass,e]

end Rati.Condensation.Law.Marginal.Marked
