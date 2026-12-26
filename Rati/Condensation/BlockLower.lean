/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockUpper
import Rati.Condensation.WordChain
import Rati.Condensation.ObservationLaw

/-!
# Single-position converse to the finite covering bound

The lower bound is exact for every block size. It uses the same
observation law and minimax objective as the one-pair analysis.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E F X B : Type} [Fintype E] [Fintype F]
    (μ : Law E) (x : Bool → E → X)

/-- Tension values of finite auxiliary descriptions extending the pair.
Only the auxiliary space needs to be finite. -/
def auxiliaryValues : Set ℝ :=
  {t | ∃ (F : Type) (_ : Fintype F) (ν : Law F) (p : F → E)
    (B : Type) (q : F → B), ν.Push μ p ∧ tension ν (fun i => x i ∘ p) q = t}

/-- The infimum of the largest coordinate of tension. -/
def singleRate := sInf (auxiliaryValues μ x)

theorem values_nonempty : (auxiliaryValues μ x).Nonempty :=
  ⟨_,E,inferInstance,μ,id,Unit,fun _ => (),μ.push_id,rfl⟩

theorem values_nonneg : 0 ∈ lowerBounds (auxiliaryValues μ x) := by
  rintro _ ⟨F,inst,ν,p,B,q,_,rfl⟩
  exact tension_nonneg _ _ _

theorem values_bdd : BddBelow (auxiliaryValues μ x) := ⟨0,values_nonneg μ x⟩

theorem singleRate_nonneg : 0 ≤ singleRate μ x :=
  le_csInf (values_nonempty μ x) (values_nonneg μ x)

variable {μ} {ν : Law F}

theorem singleRate_le {p : F → E} (push : ν.Push μ p) (q : F → B) :
    singleRate μ x ≤ tension ν (fun i => x i ∘ p) q :=
  csInf_le (values_bdd μ x) ⟨F,inferInstance,ν,p,B,q,push,rfl⟩

/-- Any block label produces a single-position auxiliary whose tension
is bounded by the block tension per letter. The only extra information
needed is the sampled index and the pair of pasts. -/
theorem sampled_statistics {n : ℕ} [NeZero n] {p : F → Fin n → E} (push : ν.Push (μ.iid n) p)
    (s : F → B) :
    let proj := fun w : F × Fin n => p w.1 w.2
    let t := sampledHistory (fun i w => reports x (p w i)) s
    (ν.prod (position n)).Push μ proj ∧
      (∀ i, n * (ν.prod (position n)).given (x i ∘ proj) t ≤
        ν.given (words n x i ∘ p) s) ∧
      n * meanHelp (ν.prod (position n)) (fun i => x i ∘ proj) t ≤
        meanHelp ν (fun i => words n x i ∘ p) s ∧
      n * tension (ν.prod (position n)) (fun i => x i ∘ proj) t ≤
        tension ν (fun i => words n x i ∘ p) s := by
  let ρ := ν.prod (position n)
  let z := fun i w => reports x (p w i)
  let t := sampledHistory z s
  let proj := fun w : F × Fin n => p w.1 w.2
  let y := fun i => x i ∘ proj
  let u := fun i => words n x i ∘ p
  have k : ρ.Push μ proj :=
    ν.sample_push (fun i w => p w i) (fun i => push.comp (μ.iid_at n i))
  have marginal (i : Bool) : n * ρ.H (y i) = ν.H (u i) := by
    rw [show ρ.H (y i) = μ.H (x i) from k.H (x i)]
    exact ((push.H (word n (x i))).trans (μ.iid_H n (x i))).symm
  have joint : n * ρ.H (reports y) = ν.H (reports u) := by
    rw [show ρ.H (reports y) = μ.H (reports x) from k.H (reports x)]
    exact ((push.H (reports (words n x))).trans (reports_words μ x n)).symm
  have cond : n * ρ.given (reports y) t = ν.given (reports u) s := by
    refine (ν.sampled_chain z s).trans ?_
    rw [given,given]
    apply congrArg (· - ν.H s)
    apply ν.H_congr
    intro a b
    simp only [Prod.mk.injEq]
    exact and_congr (word_pair_iff n (x false) (x true) (p a) (p b)) Iff.rfl
  have common : n * commonRate ρ y t = commonRate ν u s := by
    rw [commonRate,commonRate,mul_sub,joint,cond]
  have l : n * ρ.given (y false) t ≤ ν.given (u false) s :=
    ν.sampled_le z s (y := fun i w => x false (p w i))
      (fun _ _ _ e => congrArg Prod.fst e)
  have r : n * ρ.given (y true) t ≤ ν.given (u true) s :=
    ν.sampled_le z s (y := fun i w => x true (p w i))
      (fun _ _ _ e => congrArg Prod.snd e)
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have priv (i) : n * ρ.given (y i) t ≤ ν.given (u i) s := by cases i; exacts [l,r]
  refine ⟨k,priv,?_,?_⟩
  · change n * meanHelp ρ y t ≤ meanHelp ν u s
    simp only [meanHelp,help_rate]
    linarith only [marginal false,marginal true,l,r,common]
  change n * tension ρ y t ≤ tension ν u s
  rw [mul_comm,← le_div_iff₀ pos,tension_le_iff]
  obtain ⟨a,b,c⟩ := (tension_le_iff ν u s).mp (le_refl _)
  exact ⟨(le_div_iff₀ pos).mpr (by linarith only [marginal false,l,common,a]),
    (le_div_iff₀ pos).mpr (by linarith only [marginal true,r,common,b]),
    (le_div_iff₀ pos).mpr (by linarith only [joint,l,r,common,c])⟩

theorem sampled_tension {n : ℕ} [NeZero n] {p : F → Fin n → E} (push : ν.Push (μ.iid n) p)
    (s : F → B) :
    let proj := fun w : F × Fin n => p w.1 w.2
    let t := sampledHistory (fun i w => reports x (p w i)) s
    (ν.prod (position n)).Push μ proj ∧
      n * tension (ν.prod (position n)) (fun i => x i ∘ proj) t ≤
        tension ν (fun i => words n x i ∘ p) s := by
  obtain ⟨h,_,_,c⟩ := sampled_statistics x push s
  exact ⟨h,c⟩

/-- The usual scalar lower bound follows by forgetting the sampled
auxiliary and keeping only its cost. -/
theorem tensor_lower {n : ℕ} [NeZero n] {p : F → Fin n → E} (push : ν.Push (μ.iid n) p)
    (s : F → B) :
    n * singleRate μ x ≤ tension ν (fun i => words n x i ∘ p) s := by
  obtain ⟨k,h⟩ := sampled_tension x push s
  exact (mul_le_mul_of_nonneg_left (singleRate_le x k _) (Nat.cast_nonneg n)).trans h

variable (μ)

/-- The lower bound applies to every finite extension and every
decodable encoder through the existing minimum theorem. -/
theorem block_lower (n : ℕ) : n * singleRate μ x ≤ blockValue μ x n := by
  rcases eq_or_ne n 0 with rfl|pos
  · rw [Nat.cast_zero,zero_mul]
    exact (μ.iid 0).bestExcess_nonneg _
  have : NeZero n := ⟨pos⟩
  obtain ⟨F,inst,ν,p,B,s,_,h,_,e⟩ := minimum (μ.iid n) (words n x)
  rw [raw_worst] at e
  exact (tensor_lower x h s).trans ((tension_le _ _ _).trans_eq e)

end Rati.Condensation.TwoReader
