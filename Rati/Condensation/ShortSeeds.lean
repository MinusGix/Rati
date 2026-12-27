/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordSurprise
import Rati.Condensation.HiddenSample

/-!
# Exact local sampling from a short word

The upper bound allows separate inspections of the input and output.
The lower bound in WordSurprise only tests the output word.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

variable {J D E : Type} [Fintype J] [Fintype D] [Fintype E]
    {σ : Law J} {κ : Law D} {τ : Law E} {m n r s k : ℕ}
    {f : (Fin m → J) → Fin n → D}

theorem SeparateTuples.outputs (h : SeparateTuples σ κ r s f) :
    Tuples (σ.iid m) f κ id s := by
  intro k j i a
  apply SameLaw.of_expect
  intro u
  have e := h ((view_card j).trans a) _ ((uses_view j).comp u)
    (s := ∅) (by simp) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one,ProbDist.expect_sub,ProbDist.expect_const,sub_eq_zero] at e
  have v : (κ.iid n).Push (κ.iid k) (view j) := tensor_view (fun _ => κ) i
  exact e.trans (v.mean u)

theorem SeparateTuples.map (h : SeparateTuples σ κ r s f) {g : D → E} (p : κ.Push τ g) :
    SeparateTuples σ τ r s (word n g ∘ f) := by
  intro A a u v
  have e := h a _ (v.word g)
  rw [← (p.iid n).mean u]
  exact e

/-- The seed length is at most a fixed multiple of r log(en/r),
uniformly over the word length and the inspection order. -/
def ShortSeeds (σ : Law J) (κ : Law D) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
    ∃ m : ℕ, (m : ℝ) ≤ A * inspectionSize n r ∧
      ∃ f : (Fin m → J) → Fin n → D, SeparateTuples σ κ r r f

theorem inspectionSize_mul (n r : ℕ) (p : 0 < k) :
    inspectionSize (n*k) (r*k) = k * inspectionSize n r := by
  have a : 0 < (k : ℝ) := Nat.cast_pos.mpr p
  rw [inspectionSize,inspectionSize,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ a.ne',mul_comm (r:ℝ),mul_assoc]

/-- A fixed number of letters can be combined into a new alphabet. -/
theorem ShortSeeds.block (h : ShortSeeds σ κ) (p : 0 < k)
    {g : (Fin k → D) → E} (q : (κ.iid k).Push τ g) : ShortSeeds σ τ := by
  obtain ⟨A,b,w⟩ := h
  refine ⟨A * k,by positivity, fun {n r} a l => ?_⟩
  have e : r ≤ r*k := Nat.le_mul_of_pos_right _ p
  obtain ⟨m,u,f,v⟩ := w (a.trans e) (Nat.mul_le_mul_right k l)
  rw [inspectionSize_mul n r p,← mul_assoc] at u
  exact ⟨m,u,_,(v.mono e le_rfl).group.map q⟩

theorem ShortSeeds.draw (h : ShortSeeds σ κ)
    {g : (Fin k → D) → E} (q : (κ.iid k).Push τ g) : ShortSeeds σ τ := by
  have a : (κ.iid (k+1)).Push (κ.iid k) (view (Fin.castSucc (n := k))) :=
    tensor_view (fun _ => κ) (Fin.castSucc_injective _)
  exact h.block (Nat.succ_pos _) (a.comp q)

/-- In particular a word can supply its own length in labels
at a positive inspection fraction. -/
theorem ShortSeeds.rate (h : ShortSeeds σ κ) :
    ∃ L : ℕ, 0 < L ∧ ∀ {n r : ℕ}, 1 ≤ r → L * r ≤ n →
      ∃ f : (Fin n → J) → Fin n → D, SeparateTuples σ κ r r f := by
  obtain ⟨A,b,w⟩ := h
  obtain ⟨δ,p,u⟩ := Metric.continuousAt_iff.mp
    (continuous_modulus.continuousAt (x := 0)) (1/A) (by positivity)
  obtain ⟨L,l⟩ := exists_nat_gt (1 / δ)
  have d : 0 < (L:ℝ) := lt_trans (by positivity) l
  have e := Nat.cast_pos.mp d
  refine ⟨L,e,fun {n r} a v => ?_⟩
  have y : r ≤ n := (Nat.le_mul_of_pos_left r e).trans v
  have c : 0 < (n:ℝ) := Nat.cast_pos.mpr (a.trans y)
  have t : (r:ℝ)/n < δ := by
    apply lt_of_le_of_lt (b := 1 / (L:ℝ))
    · rw [div_le_div_iff₀ c d,one_mul,mul_comm]
      exact_mod_cast v
    rw [div_lt_iff₀ d,mul_comm]
    exact (div_lt_iff₀ p).mp l
  have s := u (x := (r:ℝ)/n) (by
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)])
  rw [Real.dist_eq,modulus_zero,sub_zero] at s
  have q := (lt_div_iff₀ b).mp (lt_of_le_of_lt (le_abs_self _) s)
  obtain ⟨m,f,i⟩ := w a y
  rw [inspectionSize_eq (a.trans y),mul_comm A,mul_assoc] at f
  have z : (m:ℝ) ≤ n := f.trans (mul_le_of_le_one_right c.le q.le)
  obtain ⟨g,j⟩ := i
  exact j.extend (Nat.cast_le.mp z)

end Rati.Condensation.Law.Marginal
