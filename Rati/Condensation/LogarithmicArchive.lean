/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramEstimate
import Rati.Condensation.EmpiricalRate
import Rati.Condensation.HistogramArchive

/-!
# One archive, logarithmic total overhead at every fixed source

The table and the coefficient of the logarithm depend only on
the visible alphabet. The additive constant may depend on the
law. The same files retain the law-uniform square-root guarantee
and exact statistical reuse.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

theorem log_cover (d n : ℕ) : log (log (1 + (d+2:ℝ)^n)) ≤
    log (n+1:ℝ) + log (d+3:ℝ) := by
  let k : ℝ := d + 2
  have v : 1 ≤ k := by unfold k; linarith only [Nat.cast_nonneg (α:=ℝ) d]
  have p := zero_lt_one.trans_le v
  have l : log (1 + k^n) ≤ (n + 1 : ℝ) * (d + 3 : ℝ) := calc
    _ ≤ log (2*k^n) := log_le_log (by positivity) (by linarith only [one_le_pow₀ v (n:=n)])
    _ = log 2 + n * log k := by rw [log_mul two_ne_zero (pow_pos p n).ne',log_pow]
    _ ≤ _ := by
      have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) (Nat.cast_nonneg (α:=ℝ) n)
      unfold k at b ⊢
      linarith only [b,log_le_sub_one_of_pos zero_lt_two,Nat.cast_nonneg (α:=ℝ) n,
        Nat.cast_nonneg (α:=ℝ) d]
  have u := log_le_log (log_pos (lt_add_of_pos_right _ (pow_pos p n))) l
  rw [log_mul (by positivity) (by positivity)] at u
  unfold k at u
  exact u

def coefficient (d : ℕ) : ℝ := (d:ℝ) * (d + 2) + 2 * d + 1

theorem fee_bound (d n : ℕ) :
    fee d n ≤ coefficient d * log (n + 1 : ℝ) + (1 + log 3 + log (d + 3 : ℝ)) := by
  have u := log_cover d n
  simp only [fee,coding,Law.overhead,Cover.overhead,coefficient,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linarith only [u]

variable {E F X : Type} [Fintype E] [Fintype F] [Fintype X]

abbrev Tables (E : Type) [Fintype E] := (n : ℕ) → Sample E n → Label E n

/-- A single sequence of files, using the same histogram competition
as the uniform construction. -/
def Chosen (x : Bool → E → X) (s : Tables E) : Prop :=
  ∀ n, ∃ f : Sample E n → Fin n → Labels E, Selects (counts n) (words n x) f ∧ s n = file f

omit [Fintype X] in
theorem tables (x : Bool → E → X) : ∃ s, Chosen x s := by
  choose f h using fun n => select (Fin n → Labels E) (counts n) (words n x)
  exact ⟨fun n => file (f n),fun n => ⟨f n,h n,rfl⟩⟩

variable {s : Tables E} {x : Bool → E → X}

omit [Fintype X] in
theorem Chosen.keeps (h : Chosen x s) (n : ℕ) :
    Keeps x (s n) (allowance (Fintype.card E) n) := by
  obtain ⟨f,b,e⟩ := h n
  exact e.symm ▸ b.keeps

omit [Fintype X] in
theorem Chosen.estimate [Finite X] (h : Chosen x s) (μ : Law F) (p : F → E)
    (n : ℕ) [NeZero n] :
    objective (μ.iid n) (words n (fun i => x i ∘ p)) (s n ∘ word n p) ≤
      (μ.iid n).p.expect (benchmark (fun i => x i ∘ p)) + fee (Fintype.card E) n := by
  obtain ⟨f,b,e⟩ := h n
  rw [e]
  exact b.image μ p

omit [Fintype X] in
theorem Chosen.pointwise [Finite X] (h : Chosen x s) (μ : Law F) (p : F → E) :
    let y := fun i => x i ∘ p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, [NeZero n] →
      worst (μ.iid n) (words n y) (raw (words n y) (s n ∘ word n p)) ∈
        Icc (n * singleRate μ y) (n * singleRate μ y +
          min (allowance (Fintype.card E) n)
            (coefficient (Fintype.card E) * log (n + 1 : ℝ) + C)) := by
  intro y
  let d := Fintype.card E
  obtain ⟨a,_,b⟩ := empirical_rate μ y
  let c := a + (1 + log 3 + log (d+3:ℝ))
  refine ⟨max c 0,le_max_right _ _,fun n _ => ?_⟩
  obtain ⟨l,u⟩ := (h.keeps n).image μ p
  rw [add_min]
  refine ⟨l,le_min u ?_⟩
  rw [raw_worst]
  refine (h.estimate μ p n).trans ((add_le_add (b n) (fee_bound d n)).trans ?_)
  change _ ≤ n * singleRate μ y + (coefficient d * _ + max c 0)
  have m := le_max_left c 0
  unfold c at m ⊢
  linarith only [m]

variable {z : Tables (X × X)}

theorem Chosen.archive [Nonempty X] (h : Chosen (pair X) z) (n : ℕ) :
    Archive (z n) (allowance (Fintype.card (X × X)) n) := by
  refine ⟨(h.keeps n).reusable,fun μ y => ⟨raw_decodes _ _,?_⟩⟩
  have e : (fun i => pair X i ∘ reports y) = y := funext fun i => by cases i <;> rfl
  simpa only [e] using (h.keeps n).image μ (reports y)

theorem Chosen.logarithmic [Nonempty X] (h : Chosen (pair X) z) :
    let d := Fintype.card (X × X)
    ∀ {F : Type} [Fintype F] (μ : Law F) (x : Bool → F → X),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, [NeZero n] →
        let y := words n x
        let t := z n ∘ word n (reports x)
        worst (μ.iid n) y (raw y t) ∈ Icc (n * singleRate μ x)
          (n * singleRate μ x + coefficient d * log (n + 1 : ℝ) + C) := by
  intro d F _ μ x
  have e : (fun i => pair X i ∘ reports x) = x := funext fun i => by cases i <;> rfl
  have b := h.pointwise μ (reports x)
  rw [e] at b
  obtain ⟨C,c,g⟩ := b
  refine ⟨C,c,fun n _ => ⟨(g n).1,(g n).2.trans ?_⟩⟩
  rw [add_assoc]
  exact add_le_add le_rfl (min_le_right _ _)

/-- The choice of all files precedes the choice of source.
The logarithmic coefficient precedes it as well. -/
theorem logarithmic_archive (X : Type) [Fintype X] [Nonempty X] :
    let d := Fintype.card (X × X)
    ∃ z : Tables (X × X), (∀ n, Archive (z n) (allowance d n)) ∧
      ∀ {F : Type} [Fintype F] (μ : Law F) (x : Bool → F → X),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, [NeZero n] →
          let y := words n x
          let t := z n ∘ word n (reports x)
          worst (μ.iid n) y (raw y t) ∈ Icc (n * singleRate μ x)
            (n * singleRate μ x + coefficient d * log (n + 1 : ℝ) + C) := by
  intro d
  obtain ⟨z,h⟩ := tables (pair X)
  exact ⟨z,h.archive,h.logarithmic⟩

end Rati.Condensation.TwoReader.Histogram
