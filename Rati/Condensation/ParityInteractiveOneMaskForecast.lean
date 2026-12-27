/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskRecords
import Rati.Condensation.ParityInteractiveOneMaskVote
import Rati.Condensation.ParityInteractiveOneForecast
import Rati.Condensation.ParityDialogueForecast

/-!
# When an extra reply divides the two prediction tasks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

open Local

variable {U E S : Type} [Fintype U] [Fintype E] {n : Noise} {μ : Law U}
  {u : Bool × U → Bool} {a b : Bool} {ρ : Law E} {proj : E → World U Unit}
  {Y : Finset Bool → Type} {x : (D : Finset Bool) → E → Y D} {d : ℕ}

/-- Three pairs of errors, using a separate Bayes decision for each target. -/
def errors (n : Noise) (a b : Bool) :=
  if a then Risk.rate n.p (width n) 1
  else if b then hitError n (width n) else OneWay.error n false (width n)

/-- Disagreement on a hit has this exact probability. -/
def conflict (n : Noise) (b : Bool) := if b then n.p * width n / 2 else 0

theorem conflict_pos (n : Noise) : 0 < conflict n true :=
  half_pos (mul_pos n.pos (width_mem n).1)

theorem miss_prediction (k : Pure (Axis.ofMask μ) u (width n)) :
    (law n μ (uniform Unit)).Predicts parity (record u true false)
      (Risk.rate n.p (width n) 1) := by
  let y := Axis.ofMask (uniform Unit)
  have r : Pure y Prod.fst 1 :=
    .inl ⟨(rate_zero y).mpr (fun _ e => e),(rate_one y).mpr (fun _ e => e)⟩
  have c : (1-n.p)*width n ≤ 1-2*n.p := by
    have z : width n ≤ OneWay.mark n := min_le_right _ _
    linarith only [z,OneWay.mark_lt_corr n,mul_pos n.pos (width_mem n).1]
  rw [miss_eq]
  have h := Dialogue.ordered_one _ y (s := flags u Prod.fst) k r (fun _ _ => Iff.rfl)
  exact Risk.predict_marked h (width_mem n).1.le zero_le_one c

theorem frontier (k : Pure (Axis.ofMask μ) u (width n)) (p : Allowed n a b) :
    (law n μ (uniform Unit)).ErrorFrontier parity (record u a b) (errors n a b)
      (conflict n b) := by
  rcases p with ⟨_,rfl,rfl⟩|⟨_,rfl⟩
  · exact (miss_prediction k).frontier
  cases b
  · have t : OneWay.Test (Axis.ofMask μ) (record u false false) (width n) := ⟨_,k,stop_eq u⟩
    exact (t.forecast_left n (uniform Unit) (width_mem n).1.le).frontier
  exact hit_frontier n k (width_mem n).1.le

/-- Every optimal shared record, including arbitrary extensions,
relabelings and finite conversations. A common Bayes decision exists
exactly when the second reader stays silent on a hit. -/
theorem forecast (push : ρ.Push (law n μ (uniform Unit)) proj)
    (dec : Decodes (fun i => obs i ∘ proj) x) (sent : Public d proj (x Finset.univ))
    (opt : worst ρ (fun i => obs i ∘ proj) x = value n) :
    ∃ a b, Allowed n a b ∧
      ρ.ErrorFrontier (fun i => parity i ∘ proj) (x Finset.univ)
        (errors n a b) (conflict n b) ∧
      (ρ.Predicts (fun i => parity i ∘ proj) (x Finset.univ) (errors n a b) ↔ b = false) := by
  obtain ⟨T,s,t,e⟩ := sent
  obtain ⟨u,a,b,k,p,f⟩ := ((records_iff push dec t e).mp opt).1
  have h := ((frontier k p).pull push).same (t := x Finset.univ)
    (fun w z => ((e _ _).trans (f _ _)).symm)
  refine ⟨a,b,p,h,h.predicts_iff.trans ?_⟩
  cases b
  · exact iff_of_true rfl rfl
  exact iff_of_false (conflict_pos n).ne' (by decide)

/-- On both silent and hit-only branches even separate Bayes decisions
do worse than copying. On the full-reply branch both do better. -/
theorem comparison (p : Allowed n a b) (i : Bool) :
    (errors n a b i < n.p ↔ a = true) ∧ (n.p < errors n a b i ↔ a = false) := by
  rcases p with ⟨l,rfl,rfl⟩|⟨h,rfl⟩
  · have t : errors n true false i < n.p := by
      simpa [errors,before l] using Dialogue.full_better n i
    exact ⟨iff_of_true t rfl,iff_of_false t.not_gt (by decide)⟩
  have t : n.p < errors n false b i := by
    cases b
    · simpa [errors,after h] using OneWay.mark_error n false i
    simp only [errors,Bool.false_eq_true,ite_false,ite_true,hitError,after h]
    split <;> linarith only [OneWay.mark_lt_corr n,mul_pos n.pos (OneWay.mark_mem n).1]
  exact ⟨iff_of_false t.not_gt (by decide),iff_of_true t rfl⟩

/-- A hit-only reply improves the best prediction of the second
bit. Using one common guess, the best sum stays the same, while
the better minimax choice equalizes the errors. -/
theorem hit_effect (h : switchNoise.p ≤ n.p) (k : Pure (Axis.ofMask μ) u (width n)) :
    let ρ := law n μ (uniform Unit)
    let r := record u false true
    let e := errors n false false
    let δ := conflict n true
    ρ.BayesErrors parity r (fun i => e i - if i then δ else 0) ∧
    IsLeast (range fun d => ρ.error (parity false) r d + ρ.error (parity true) r d)
      (e false + e true) ∧
    IsLeast (range fun d => max (ρ.error (parity false) r d) (ρ.error (parity true) r d))
      (e true - δ) := by
  have a := frontier k (a := false) (b := true) (.inr ⟨h,rfl⟩)
  have f : errors n false true = fun i => errors n false false i -
      if i then conflict n true else 0 := by
    funext i
    cases i <;> simp [errors,hitError,conflict,OneWay.error]
    ring
  rw [f] at a
  refine ⟨a.errors,?_,?_⟩
  · convert a.sum using 1
    simp
    ring
  convert a.minimax using 1
  have p := conflict_pos n
  have g : errors n false false true = errors n false false false + 2 * conflict n true := by
    simp [errors,OneWay.error,conflict]
    ring
  rw [g]
  simp only [Bool.false_eq_true,ite_false,ite_true,sub_zero]
  have t (x : ℝ) : x + 2 * conflict n true - conflict n true = x + conflict n true := by ring
  rw [t,max_eq_right (le_add_of_nonneg_right p.le),min_eq_left (le_add_of_nonneg_right p.le),
    max_self]

/-- All three choices can be optimal on a single binary law with
the same first public mark. -/
theorem same_source :
    ∃ (μ : Law Bool) (u : Bool × Bool → Bool), ∀ a b, ¬ (a = true ∧ b = true) →
      Transcript 2 (record u a b) ∧
      maxExcess (raw switchNoise μ (record u a b)) = value switchNoise ∧
      (law switchNoise μ (uniform Unit)).ErrorFrontier parity (record u a b)
        (errors switchNoise a b) (conflict switchNoise b) := by
  obtain ⟨μ,h⟩ := Weak.HasEvent.binary (width_unit_mem switchNoise)
  obtain ⟨_,u,k,_⟩ := OneWay.exists_test Unit h
  refine ⟨μ,u,fun a b c => ?_⟩
  have p : Allowed switchNoise a b := by
    cases a
    · exact .inr ⟨le_rfl,rfl⟩
    exact .inl ⟨le_rfl,rfl,by simpa using c⟩
  have f : Form switchNoise μ (record u a b) := ⟨_,_,_,k,p,fun _ _ => Iff.rfl⟩
  exact ⟨f.two,f.price,frontier k p⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
