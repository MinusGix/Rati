/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiseCover

/-!
# Where an improving record must spend entropy

Agreements contribute more than 0.08 nats to each singleton cost.
First prove the row inequality for a deterministic table.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Rise
open Real Set Weak Weak.FlagBound Weak.FlagBound.Check Rati.Learning

open RareEvent TwoReader

variable {I J S : Type} [Fintype I] [Fintype J] {n : Noise}

/-- The announcement surprise covers the Bernoulli surprise of
its being different from any fixed label. -/
theorem pays (x : Axis I) (y : Axis J) (s : I × J → S) (z : S) :
    Pays (away n x y s z) ((Axis.table n x y).charge s Prod.fst) := by
  classical
  let ρ := Axis.table n x y
  let D := away n x y s z
  rintro ⟨i,j⟩
  let r := if D.d (i,j) = 1 then D.freq i else 1 - D.freq i
  let t := fun w : I × J => (s w,w.1)
  have hp := ρ.mass_pos Prod.fst (i,j)
  have hq := ρ.mass_pos t (i,j)
  have le : ρ.mass t (s (i,j),i) ≤ ρ.mass Prod.fst i * r := by
    have h : r = (D.cond i).expect (fun k =>
        if D.d (i,j) = 1 then D.d (i,k) else 1 - D.d (i,k)) := by
      by_cases e : D.d (i,j) = 1 <;>
        simp [r,e,RareEvent.freq,ProbDist.expect_sub,ProbDist.expect_const]
    rw [h,show ρ.mass Prod.fst i = x.marginal.p i from Axis.fst n x y i,
      Law.mass,Fintype.sum_prod_type,Finset.sum_eq_single i]
    · rw [ProbDist.expect,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      by_cases e : s (i,k) = s (i,j)
      · by_cases f : s (i,j) = z <;>
          simp [ρ,t,e,f,D,away,cond_eq,Axis.table_apply,ratio,mul_assoc]
      have a := D.d_mem (i,k)
      rw [ite_eq_right (by simp [t,e])]
      exact mul_nonneg (x.marginal.p.nonneg _) (mul_nonneg ((D.cond i).nonneg k)
        (by split <;> [exact a.1; exact sub_nonneg.mpr a.2]))
    · exact fun i' _ ne => by simp [t,ne]
    · simp
  have pos := pos_of_mul_pos_right (hq.trans_le le) hp.le
  change 0 < r ∧ -log r ≤ log (ρ.mass Prod.fst i) - log (ρ.mass t (s (i,j),i))
  have step := log_le_log hq le
  rw [log_mul hp.ne' pos.ne'] at step
  exact ⟨pos,by simpa [t] using (show -log r ≤ log (ρ.mass Prod.fst (i,j).1) -
    log (ρ.mass t (t (i,j))) by linarith only [step])⟩

/-- A bound uniform in all row and column alphabets. -/
theorem table [Finite S] {x : Axis I} {y : Axis J} {s : I × J → S} {z : S}
    (h : Window n) (rare : 1 - (Axis.table n x y).mass s z ≤ 0.31)
    (cheap : Axis.cost n x y s ≤ 0.22) :
    let ρ := Axis.table n x y
    0.08 < ρ.p.expect (fun w =>
      (if x.bit w.1 = y.bit w.2 then 1 else 0) * ρ.charge s Prod.fst w) := by
  let D := away n x y s z
  have sm : D.mass ≤ 0.31 := (away_mass n x y s z).trans_le rare
  have c : Cells.contribution D.retained ≤ 0.22 := (joint_le n x y s z).trans cheap
  rw [Axis.cost,max_le_iff,max_le_iff] at cheap
  have a : D.singleton ≤ 0.22 := (singleton_le n x y s z).trans cheap.1.1
  have b : D.swap.singleton ≤ 0.22 := (swap_singleton_le n x y s z).trans cheap.1.2
  have l := width_bound_of_le D (by norm_num : (1 : ℝ) / 2 ≤ 0.545) sm a
  have r := width_bound_of_le D.swap (by norm_num : (1 : ℝ) / 2 ≤ 0.545)
    (D.mass_swap.trans_le sm) b
  exact covered D _ h (by push_cast; exact l) (by push_cast; exact r) sm (pays x y s z) a b c

end Rati.Condensation.NoisyParity.Masks.Rise
