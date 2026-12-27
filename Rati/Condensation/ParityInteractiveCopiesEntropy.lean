/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesModes

/-!
# How much each optional reply costs
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {m : Mode}

/-- Entropy of the optional answer conditional on a first hit. -/
def entropy (n : Noise) (m : Mode) :=
  match m with
  | .full | .stop => 0
  | .both => allowance n
  | .rare => binEntropy (n.p * rate n)
  | .heavy => binEntropy (n.p * (1-rate n))
  | .bit => binEntropy n.p
  | .split => binEntropy n.p + n.p * binEntropy (rate n)

/-- The first test determines the full reply, or leaves exactly
one local entropy constraint on a hit. -/
def Allowed (n : Noise) (m : Mode) :=
  (m = .full ∧ n.p ≤ switchNoise.p) ∨
    (m ≠ .full ∧ switchNoise.p ≤ n.p ∧ entropy n m ≤ allowance n)

theorem event_prob (ρ : Law Binary.Report) (i : Binary.Report) :
    ρ.mass (Binary.event i) true = ρ.p i := by simp [Law.mass,Binary.event]

theorem differs_prob (n : Noise) (μ : Law Bool) (i : Binary.Report) :
    (row n μ i).mass (differs i) true = n.p := by
  have h : μ.p true + μ.p false = 1 := by simpa using μ.p.sum_eq_one
  simp only [Law.mass,Fintype.sum_prod_type,Fintype.sum_bool,row_prob,differs]
  cases i.1 <;> simp [← mul_add,h]

/-- If the bit disagrees, disclosing the face is a further
binary answer on a branch of probability p. -/
theorem split_entropy (a : μ.p i.2 = rate n) :
    (row n μ i).H (probe i .split) = entropy n .split := by
  let ρ := row n μ i
  let d := differs i
  let u := Binary.event (Binary.mate i)
  have k (b : Bool) : ρ.mass (fun w => (u w,d w)) (true,b) =
      ρ.mass d b * (if b then rate n else 0) := by
    have t : d (Binary.mate i) = true := by simp [d,differs,Binary.mate]
    have e (w) : (u w,d w) = (true,b) ↔ w = Binary.mate i ∧ true = b := by
      simp only [Prod.mk.injEq,u,Binary.event,decide_eq_true_eq]
      exact and_congr_right fun z => by rw [z,t]
    cases b
    · simp [Law.mass,e]
    rw [show ρ.mass d true = n.p from differs_prob n μ i]
    simp [Law.mass,e,ρ,row_prob,Binary.mate,a]
  have h := ρ.given_binary u d (fun b => if b then rate n else 0) k
  have s : ρ.H (probe i .split) = ρ.H (fun w => (u w,d w)) :=
    ρ.H_congr (by simp [probe,u,d,and_comm])
  have p : ρ.mass d true = n.p := differs_prob n μ i
  rw [Law.given,ρ.H_binary,p,Fintype.sum_bool,p] at h
  simp only [Bool.false_eq_true,↓reduceIte,binEntropy_zero,mul_zero,add_zero] at h
  rw [s]
  change _ = binEntropy n.p + n.p * binEntropy (rate n)
  linarith only [h]

theorem probe_entropy (a : μ.p i.2 = rate n) (m : Mode) :
    (row n μ i).H (probe i m) = entropy n m := by
  let ρ := row n μ i
  have e (u : Binary.Report → Bool) : ρ.H (fun j => (u j,false)) =
      binEntropy (ρ.mass u true) := (ρ.H_congr (g := u) (by simp)).trans (ρ.H_binary u)
  cases m
  · exact ρ.H_const (false,false)
  · exact ρ.H_const (false,false)
  · exact (e (Binary.event i)).trans (by simp [ρ,event_prob,row_prob,a,entropy,allowance])
  · exact (e (Binary.event (Binary.mate i))).trans
      (by simp [ρ,event_prob,row_prob,Binary.mate,a,entropy])
  · exact (e (Binary.event (far i))).trans
      (by simp [ρ,event_prob,row_prob,far,Binary.mate,other,other_prob,a,entropy])
  · exact (e (differs i)).trans (congrArg binEntropy (differs_prob n μ i))
  exact split_entropy a

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
