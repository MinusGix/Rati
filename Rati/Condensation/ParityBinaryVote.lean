/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMessageCosts
import Rati.Condensation.ParityRiskFlags

/-!
# What does the fourth label tell a predictor?

Relative to priority, just one cell changes label. Its signed mass
gives the full change in loss for any decision rule.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Priority.Diagonal Risk Rati.Learning

variable {n : Noise} {μ : Law Bool} {i : Report} {m : Mode}

def signedMass (p q : ℝ) (m : Mode) (j : Bool) :=
  match m with
  | .priority => 0
  | .both => (1 - p) * q ^ 2 / 2
  | .opposite => if j then -(p * q ^ 2 / 2) else p * q ^ 2 / 2

open Classical in
private theorem vote_diff (b a c d : Bool) :
    @ite ℝ (a = c) (Classical.propDecidable _) 0 1 -
      @ite ℝ (a = d) (Classical.propDecidable _) 0 1 =
      (if a = b then 1 else -1) * (vote b d - vote b c) := by
  cases b <;> cases a <;> cases c <;> cases d <;> norm_num [vote]

private theorem changed (n : Noise) (μ : Law Bool) (i : Report) (m : Mode)
    (v : Report) (pr : ∀ u, probe i m u = decide (u = v)) (j : Bool) (d : Bool × Bool → Bool) :
    let τ := law n μ μ
    τ.error (parity j) (announce i .priority) d - τ.error (parity j) (announce i m) d =
      τ.p (i,v) * (if parity j (i,v) = i.1 then 1 else -1) *
        (vote i.1 (d (true,true)) - vote i.1 (d (true,false))) := by
  dsimp only
  rw [Law.error,Law.error,ProbDist.expect,ProbDist.expect,← Finset.sum_sub_distrib,
    Finset.sum_eq_single (i,v)]
  · rw [← mul_sub,vote_diff i.1]
    have a : announce i .priority (i,v) = (true,false) := by simp [announce,probe]
    have b : announce i m (i,v) = (true,true) := by simp [announce,pr]
    rw [a,b,mul_assoc]
  · rintro ⟨x,y⟩ _ ne
    have a : announce i .priority (x,y) = announce i m (x,y) := by
      by_cases h : x = i
      · have l : y ≠ v := fun e => ne (Prod.ext h e)
        simp [announce,h,pr,l,show probe i .priority y = false from rfl]
      simp [announce,h]
    rw [a,sub_self]
  simp

theorem split_error (n : Noise) (μ : Law Bool) (i : Report) (m : Mode) (j : Bool)
    (d : Bool × Bool → Bool) :
    let τ := law n μ μ
    τ.error (parity j) (announce i .priority) d - τ.error (parity j) (announce i m) d =
      signedMass n.p (μ.p i.2) m j *
        (vote i.1 (d (true,true)) - vote i.1 (d (true,false))) := by
  dsimp only
  cases m
  · simp [signedMass]
  · rw [changed n μ i .both i (fun _ => rfl),law_apply]
    congr 1
    cases j <;> simp [parity,cell,signedMass] <;> ring
  rw [changed n μ i .opposite (mate i) (fun _ => rfl),law_apply]
  congr 1
  cases j <;> simp [parity,cell,signedMass,mate] <;> ring

theorem vote_rule (n : Noise) (μ : Law Bool) (i : Report) (m : Mode) (j : Bool)
    (d : Bool × Bool → Bool) :
    let q := μ.p i.2
    let a := firstGain n.p q j
    let b := secondGain n.p q q j
    let c := signedMass n.p q m j
    let v := vote i.1 ∘ d
    (law n μ μ).error (parity j) (announce i m) d =
      1 / 2 - (a - c) * (v (true,false) - v (false,false)) -
        b * (v (false,true) - v (false,false)) - c * (v (true,true) - v (false,false)) := by
  have mark : Marks μ (event i) i.1 (μ.p i.2) := event_rate μ i
  have h := split_error n μ i m j d
  dsimp only at h
  rw [priority_eq,Risk.rule n mark mark] at h
  dsimp only [Function.comp_apply]
  linarith only [h]

end Rati.Condensation.NoisyParity.Masks.Binary
