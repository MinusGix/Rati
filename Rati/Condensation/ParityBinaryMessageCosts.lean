/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMessages
import Rati.Condensation.ParityLocalRule
import Rati.Condensation.SplitLabel

/-!
# The three conditional entropy calculations

Splitting the priority label costs exactly the entropy of the new
test on the marked row, times the probability of that row.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool} {S : Type} {i : Report} {m : Mode} {b : Bool}

/-- Probability of the additional test given that the first report matched. -/
def testRate (p q : ℝ) (m : Mode) :=
  match m with
  | .priority => 0
  | .both => (1 - p) * q
  | .opposite => p * q

/-- Extra entropy of the refinement. -/
def extra (p q : ℝ) (m : Mode) := q / 2 * binEntropy (testRate p q m)

private def test (i : Report) (m : Mode) (w : World Bool Bool) : Bool :=
  decide (w.1 = i) && probe i m w.2

private theorem test_mass (n : Noise) (μ : Law Bool) (i : Report) (m : Mode) :
    (law n μ μ).mass (test i m) true =
      (law n μ μ).mass Prod.fst i * testRate n.p (μ.p i.2) m := by
  have e (v : Report) : (law n μ μ).mass (fun w => decide (w.1 = i) && decide (w.2 = v)) true =
      (law n μ μ).p (i,v) := by
    rw [Law.mass,Finset.sum_eq_single (i,v)]
    · simp
    · intro w _ ne
      rw [ite_eq_right]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact fun h => ne (Prod.ext h.1 h.2)
    simp
  rw [left_mass]
  cases m
  · simp [test,testRate,probe,Law.mass]
  · rw [show test i .both = (fun w => decide (w.1 = i) && decide (w.2 = i)) from rfl,
      e,law_apply]
    simp only [cell,testRate,ite_true]
    ring
  rw [show test i .opposite = (fun w => decide (w.1 = i) && decide (w.2 = mate i)) from rfl,
    e,law_apply]
  simp [cell,testRate,mate]
  ring

theorem split (n : Noise) (μ : Law Bool) (i : Report) (m : Mode) :
    let τ := law n μ μ
    let k := extra n.p (μ.p i.2) m
    τ.H (announce i m) = τ.H (announce i .priority) + k ∧
    τ.given (announce i m) Prod.fst = τ.given (announce i .priority) Prod.fst + k ∧
    τ.given (announce i m) Prod.snd = τ.given (announce i .priority) Prod.snd := by
  have part (w z : World Bool Bool) : announce i m w = announce i m z ↔
      announce i .priority w = announce i .priority z ∧ test i m w = test i m z := by
    by_cases a : w.1 = i <;> by_cases b : z.1 = i <;> simp [announce,probe,test,a,b]
  have reads : Function.FactorsThrough (test i m) (fun w => (announce i .priority w,w.2)) := by
    intro w z h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have e := (Prod.mk.inj a).1
    rw [test,test,e,b]
  have k := (law n μ μ).split_label (k := (true,false)) (i := i)
    (fun w => by by_cases h : w.1 = i <;> simp [announce,h,probe])
    (fun w => by simp [test]; tauto) (test_mass n μ i m) reads part
  rw [left_mass] at k
  exact k

def event (i v : Report) := decide (v = i)

theorem event_rate (μ : Law Bool) (i : Report) (b : Bool) :
    Local.onBit μ (event i) b = if b = i.1 then μ.p i.2 else 0 := by
  rw [Local.onBit,Law.mass,Finset.sum_eq_single i.2]
  · simp [event,Prod.ext_iff]
  · intro a _ ne
    simp [event,Prod.ext_iff,ne]
  simp

theorem priority_eq (i : Report) : announce i .priority = Local.flags (event i) (event i) := by
  funext w
  by_cases h : w.1 = i <;> simp [announce,Local.flags,Local.reply,probe,event,h]

private theorem initial (n : Noise) (μ : Law Bool) (i : Report) :
    let τ := law n μ μ
    let q := μ.p i.2
    τ.H (announce i .priority) = Priority.entropy n.p q q ∧
    τ.given (announce i .priority) Prod.fst = Priority.left n.p q q ∧
    τ.given (announce i .priority) Prod.snd = side n.p q := by
  have a := Axis.ofMask_push n μ μ
  dsimp only
  rw [priority_eq,← a.H,← a.given,← a.given]
  simp only [Function.comp_id,Local.H_eq,Local.given_left,Local.given_right,
    Local.rate_ofMask,event_rate]
  cases i.1 <;> simp [Local.messageH,Local.mass,Local.mix,Local.follow,Local.single,
    Priority.entropy,Priority.left,Priority.second,side] <;> ring_nf
  trivial

theorem message_costs (n : Noise) (μ : Law Bool) (i : Report) (m : Mode) :
    let τ := law n μ μ
    let q := μ.p i.2
    τ.H (announce i m) = Priority.entropy n.p q q + extra n.p q m ∧
    τ.given (announce i m) Prod.fst = Priority.left n.p q q + extra n.p q m ∧
    τ.given (announce i m) Prod.snd = side n.p q := by
  obtain ⟨h,l,r⟩ := split n μ i m
  obtain ⟨u,v,w⟩ := initial n μ i
  exact ⟨by rw [h,u],by rw [l,v],r.trans w⟩

end Rati.Condensation.NoisyParity.Masks.Binary
