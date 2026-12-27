/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueTranscript
import Rati.Condensation.ParityDialogueRange
import Rati.Condensation.ParityDialogueJoint
import Rati.Condensation.ParityRiskPin

/-!
# Predicting both source bits from the conversation
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority TwoReader

variable {n : Noise} {q r : ℝ}

theorem Wins.readable (w : Wins n q r) : (1 - n.p) * q ≤ 1 - 2 * n.p := by
  rcases w with ⟨lo,rfl,_⟩|⟨_,p⟩
  · linarith only [lo,switch_small,(full_mem n).2,mul_pos n.pos (full_mem n).1]
  rcases lt_or_ge n.p star.p with lo|hi
  · linarith only [lo,star.hp.2,p.first_small,mul_pos n.pos p.first.1]
  rw [(p.joint_rates hi).1]
  exact Risk.readable hi

theorem Wins.second_better (w : Wins n q r) :
    Risk.rate n.p q r true < Risk.rate n.p q r false := by
  have l : q < r := by
    rcases w with ⟨_,rfl,rfl⟩|⟨_,p⟩
    · exact (full_unit n).2
    exact p.ordered
  rw [(Risk.formula _ _ _).1,(Risk.formula _ _ _).2]
  linarith only [mul_pos n.pos (sub_pos.mpr l)]

/-- With a full reply the two errors sum to the disagreement rate.
The second bit is uncertain only when the first mark fires. -/
theorem full_error (n : Noise) (q : ℝ) :
    Risk.rate n.p q 1 false = n.p * (1 - q / 2) ∧
    Risk.rate n.p q 1 true = n.p * q / 2 := by
  rw [(Risk.formula _ _ _).1,(Risk.formula _ _ _).2]
  constructor <;> ring

theorem full_better (n : Noise) (i : Bool) :
    Risk.rate n.p (fullRate n) 1 i < n.p := by
  cases i
  · rw [(full_error n _).1]
    linarith only [mul_pos n.pos (full_mem n).1]
  rw [(full_error n _).2]
  linarith only [mul_lt_mul_of_pos_left (full_unit n).2 n.pos,n.pos]

theorem Pin.worse (p : Pin n q r) (i : Bool) : n.p < Risk.rate n.p q r i := by
  rcases lt_or_ge n.p star.p with low|hi
  · have k := mul_pos (mul_pos (show 0 < 1 - n.p by linarith only [n.small])
      p.first.1) p.second.1
    cases i
    · rw [(Risk.formula _ _ _).1]
      linarith only [low,star.hp.2,p.first_small,p.second_small,k,mul_pos n.pos p.second.1]
    rw [(Risk.formula _ _ _).2]
    linarith only [low,star.hp.2,p.first_small,p.second_small,k,mul_pos n.pos p.first.1]
  rw [(p.joint_rates hi).1,(p.joint_rates hi).2]
  have e : n.p < Risk.pinned n true := by
    linarith only [Risk.worse_than_copy hi,Weak.corr_pos n]
  cases i
  · exact e.trans (Risk.better_second hi)
  exact e

variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}

/-- One rule is simultaneously Bayes optimal for both bits. The
reply rate alone determines which side of the copying error they
lie on. This statement includes arbitrary private slots. -/
theorem forecast (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (ex : Exchange proj (a Finset.univ)) (opt : worst ρ (fun i => obs i ∘ proj) a = value n) :
    ∃ q r, Wins n q r ∧ ρ.Predicts (fun i => parity i ∘ proj) (a Finset.univ) (Risk.rate n.p q r) ∧
      (∀ i, Risk.rate n.p q r i < n.p ↔ r = 1) ∧
      (∀ i, n.p < Risk.rate n.p q r i ↔ r < 1) := by
  obtain ⟨A,B,_,_,f,g,e⟩ := ex
  obtain ⟨q,r,w,h⟩ := ((optimal_records_iff push dec e).mp opt).1
  have m := Risk.predict_marked h w.unit.1.1.le w.unit.2.1.le w.readable
  refine ⟨q,r,w,(m.pull push).same (fun i j => (e i j).symm),?_⟩
  rcases w with ⟨_,rfl,rfl⟩|⟨_,p⟩
  · exact ⟨fun i => iff_of_true (full_better n i) rfl,
      fun i => iff_of_false (full_better n i).not_gt (lt_irrefl _)⟩
  exact ⟨fun i => iff_of_false (p.worse i).not_gt p.second.2.ne,
    fun i => iff_of_true (p.worse i) p.second.2⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
