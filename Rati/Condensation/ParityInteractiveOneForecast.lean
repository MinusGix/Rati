/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneLaws
import Rati.Condensation.ParityRiskFlags

/-!
# Predicting either bit from a single public message
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D} {q : ℝ} {f : World U V → S}

/-- Bayes error from the message alone. The speaker is indexed by
the same Boolean as its report. -/
def error (n : Noise) (j : Bool) (q : ℝ) (i : Bool) :=
  if i = j then (1 - q) / 2 else (1 - (1 - 2*n.p)*q) / 2

theorem bit_error (n : Noise) (j : Bool) : error n j 1 j = 0 ∧ error n j 1 (!j) = n.p := by
  cases j <;> simp [error]

/-- Entropy duality puts the partial width below the correlation,
even away from the region where that width is optimal. -/
theorem mark_lt_corr (n : Noise) : mark n < 1 - 2*n.p := by
  apply (mark_compare n (by constructor <;> linarith [n.pos,n.small])).2.mpr
  have e := Converse.concentrate_lt le_rfl (show (2:ℝ)⁻¹ ≤ 1 by norm_num)
    n.pos (by linarith [n.small]) (y := (1 - 2*n.p)/2) (by ring)
  rw [binEntropy_zero,zero_add,binEntropy_two_inv,add_comm] at e
  exact e

theorem mark_error (n : Noise) (j i : Bool) : n.p < error n j (mark n) i := by
  unfold error
  split <;> linarith only [mark_lt_corr n,mul_pos n.pos (mark_mem n).1]

theorem Test.forecast_left (n : Noise) (ν : Law V) (h : 0 ≤ q) (t : Test (Axis.ofMask μ) f q) :
    (law n μ ν).Predicts parity f (error n false q) := by
  obtain ⟨u,r,e⟩ := t
  let v := fun _ : Bool × V => false
  have z (i) : Local.rate (Axis.ofMask ν) v i = 0 := by simp [Local.rate,v,Law.mass]
  have b : Aligned q 0 (Local.rate (Axis.ofMask μ) u false) (Local.rate (Axis.ofMask μ) u true)
      (Local.rate (Axis.ofMask ν) v false) (Local.rate (Axis.ofMask ν) v true) := by
    rcases r with ⟨l,r⟩|⟨l,r⟩
    · exact .inl ⟨l,r,z _,z _⟩
    exact .inr ⟨l,r,z _,z _⟩
  obtain ⟨i,l,g⟩ := Risk.aligned_marks b
  have c : error n false q = Risk.rate n.p q 0 := by
    funext i
    cases i <;> simp [error,Risk.rate,Risk.firstGain,Risk.secondGain] <;> ring
  rw [c]
  exact (Risk.both_of_gain n l g h (by simp [Risk.secondGain])).same
    (by intro a b; simp [e,flags,Local.reply,v])

theorem Test.forecast_right (n : Noise) (μ : Law U) (h : 0 ≤ q)
    (t : Test (Axis.ofMask ν) (f ∘ Prod.swap) q) :
    (law n μ ν).Predicts parity f (error n true q) := by
  obtain ⟨v,r,e⟩ := t
  let u := fun _ : Bool × U => false
  have z (i) : Local.rate (Axis.ofMask μ) u i = 0 := by simp [Local.rate,u,Law.mass]
  have c : error n true q = Risk.rate n.p 0 q := by
    funext i
    cases i <;> simp [error,Risk.rate,Risk.firstGain,Risk.secondGain] <;> ring
  rw [c]
  refine Risk.predict_marked ⟨u,v,?_,?_⟩ le_rfl h (by linarith [n.small])
  · rcases r with ⟨l,r⟩|⟨l,r⟩
    · exact .inl ⟨z _,z _,l,r⟩
    exact .inr ⟨z _,z _,l,r⟩
  intro a b
  simpa [flags,Local.reply,u] using e a.swap b.swap

/-- At the switch a protocol revealing a bit and one doing worse
than copying on both bits have exactly the same price. -/
theorem forecast (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (sent : Public 1 proj (a Finset.univ))
    (opt : worst ρ (fun i => obs i ∘ proj) a = Interactive.price n 1) :
    ∃ j q, Best n q ∧ ρ.Predicts (fun i => parity i ∘ proj) (a Finset.univ) (error n j q) := by
  obtain ⟨S,f,k,m⟩ := sent
  obtain ⟨q,b,t|t⟩ := shared push dec k m opt
  · exact ⟨false,q,b,((t.forecast_left n ν b.mem.1).pull push).same (fun i j => (m i j).symm)⟩
  exact ⟨true,q,b,((t.forecast_right n μ b.mem.1).pull push).same (fun i j => (m i j).symm)⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
