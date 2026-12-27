/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteDraw
import Rati.Condensation.TaggedSignals

/-!
# The cost of a visible mixture index
-/

noncomputable section
namespace Rati.Condensation.Law.Draw
open Real Set Rati.Learning

variable {X : Type*} {A : Type} [Fintype A]

/-- Entropy of the positive index, including possible repetitions. -/
def cost (d : Draw X) := d.law.H id

theorem cost_bound (d : Draw X) : d.cost ≤ log d.size := d.law.H_card _

theorem cost_nonneg (d : Draw X) : 0 ≤ d.cost := d.law.H_nonneg _

theorem mix_cost_le (d q : Draw X) {a : ℝ} (h : a ∈ Ioo (0 : ℝ) 1) :
    (d.mix q h).cost ≤ log 2 + (a * d.cost + (1 - a) * q.cost) := by
  let w := TwoReader.toss a h
  let u := fun b : Bool => if b then d else q
  let p := fun b => (u b).law
  have v : (d.mix q h).cost = w.H id + w.p.expect (fun i => (u i).cost) :=
    w.tagged_H p (fun _ => id)
  rw [v]
  have e : w.H id ≤ log 2 := by simpa using w.H_card id
  have z : w.p.expect (fun i => (u i).cost) = a * d.cost + (1 - a) * q.cost := by
    simp [w,u,ProbDist.expect,TwoReader.toss]
  rw [z]
  exact add_le_add e le_rfl

theorem mix_cost (d q : Draw X) {a : ℝ} (h : a ∈ Ioo (0 : ℝ) 1) :
    (d.mix q h).cost ≤ log 2 + a * d.cost + q.cost := by
  linarith only [d.mix_cost_le q h,mul_nonneg h.1.le q.cost_nonneg]

theorem normalize (p : A → ℝ) {m : ℝ} (h : 0 < m) (l : ∀ x, 0 ≤ p x)
    (a : ∑ x, p x = m) :
    ∃ d : Draw A, ∀ f, m * d.eval f = ∑ x, p x * f x := by
  let q : ProbDist A ℝ := ⟨fun x => p x / m,fun x => div_nonneg (l x) h.le,by
    rw [← Finset.sum_div,a,div_self h.ne']⟩
  obtain ⟨d,_,w⟩ := of_prob q
  refine ⟨d,fun f => ?_⟩
  rw [w,ProbDist.expect,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [q,← mul_assoc,mul_div_cancel₀ _ h.ne']

end Rati.Condensation.Law.Draw
