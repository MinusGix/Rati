/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTernaryUnique

/-!
# The nine-world experiments have a unique optimal shared partition
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

namespace Ternary
variable {hi : star.p ≤ n.p} {i c : Bool} {proj : E → Space}

private theorem prob_identifies {r t : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) {a d : Letter} (eq : prob r a = prob t d) :
    a = d := by
  rcases a with _|(_|_) <;> rcases d with _|(_|_) <;>
    first | rfl | simp only [prob] at eq; linarith [hr.1,hr.2,ht.1,ht.2]

theorem Projection.local_mass (h : Projection n μ x b hi i c proj)
    (e : Experiment n μ x b) (card : Fintype.card E = 9) (j : Bool) (w : E) :
    μ.mass (x j) (x j w) = prob (rate n i j) (report j (proj w)) := by
  have a : μ.mass (x j) (x j w) =
      μ.mass (report j ∘ proj) (report j (proj w)) :=
    Law.mass_congr fun v => (h.minimal e card).2 j v w
  rw [a,h.push.mass,marginal]
  rfl

/-- On nine worlds even the experiment alone identifies the optimal
flag table. The rates lie strictly below one half, so the three local
probabilities distinguish the three reports. -/
theorem Projection.rigid (h : Projection n μ x b hi i c proj)
    (e : Experiment n μ x b) (card : Fintype.card E = 9) {j d : Bool} {q : E → Space}
    (k : Projection n μ x b hi j d q) : i = j ∧ c = d ∧ proj = q := by
  have bound (l a) : rate n l a ∈ Ioo (0 : ℝ) (1 / 2) := by
    have lt : Risk.first n < Risk.second n := (pinScore_pinned n hi).biases.2.1
    refine ⟨(rate_mem n hi l a).1,?_⟩
    unfold rate
    split <;> linarith only [lt,Risk.small hi]
  have equal (a w) : report a (proj w) = report a (q w) :=
    prob_identifies (bound i a) (bound j a)
      ((h.local_mass e card a w).symm.trans (k.local_mass e card a w))
  have same : proj = q := funext fun w => Prod.ext (equal false w) (equal true w)
  subst q
  obtain ⟨w,hw⟩ := h.both i true
  have eq := (h.local_mass e card i w).symm.trans (k.local_mass e card i w)
  have mark : report i (proj w) = some true := by
    change fires (report i (proj w)) = true at hw
    rcases z : report i (proj w) with _|(_|_) <;> simp [z,fires] at hw; rfl
  rw [mark,prob,prob] at eq
  refine ⟨?_,(h.first_bit hw).symm.trans (k.first_bit hw),rfl⟩
  by_contra ne
  apply (pinScore_pinned n hi).biases.2.1.ne
  simpa [rate,ne] using eq

end Ternary

/-- The partition at a strictly post-transition noise is unique on a
smallest experiment. This also applies to all decodable records. -/
theorem Experiment.unique_smallest (e : Experiment n μ x b) (hi : star.p < n.p)
    (card : Fintype.card E = 9) {T : Type} {t : E → T}
    (hs : objective μ x s = optimum n) (ht : objective μ x t = optimum n) (w v) :
    s w = s v ↔ t w = t v := by
  obtain ⟨_,_,_,h,g⟩ := (e.optimal_iff_table hi).mp hs
  obtain ⟨_,_,_,k,f⟩ := (e.optimal_iff_table hi).mp ht
  obtain ⟨rfl,rfl,rfl⟩ := h.rigid e card k
  exact (g w v).trans (f w v).symm

end Rati.Condensation.NoisyParity.Refined
