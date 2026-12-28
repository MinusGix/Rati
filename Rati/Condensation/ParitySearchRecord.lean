/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchPlan
import Rati.Condensation.ParitySquareGate
import Rati.Condensation.ParityEventLaws

/-!
# From a price quote to decodable records

The same prescription works with any two independent masks supplying
the two cutoff probabilities. With uniform N-point laws it suffices
to compare each sampled integer to the corresponding cutoff.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

open TwoReader

variable {N : ℕ} {o : Plan N} {n : Noise} {U V : Type}

/-- Output the gate or the ordered pair of flags, never both flags. -/
def emit (useGate : Bool) (u : U → Bool) (v : V → Bool) (w : World U V) : Bool × Bool :=
  if useGate then (Masks.gate true (bits w),false) else priority u v w

/-- Mark precisely the first i outcomes of the uniform mask. -/
def mark (i : ℕ) (k : Fin N) := decide (k.val < i)

def Plan.message (o : Plan N) := emit o.useGate (mark (N := N) o.i) (mark (N := N) o.j)

theorem mark_mass [NeZero N] {i : ℕ} (h : i < N) :
    (uniform (Fin N)).mass (mark i) true = (rate N i : ℝ) := by
  let a : Fin N := ⟨i,h⟩
  have e : Finset.univ.filter (fun k : Fin N => k.val < i) = Finset.Iio a := by
    ext k
    simp [a,Fin.lt_def]
  suffices (∑ k : Fin N, if k.val < i then (N : ℝ)⁻¹ else 0) = i * (N : ℝ)⁻¹ by
    simpa [Law.mass,uniform,mark,rate,div_eq_mul_inv] using this
  rw [← Finset.sum_filter,e,Finset.sum_const,Fin.card_Iio,nsmul_eq_mul]

theorem emit_price [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {u : U → Bool} {v : V → Bool} (n : Noise)
    (x : μ.mass u true = o.x) (y : ν.mass v true = o.y) :
    worst (law n μ ν) obs (raw obs (emit o.useGate u v)) = o.price n := by
  rw [Plan.price,score]
  split
  · rename_i yes
    have g : GateShared id (emit o.useGate u v) := by
      refine ⟨true,fun w z => ?_⟩
      simp [emit,yes]
    rw [raw_worst]
    exact g.cost (law n μ ν).push_id
  rename_i no
  have e : emit o.useGate u v = priority u v := by funext w; simp [emit,no]
  rw [e,worst_eq,x,y]

/-- A binary law and a local test per reader suffice, including
when the prescription gives one reader a zero mark. -/
theorem Certified.binary (c : Certified n o) :
    ∃ (μ ν : Law Bool) (u v : Bool → Bool),
      μ.mass u true = o.x ∧ ν.mass v true = o.y ∧
      Decodes obs (raw obs (emit o.useGate u v)) ∧
      worst (law n μ ν) obs (raw obs (emit o.useGate u v)) = o.price n := by
  obtain ⟨μ,u,x⟩ := Weak.HasEvent.binary (unit c.below.x_mem)
  obtain ⟨ν,v,y⟩ := Weak.HasEvent.binary (unit c.below.y_mem)
  exact ⟨μ,ν,u,v,x,y,raw_decodes _ _,emit_price n x y⟩

theorem Certified.uniform_price [NeZero N] (c : Certified n o) :
    worst (law n (uniform (Fin N)) (uniform (Fin N))) obs (raw obs o.message) =
      o.price n := by
  obtain ⟨x,y⟩ := c.cutoffs (NeZero.pos N)
  exact emit_price n (mark_mass x) (mark_mass y)

end Rati.Condensation.NoisyParity.Masks.Priority.Search
