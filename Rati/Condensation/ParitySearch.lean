/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchRecord
import Rati.Condensation.ParityFixedValue
import Rati.Condensation.ParityIrrational
import Rati.Condensation.RationalLaw

/-!
# A finite randomness budget for one-pair noisy parity

At any rational noise the interval has width at most 1/N nats. It
contains the optimum with unrestricted laws, the optimum on the given
uniform masks, and the actual cost of the returned prescription.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

open TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
  {n : Noise} {N : ℕ} {p : ℚ} {o : Plan N}

/-- Any two masks that supply the computed events can be used. -/
theorem Plan.fixed_le_price (n : Noise) (o : Plan N)
    (x : Weak.HasEvent μ o.x) (y : Weak.HasEvent ν o.y) :
    fixedValue n μ ν ≤ o.price n := by
  obtain ⟨u,a⟩ := x
  obtain ⟨v,b⟩ := y
  exact (fixed_le (law n μ ν).push_id (raw_decodes obs (emit o.useGate u v))).trans_eq
    (emit_price n a b)

/-- At rational noise above the crossing, even the best code on
prescribed rational laws falls strictly short. -/
theorem fixed_strict (rat : ¬ Irrational n.p) (high : star.p < n.p)
    (a : μ.Rational) (b : ν.Rational) : optimum n < fixedValue n μ ν := by
  have no {W : Type} [Fintype W] {σ : Law W} {t : ℝ} (r : σ.Rational)
      (h : Weak.HasEvent σ t) : ¬ Irrational t := by
    obtain ⟨u,rfl⟩ := h
    exact r.no_event _ _
  refine (fixed_bounds n μ ν).1.lt_of_ne fun eq => ?_
  have ir := Arithmetic.irrational_mark high.le rat
  rcases (fixed_eq_iff.mp eq.symm).resolve_left high.not_ge with ⟨l,r⟩|⟨l,r⟩
  · exact ir.elim (no a l) (no b r)
  exact ir.elim (no b l) (no a r)

def dice (n : Noise) (N : ℕ) [NeZero N] := law n (uniform (Fin N)) (uniform (Fin N))

/-- The complete certificate. Both readers compare against integer
cutoffs in the priority branch. Every mask value is kept in the
corresponding private slot for decoding. -/
theorem guarantee (sample : n.p = p) (N : ℕ) [NeZero N] :
    let o := plan p N
    let w := worst (dice n N) obs (raw obs o.message)
    let f := fixedValue n (uniform (Fin N)) (uniform (Fin N))
    Decodes obs (raw obs o.message) ∧
      (o.lo : ℝ) ≤ optimum n ∧ optimum n ≤ f ∧ f ≤ w ∧ w ≤ (o.hi : ℝ) ∧
      o.hi - o.lo ≤ 1 / (N : ℚ) := by
  have c := certified sample (NeZero.pos N)
  exact ⟨raw_decodes _ _,c.lo,(fixed_bounds n _ _).1,
    fixed_le (dice n N).push_id (raw_decodes _ _),c.uniform_price.trans_le c.hi,
    Plan.width _ (NeZero.pos N)⟩

/-- With k independent fair bits per reader the excess above the
unrestricted optimum is at most 2 to the minus k nats. -/
theorem fair_bits (sample : n.p = p) (k : ℕ) :
    let o := plan p (2^k)
    worst (dice n (2^k)) obs (raw obs o.message) - optimum n ∈ Icc 0 (unitError k) := by
  have c := certified sample (NeZero.pos (2^k))
  dsimp only
  rw [dice,c.uniform_price]
  exact ⟨sub_nonneg.mpr c.minimum,by simpa [unitError] using c.loss (NeZero.pos (2^k))⟩

theorem uniform_strict (sample : n.p = p) (high : star.p < n.p) (N : ℕ) [NeZero N] :
    optimum n < fixedValue n (uniform (Fin N)) (uniform (Fin N)) := by
  have rat : (uniform (Fin N)).Rational := by
    intro i
    exact ⟨1/(N : ℚ),by simp [uniform]⟩
  exact fixed_strict (fun k => k ⟨p,sample.symm⟩) high rat rat

/-- No finite run realizes equality above the crossing. -/
theorem strict_price (sample : n.p = p) (high : star.p < n.p) (N : ℕ) [NeZero N] :
    optimum n < (plan p N).price n := by
  have c := certified sample (NeZero.pos N)
  exact (uniform_strict sample high N).trans_le
    ((guarantee sample N).2.2.2.1.trans_eq c.uniform_price)

end Rati.Condensation.NoisyParity.Masks.Priority.Search
