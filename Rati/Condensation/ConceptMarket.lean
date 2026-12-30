/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConceptTransfer
import Rati.LogicalInduction.Evidence

/-!
# Which price relations are justified before an expression is settled?

Releasing the output difference of two words reveals a single feature direction.
A relation between fresh expressions has a finite, on-time certificate exactly
when their difference is in the released span and the proposed sign is correct.
This works even with infinitely many models or reports. One rational market
controls cumulative squared price discrepancies for every justified schedule
in a countable pool. The absolute orientation remains unknown.
-/

namespace Rati.Condensation.ConceptTransfer

open Rati.LogicalInduction Rati.LogicalInduction.MovingClaims Rati.LogicalInduction.Complete

variable {V Φ : Type*} [AddCommGroup V] [Module Bit V]

/-- A query asks whether two expressions agree (`sign = 0`) or are complementary. -/
structure Pair (Φ : Type*) where
  left : Φ
  right : Φ
  sign : Bit

namespace Pair

def test (q : Pair Φ) : Test Φ where
  terms := [(q.left, 1), (q.right, if q.sign = 0 then -1 else 1)]
  upper := bit q.sign
  weight := 1
  nonneg := zero_le_one

/-- Error when transporting the second price to the first using the claimed sign. -/
def residual (q : Pair Φ) (p : Φ → ℚ) : ℚ :=
  p q.left - (if q.sign = 0 then p q.right else 1 - p q.right)

theorem quote_sub (q : Pair Φ) (p : Φ → ℚ) :
    q.test.quote p - q.test.upper = q.residual p := by
  by_cases h : q.sign = 0 <;> simp [test, Test.quote, residual, bit, h] <;> ring

theorem flat (q : Pair Φ) : q.residual (fun _ => 1/2) = 0 := by
  unfold residual
  split <;> norm_num

theorem test_iff (q : Pair Φ) (a : Φ → Bit) :
    q.test.quote (fun x => bit (a x)) = q.test.upper ↔ a q.left - a q.right = q.sign := by
  have inj : Function.Injective bit := by
    intro x y
    rcases binary x with rfl | rfl <;> rcases binary y with rfl | rfl <;> simp [bit]
  rw [← sub_eq_zero, quote_sub, residual, sub_eq_zero]
  rcases binary q.sign with h | h
  · simp [h, inj.eq_iff, sub_eq_zero]
  · rw [h, ite_eq_right one_ne_zero, ← bit_add_one, inj.eq_iff, sub_eq_iff_eq_add, add_comm]

end Pair

/-- Keep raw expressions as the claim language. The additive representation
and the times at which directions are examined are supplied separately. -/
structure Lesson (V Φ : Type*) [AddCommGroup V] [Module Bit V] where
  encode : Φ → V
  truth : Rule V
  release : ℕ → Set V

namespace Lesson

variable (L : Lesson V Φ)

/-- Each report contains a direction and its observed bit. The code of the
acceptance predicate has no access to the teacher's hidden rule. -/
def evidence : Evidence (Bit × Rule V) Φ (V × Bit) where
  eval w x := bit (w.1 + w.2 (L.encode x))
  unit _ _ := by unfold bit; split <;> norm_num
  accepts r w := w.2 r.1 = r.2
  release d := {r | r.1 ∈ L.release d ∧ L.truth r.1 = r.2}

/-- A transcript of contrasts never identifies the starting bit. -/
theorem survives (b : Bit) : L.evidence.Survives (b, L.truth) :=
  fun _ _ h => h.2

theorem ambiguous (n : ℕ) (x : Φ) :
    ∃ w ∈ L.evidence.stream.atDay n, ∃ v ∈ L.evidence.stream.atDay n,
      L.evidence.eval w x ≠ L.evidence.eval v x := by
  have live (b : Bit) := L.evidence.stream.limit_subset n
    ((L.evidence.mem_limit _).mpr (L.survives b))
  refine ⟨_, live 0, _, live 1, ?_⟩
  change bit (0 + L.truth (L.encode x)) ≠ bit (1 + L.truth (L.encode x))
  rw [zero_add, add_comm, bit_add_one]
  unfold bit
  split <;> norm_num

def seen (n : ℕ) : Set V := {x | ∃ d ≤ n, x ∈ L.release d}

def direction (q : Pair Φ) := L.encode q.left - L.encode q.right

theorem models (n : ℕ) (w : Bit × Rule V) :
    w ∈ L.evidence.stream.atDay n ↔ report (L.seen n) w.2 = report (L.seen n) L.truth := by
  constructor
  · intro h
    funext v
    obtain ⟨d, hd, hv⟩ := v.property
    exact h (v, L.truth v) ⟨d, hd, hv, rfl⟩
  · rintro h ⟨x, b⟩ ⟨d, hd, hx, hb⟩
    exact (congrFun h ⟨x, d, hd, hx⟩).trans hb

theorem test_iff (q : Pair Φ) (w : Bit × Rule V) :
    q.test.quote (L.evidence.eval w) = q.test.upper ↔ w.2 (L.direction q) = q.sign := by
  have h := q.test_iff (fun x => w.1 + w.2 (L.encode x))
  simpa [evidence, direction] using h

/-- The learner can obtain a finite proof from the available reports, even
for infinite-dimensional vectors. The reverse direction constructs an
indistinguishable world in which an out-of-span sign prediction fails. -/
theorem identity_iff (n : ℕ) (q : Pair Φ) :
    Nonempty (L.evidence.Identity n q.test) ↔
      L.direction q ∈ Submodule.span Bit (L.seen n) ∧ L.truth (L.direction q) = q.sign := by
  classical
  constructor
  · rintro ⟨cert⟩
    have all (ψ : Rule V) (h : report (L.seen n) ψ = report (L.seen n) L.truth) :
        ψ (L.direction q) = q.sign :=
      (L.test_iff q (0, ψ)).mp (cert.valid _ ((L.models n (0, ψ)).mpr h))
    have good := all L.truth rfl
    refine ⟨?_, good⟩
    by_contra outside
    obtain ⟨δ, hδ⟩ := flip_of_outside outside
    have bad := all (L.truth + δ.val) ((versions (L.seen n) L.truth) δ).property
    rw [LinearMap.add_apply, good, hδ] at bad
    exact one_ne_zero (add_left_cancel (bad.trans (add_zero _).symm))
  · rintro ⟨h, good⟩
    obtain ⟨T, available, justified⟩ := Submodule.mem_span_finite_of_mem_span h
    refine ⟨⟨T.image (fun v => (v, L.truth v)), ?_, ?_⟩⟩
    · intro r hr
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨d, hd, issued⟩ := available hv
      exact ⟨d, hd, issued, rfl⟩
    · intro w hw
      have eq : report (T : Set V) w.2 = report (T : Set V) L.truth :=
        funext fun v => hw _ (Finset.mem_image_of_mem _ v.property)
      exact (L.test_iff q w).mpr (((report_eq_iff ..).mp eq _ justified).trans good)

/-- One market learns changing relations, including between unseen expressions.
The schedule and eligibility of all test dates are explicit. -/
theorem transfer_market [Countable Φ] (pool : ℕ → ℕ → Pair Φ) :
    ∃ P : LogicalInduction.Market Φ ℚ,
      IsLogicalInductorStream L.evidence.stream L.evidence.eval
        ((withTests completeEfficiencyClass
          (Test.paired (fun k n => (pool k n).test))).toTraderClass P) P ∧
      SatisfiesCompleteLIA L.evidence.stream L.evidence.eval P ∧
      ∀ k, (∀ n, L.direction (pool k n) ∈ Submodule.span Bit (L.seen n) ∧
        L.truth (L.direction (pool k n)) = (pool k n).sign) →
        ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1), ((pool k n).residual (P n))^2 ≤ C := by
  obtain ⟨P, li, core, losses⟩ := Evidence.equality_market (L.survives 0)
    (fun k n => (pool k n).test)
  refine ⟨P, li, core, fun k h => ?_⟩
  obtain ⟨C, bound⟩ := losses k fun n => (L.identity_iff n _).mpr (h n)
  refine ⟨C, fun N => ?_⟩
  simpa only [Pair.quote_sub, show ∀ q : Pair Φ, q.test.weight = 1 from fun _ => rfl, one_mul]
    using bound N

end Lesson

end Rati.Condensation.ConceptTransfer
