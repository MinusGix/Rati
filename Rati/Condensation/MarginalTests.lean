/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CoordinateTests

/-!
# A polynomial list of tests for all small marginals

It suffices to enumerate subsets of size min(n,r) once each.
Using ordered tuples with repetition would lose a factor of r!
in the sparse list bounds.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Function

variable {n r : ℕ} {E V : Type} {s : Finset (Fin n)}

def view (j : Fin r → Fin n) (x : Fin n → E) : Fin r → E := x ∘ j

abbrev Positions (n r : ℕ) := {s : Finset (Fin n) // s.card = min n r}

def positions (s : Positions n r) := s.val.orderEmbOfFin s.property

theorem Uses.tuple [Nonempty V] {f : (Fin n → E) → V}
    (u : Uses s f) (a : s.card ≤ r) :
    ∃ (t : Positions n r) (g : (Fin (min n r) → E) → V), f = g ∘ view (positions t) := by
  have b : s.card ≤ n := s.card_le_univ.trans_eq (Fintype.card_fin n)
  obtain ⟨t,l,_,e⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
    (le_min b a) (by simp)
  refine ⟨⟨t,e⟩,(factorsThrough_iff _).mp ?_⟩
  intro x y h
  apply u
  intro i v
  have m : i ∈ Set.range (positions (r := r) ⟨t,e⟩) := by
    rw [positions,Finset.range_orderEmbOfFin]
    exact l v
  obtain ⟨j,rfl⟩ := m
  exact congrFun h j

theorem uses_view (j : Fin r → Fin n) :
    Uses (Finset.univ.image j) (view (E := E) j) :=
  fun _ _ h => funext fun i => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem view_card (j : Fin r → Fin n) : (Finset.univ.image j).card ≤ r :=
  Finset.card_image_le.trans (by simp)

abbrev Queries (E : Type) (n r : ℕ) := Positions n r × (Fin (min n r) → E)

open Classical in
def test (k : Queries E n r) (x : Fin n → E) : ℝ := if view (positions k.1) x = k.2 then 1 else 0

theorem test_uses (k : Queries E n r) :
    Uses (Finset.univ.image (positions k.1)) (test k) := by
  intro x y h
  unfold test
  rw [uses_view (positions k.1) (x := x) (y := y) h]

variable [Fintype E] {p q : (Fin n → E) → ℝ}

/-- Equality of moments up to order r. Signed weights are allowed. -/
def Agree (r : ℕ) (p q : (Fin n → E) → ℝ) :=
  ∀ ⦃s : Finset (Fin n)⦄, s.card ≤ r → ∀ v : (Fin n → E) → ℝ, Uses s v →
    ∑ x, p x * v x = ∑ x, q x * v x

theorem Agree.of_tests (h : ∀ k : Queries E n r,
    ∑ x, p x * test k x = ∑ x, q x * test k x) : Agree r p q := by
  classical
  intro s a f u
  obtain ⟨j,g,rfl⟩ := u.tuple a
  have e (w : (Fin n → E) → ℝ) :
      ∑ x, w x * (g ∘ view (positions j)) x = ∑ y, (∑ x, w x * test (j,y) x) * g y := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (min n r) → E)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [test,mul_ite,ite_mul]
  rw [e,e q]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * g i) (h (j,i))

theorem Agree.total (h : Agree r p q) : ∑ x, p x = ∑ x, q x := by
  simpa using h (s := ∅) (by simp) (fun _ => 1) (fun _ _ _ => rfl)

theorem Agree.sub_centered {μ : Law E} (h : Agree r p q) :
    Centered (fun _ => μ) r (fun x => (p x - q x) / (μ.iid n).p x) := by
  intro s a f u
  rw [tensor_const,ProbDist.expect]
  simp only [← mul_assoc,mul_div_cancel₀ _ ((μ.iid n).pos _).ne',sub_mul,
    Finset.sum_sub_distrib,h a _ u,sub_self]

end Rati.Condensation.Law.Marginal
