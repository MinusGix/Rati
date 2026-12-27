/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductLaw

/-!
# Tests depending on a bounded number of letters

An error has zero small marginals if it integrates to zero
against every test of at most the specified number of letters.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Function

variable {n r : ℕ} {E V W : Type} {s t : Finset (Fin n)} {i : Fin n}
    {f : (Fin n → E) → V} {g : (Fin n → E) → W}

def Uses (s : Finset (Fin n)) (f : (Fin n → E) → V) :=
  ∀ ⦃x y⦄, (∀ i ∈ s, x i = y i) → f x = f y

theorem Uses.mono (a : Uses s f) (h : s ⊆ t) : Uses t f :=
  fun _ _ b => a fun j v => b j (h v)

theorem Uses.comp (a : Uses s f) (k : V → W) : Uses s (k ∘ f) :=
  fun _ _ b => congrArg k (a b)

theorem Uses.update_other (a : Uses s f) (h : i ∉ s) (x : Fin n → E) (v : E) :
    f (update x i v) = f x :=
  a fun j u => update_of_ne (show j ≠ i from fun d => h (d ▸ u)) _ _

theorem Uses.fix (a : Uses s f) (i : Fin n) (v : E) :
    Uses (s.erase i) (fun x => f (update x i v)) := by
  intro x y b
  apply a
  intro j u
  by_cases e : j = i
  · simp [e]
  rw [update_of_ne e,update_of_ne e,b j (Finset.mem_erase.mpr ⟨e,u⟩)]

theorem Uses.pair (a : Uses s f) (b : Uses s g) : Uses s (fun x => (f x,g x)) :=
  fun _ _ h => Prod.ext (a h) (b h)

theorem Uses.word {D : Type} (a : Uses s f) (z : D → E) : Uses s (f ∘ Law.word n z) :=
  fun _ _ h => a fun j v => congrArg z (h j v)

variable [Fintype E] {p : Fin n → Law E}
    {u v : (Fin n → E) → ℝ}

theorem Uses.avg (a : Uses s u) (p : Fin n → Law E) (i : Fin n) :
    Uses (s.erase i) (avg p i u) :=
  fun _ _ b => (p i).p.expect_congr fun z => a.fix i z b

theorem avg_idem (p : Fin n → Law E) (i : Fin n) (u : (Fin n → E) → ℝ) :
    avg p i (avg p i u) = avg p i u := by
  ext x
  simp only [avg,update_idem,ProbDist.expect_const]

def Centered (p : Fin n → Law E) (r : ℕ) (u : (Fin n → E) → ℝ) :=
  ∀ ⦃s : Finset (Fin n)⦄, s.card ≤ r → ∀ v : (Fin n → E) → ℝ, Uses s v →
    (tensor p).p.expect (fun x => u x * v x) = 0

theorem Centered.avg (h : Centered p r u) (i : Fin n) :
    Centered p r (avg p i u) := by
  intro s b f c
  rw [avg_adjoint]
  exact h (s.card_erase_le.trans b) _ (c.avg _ _)

theorem Centered.sub (h : Centered p r u) (k : Centered p r v) :
    Centered p r (fun x => u x - v x) := by
  intro s b f c
  simp only [sub_mul,ProbDist.expect_sub,h b f c,k b f c,sub_self]

theorem Centered.trivial (h : Centered p r u) (b : s.card ≤ r) (a : Uses s u) (x) :
    u x = 0 := by
  have c := h b u a
  have l := (Finset.sum_eq_zero_iff_of_nonneg
    (fun z _ => mul_nonneg ((tensor p).p.nonneg z) (mul_self_nonneg (u z)))).mp c x
    (Finset.mem_univ _)
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp l).resolve_left ((tensor p).pos _).ne')

theorem Uses.zero_of_avg (p : Fin n → Law E) (a : Uses s v) (h : i ∉ s)
    (b : ∀ x, Marginal.avg p i u x = 0) : (tensor p).p.expect (fun x => u x * v x) = 0 := by
  rw [← avg_expect p i,← (tensor p).p.expect_const 0]
  apply ProbDist.expect_congr
  intro x
  simp only [Marginal.avg,a.update_other h,ProbDist.expect_mul_const]
  exact (congrArg (· * v x) (b x)).trans (zero_mul _)

end Rati.Condensation.Law.Marginal
