/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderSupport
import Rati.Condensation.ParityOrderCompact
import Rati.Condensation.ConditionalPeak
import Rati.Condensation.SubsetAverage

/-!
# A price gap for independence on a positive fraction of the block

The bound is uniform in the message alphabet and the refinement.
Averaging over translates controls all one-letter defects at once.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    {Y : Type} {y : Bool → F → Y}
    {τ ε C : ℝ}

theorem bound [NeZero n] (t : 0 < τ) (c : 0 < C)
    (d : ∀ q ∈ Seed.weights State,
      common p - ε ≤ mean (square p) q + C * defect p q ∧
      common p - ε + margin p ≤ Local.peak (square p) q + C * defect p q)
    (b : A.card < r) (k : τ * n ≤ A.card)
    (a : Local.Independent ν z s r)
    (h : ν.Push ((square p).iid n) z)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    n * (τ * margin p - ε) ≤
      (2 * price p / (2 * price p - 1) + C / τ) * (objective ν y s - n * binaryRate p.p) := by
  let Δ := objective ν y s - n * binaryRate p.p
  let V := ∑ i, single p ν (fresh z i) s
  obtain ⟨m,l⟩ := bills p h f g s
  have w : A.card * V ≤ n * Δ := translate_bound _ A fun T e =>
    (whole_add p a (e.trans_le b.le)).symm.trans_le ((whole_le p T).trans m)
  have v : 0 ≤ V := Finset.sum_nonneg fun _ _ => single_nonneg _ _ _ _
  have u : V ≤ Δ / τ := by
    apply (le_div_iff₀' t).mpr
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n)
    linarith only [w,mul_le_mul_of_nonneg_right k v]
  have j := a.entropy b h (defect p) (common p - ε) (margin p) C
    (fun q o => (d q o).1) (fun q o => (d q o).2)
  simp only [post,single_eq] at j
  have l' : ν.H s - n * common p ≤ 2 * price p / (2 * price p - 1) * Δ := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' (coeff_pos p)).mpr
      ((le_add_of_nonneg_left (total_nonneg p)).trans l)
  have u' : C * V ≤ C / τ * Δ := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left u c.le
  change _ ≤ ν.H s + C * V at j
  dsimp only [Δ] at l' u'
  linarith only [j,mul_le_mul_of_nonneg_right k (margin_pos p).le,l',u']

/-- Even if the local posteriors can vary from position to position
and there is no prescribed public channel, exact conditional independence
on a positive fraction has a strictly positive cost per pair. -/
theorem rigidity (t : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n → τ * n ≤ r →
      ∀ {F S Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → State}
        {s : F → S} {y : Bool → F → Y},
      ν.Push ((square p).iid n) z →
      (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) →
      info ν y ≤ info ((square p).iid n) (words n read) →
      Local.Independent ν z s r → n * (binaryRate p.p + η) ≤ objective ν y s := by
  let α := τ / 2
  have hα : 0 < α := half_pos t
  let ε := α * margin p / 2
  have he : 0 < ε := half_pos (mul_pos hα (margin_pos p))
  obtain ⟨C,c,d⟩ := comparison p he
  let W := 2 * price p / (2 * price p - 1) + C / α
  have w : 0 < W :=
    add_pos (div_pos (mul_pos zero_lt_two (price_pos p)) (coeff_pos p)) (div_pos c hα)
  have l : 0 < α * margin p - ε := by unfold ε at *; linarith only [he]
  refine ⟨(α * margin p - ε) / W,div_pos l w,?_⟩
  intro n r k b u F S Y _ ν z s y h f g a
  have : NeZero n := ⟨by omega⟩
  obtain ⟨A,_,e⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n))
    (show r - 1 ≤ _ by simpa using (show r - 1 ≤ n by omega))
  have j : α * n ≤ A.card := by
    rw [e,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    have k' : (2 : ℝ) ≤ r := by exact_mod_cast k
    unfold α
    linarith only [u,k']
  have v := bound p hα c d (show A.card < r by omega) j a h f g
  rw [mul_add,← mul_div_assoc,add_comm,← le_sub_iff_add_le]
  exact (div_le_iff₀' w).mpr v

end Rati.Condensation.NoisyParity.Words.Order
