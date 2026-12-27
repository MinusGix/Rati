/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RandomizedLabel
import Rati.Condensation.SplitLabel

/-!
# Giving a state a new possible label

On the selected state only, occasionally switch to a label
that was previously impossible. The conditional entropy gained
there includes the entire coin entropy, even if the old label
was already randomized.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open TwoReader Function

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {u v : F} {t : ℝ}

open Classical in
def replaceAt (p : F → E) (u v : F) (w : F) := if p w = p v then u else w

omit [Fintype E] in
theorem new_label [Finite E] (miss : ∀ w, p w = p v → s w ≠ s u) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1-t) * ν.given s p + ν.mass p (p v) * (-t * log t) ≤
      (ν.prod (toss t ht)).given (mixLabel s (replaceAt p u v)) (p ∘ Prod.fst) := by
  classical
  let i := toss t ht
  let ρ := ν.prod i
  let q := mixLabel s (replaceAt p u v)
  let y := p ∘ (Prod.fst : F × Bool → F)
  let b := fun w : F × Bool => if y w = p v then w.2 else false
  have tag : FactorsThrough b (fun w => (q w,y w)) := by
    rintro ⟨a,l⟩ ⟨c,k⟩ h
    have eq : p a = p c := (Prod.mk.inj h).2
    by_cases e : p a = p v
    · have j := eq.symm.trans e
      have z := (Prod.mk.inj h).1
      cases l <;> cases k <;> simp only [q,y,b,mixLabel,replaceAt,comp_apply,e,j,
        Bool.false_eq_true,ite_false,ite_true] at z ⊢
      · exact (miss a e z).elim
      · exact (miss c j z.symm).elim
    have j : p c ≠ p v := fun z => e (eq.trans z)
    simp [b,y,e,j]
  have a : ρ.mass y (p v) = ν.mass p (p v) := (ν.prod_fst i).mass p _
  have k : i.p true = t := rfl
  have l : i.p false = 1 - t := rfl
  have r : ρ.mass b true = ρ.mass y (p v) * t := by
    rw [a,mass,mass,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    by_cases e : p w = p v <;> simp [ρ,y,b,e,prod_apply,k]
  have h1 : ρ.given b y = ν.mass p (p v) * i.H id := by
    have d (w : F × Bool) (o : b w = true) : y w = p v := by
      by_contra n
      simp [b,n] at o
    rw [ρ.given_one_fiber d r,a,i.H_binary,i.push_id,k]
  have h2 : ρ.given q (fun w => (y w,w.2)) ≤ ρ.given q (fun w => (b w,y w)) := by
    apply ρ.given_le
    intro a c h
    obtain ⟨e,g⟩ := Prod.mk.inj h
    simp [b,e,g]
  have h3 : (1-t)*ν.given s p ≤ ρ.given q (fun w => (y w,w.2)) := by
    have d := ν.prod_given_pair i q p
    rw [Fintype.sum_bool,k,l] at d
    exact (le_add_of_nonneg_left (mul_nonneg ht.1.le (ν.given_nonneg _ _))).trans_eq d.symm
  have c := ρ.given_chain_pair q b y
  rw [(ρ.given_zero_iff _ _).mpr tag,zero_add,h1] at c
  exact (add_le_add (h3.trans h2)
    (mul_le_mul_of_nonneg_left (toss_lower ht) (ν.mass_nonneg _ _))).trans_eq c

end Rati.Condensation.Law
