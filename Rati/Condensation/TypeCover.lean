/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShuffleTests

/-!
# Compressing one histogram while preserving a coarsening

The public label selects one permutation. Given it the target
word is determined. Recovering the fine signal as well costs at
most the logarithm of the number of posterior tests plus one.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F E A Q D I X B S : Type} [Fintype F] [Fintype E] [Fintype A] [Fintype I]
    [Fintype X] [Fintype B] {n : ℕ}
    {μ : Law F} {ν : Law A} {e : A → Fin n → F}
    (z : F → E) (q : F → Q) (t : F → D) (x : I → (Fin n → E) → X) {ε : ℝ}

def privateCost (I X : Type) [Fintype I] [Fintype X] :=
  log ((Fintype.card I * Fintype.card X + 1 : ℕ) : ℝ)

structure TypeCover (ε : ℝ) (ν : Law A) (e : A → Fin n → F)
    (σ : Law B) (y : B → Fin n → F) (s : B → S) : Prop where
  type : ∀ b a, counts n (y b) = counts n (e a)
  base : σ.SameLaw (word n z ∘ y) ν (word n z ∘ e)
  read : Function.FactorsThrough (word n t ∘ y) s
  shared : σ.H s ≤ ν.H (word n z ∘ e) - ν.given (word n z ∘ e) (word n q ∘ e) +
    Cover.sampleCost (Fintype.card E ^ n) ε
  hidden : σ.given (word n q ∘ y) s ≤ privateCost I X
  tests : (1 - ε) * (∑ i, ν.given (x i ∘ word n z ∘ e) (word n t ∘ e)) ≤
    ∑ i, σ.given (x i ∘ word n z ∘ y) s

theorem Slice.type_cover (p : (μ.iid n).Slice (counts n) ν e)
    (l : Function.FactorsThrough t q) (hx : SymmetricTests x) (he : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ (B S : Type) (_ : Fintype B) (_ : Fintype S) (σ : Law B)
        (y : B → Fin n → F) (s : B → S), TypeCover z q t x ε ν e σ y s := by
  let a := word n z ∘ e
  let b := word n q ∘ e
  let c := word n t ∘ e
  let R := exp (ν.H a - ν.given a b)
  have r : 1 ≤ R := one_le_exp_iff.mpr (sub_nonneg.mpr (ν.given_le_H _ _))
  have u : Function.FactorsThrough c b := fun _ _ g => funext fun i => l (congrFun g i)
  obtain ⟨L,J,il,ij,τ,g,j,size,fine,coarse,lower,cap⟩ :=
    ν.coarse_posterior a b x c u (p.type_cap z q)
  obtain ⟨k,ik,f,σ,size',base,ret⟩ :=
    Cover.mixture_sample ν a (shuffles n) τ (fun d i => a (g i) ∘ d) r he
      (p.shuffled_mean z τ g) (p.shuffled_cap z τ g cap)
  let y := fun w : L × Fin k => e (g w.1) ∘ f w.2
  refine ⟨_,_,inferInstance,inferInstance,σ,y,Prod.snd,?_,base,?_,?_,?_,?_⟩
  · intro w i
    exact (counts_perm _ _).trans (p.same _ _)
  · rintro ⟨i,d⟩ ⟨i',d'⟩ h
    change d = d' at h
    subst d'
    exact funext fun m => congrFun (coarse i i') (f d m)
  · refine (σ.H_card Prod.snd).trans ?_
    rw [Fintype.card_fin]
    rw [Fintype.card_fun,Fintype.card_fin] at size'
    simpa only [R,log_exp] using size'
  · have : Nonempty J := τ.nonempty.map j
    refine (σ.given_via Prod.snd (j ∘ Prod.fst) _ ?_).trans
      (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr size))
    rintro ⟨i,d⟩ ⟨i',d'⟩ h
    have w : d = d' := (Prod.mk.inj h).2
    subst d'
    exact funext fun m => congrFun (fine (Prod.mk.inj h).1) (f d m)
  have bound := mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr he.2.le)
  rw [← hx.average τ (a ∘ g) (position k) f] at bound
  refine bound.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ret (x i ∘ word n z ∘ y)

end Rati.Condensation.Law
