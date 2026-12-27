/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TaggedSignals
import Rati.Condensation.TypeCover

/-!
# One calibrated cover for the whole word

The shared index recovers the coarsening t. A private supplement
recovers the full signal q. The stated entropy lower bound holds
for the family of tests even given the entire public label.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F E Q D I X B S : Type} [Fintype F] [Fintype E] [Fintype I]
    [Fintype X] [Fintype B] {n : ℕ} (μ : Law F)
    (z : F → E) (q : F → Q) (t : F → D) (x : I → (Fin n → E) → X) {ε : ℝ}

def sharedCost (N M n : ℕ) (ε : ℝ) :=
  2 * (N * log (n + 1 : ℝ)) + Cover.sampleCost (M ^ n) ε

structure SignalCover (ε : ℝ) (σ : Law B) (y : B → Fin n → F) (s : B → S) : Prop where
  type : σ.SameLaw (counts n ∘ y) (μ.iid n) (counts n)
  base : σ.SameLaw (word n z ∘ y) (μ.iid n) (word n z)
  read : Function.FactorsThrough (word n t ∘ y) s
  shared : σ.H s ≤ n * (μ.H z - μ.given z q) +
    sharedCost (Fintype.card F) (Fintype.card E) n ε
  hidden : σ.given (word n q ∘ y) s ≤ privateCost I X
  tests : (1 - ε) * (∑ i, (μ.iid n).given (x i ∘ word n z)
      (fun w => (word n t w,counts n w))) ≤ ∑ i, σ.given (x i ∘ word n z ∘ y) s

theorem signal_cover (l : Function.FactorsThrough t q) (hx : SymmetricTests x)
    (he : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ (B S : Type) (_ : Fintype B) (_ : Fintype S) (σ : Law B)
        (y : B → Fin n → F) (s : B → S), SignalCover μ z q t x ε σ y s := by
  obtain ⟨K,ik,w,A,ia,ν,f,h,d,u⟩ := (μ.iid n).decompose (counts n)
  let e := fun k a => f ⟨k,a⟩
  choose L M il im τ g b c using fun k =>
    (compound_slice h d k).type_cover z q t x l hx he
  let σ := w.compound τ
  let y := fun a : (Σ k, L k) => g a.1 a.2
  refine ⟨_,_,inferInstance,inferInstance,σ,y,tagged b,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [← h.mass,compound_mass,compound_mass]
    apply w.p.expect_congr
    intro k
    obtain ⟨a⟩ := (ν k).nonempty
    have p : (fun r => counts n (g k r)) = fun _ => counts n (e k a) :=
      funext fun r => (c k).type r a
    have q' : (fun r => counts n (e k r)) = fun _ => counts n (e k a) :=
      funext fun r => (d _ _).mpr rfl
    change (τ k).mass (fun r => counts n (g k r)) i =
      (ν k).mass (fun r => counts n (e k r)) i
    rw [p,q']
    by_cases eq : counts n (e k a) = i <;> simp [mass,eq,(τ k).p.sum_eq_one,(ν k).p.sum_eq_one]
  · intro i
    rw [← h.mass,compound_mass,compound_mass]
    exact w.p.expect_congr fun k => (c k).base i
  · exact tagged_factors fun k => (c k).read
  · rw [tagged_H]
    have size := w.p.expect_mono fun k => (c k).shared
    let v := Cover.sampleCost (Fintype.card E ^ n) ε
    have upper : w.p.expect (fun k => (ν k).H (word n z ∘ e k)) ≤ n * μ.H z :=
      (u _).symm.trans_le (((μ.iid n).given_le_H (word n z) _).trans_eq (μ.iid_H _ _))
    have lower : n * μ.given z q - (μ.iid n).H (counts n) ≤
        w.p.expect (fun k => (ν k).given (word n z ∘ e k) (word n q ∘ e k)) :=
      (μ.iid_given n z q).symm ▸ by
        exact ((μ.iid n).given_loss_le_entropy (word n z) (word n q) (counts n)).trans_eq
          (split_given w ν h d _ _).symm
    change w.p.expect (fun k => (τ k).H (b k)) ≤
      w.p.expect (fun k => (ν k).H (word n z ∘ e k) -
        (ν k).given (word n z ∘ e k) (word n q ∘ e k) + v) at size
    rw [ProbDist.expect_add,ProbDist.expect_sub,ProbDist.expect_const] at size
    rw [split_H w ν h d]
    unfold sharedCost
    unfold v at size
    linarith only [upper,lower,size,μ.counts_entropy n]
  · rw [tagged_given]
    exact (w.p.expect_mono fun k => (c k).hidden).trans_eq (w.p.expect_const _)
  unfold σ
  simp_rw [← split_given w ν h d (x _ ∘ word n z) (word n t),tagged_given]
  rw [sum_expect,sum_expect,← ProbDist.expect_const_mul]
  exact w.p.expect_mono fun k => (c k).tests

end Rati.Condensation.Law
