/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrder
import Rati.Condensation.ParityOrderSlope
import Rati.Condensation.ExactSilence

/-!
# How many pairs can be completely hidden at optimal price?

Silence means that the distribution of the entire message stays
unchanged under any assignment to the indicated positions.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Filter Topology Experiment

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    [Fintype S] {h : ν.Push ((square p).iid n) z} {Y : Type} {y : Bool → F → Y}

def silentSlope := (2 * price p - 1) * (log 2 - binEntropy p.p) - binaryRate p.p

theorem blank_spec : channelDefect p (blank State) = silentSlope p ∧ 0 < silentSlope p := by
  let t : State → Unit := fun _ => ()
  have u {T : Type} (f : State → T) : (square p).given f t = (square p).H f := by
    unfold t
    rw [given,H_const,sub_zero]
    exact (square p).H_congr (by simp)
  have b : channelDefect p (blank State) = single p (square p) id t := by
    rw [unit_channel (blank State) ((square p).push_id.observe t),channelDefect_observe]
  have e : single p (square p) id t = silentSlope p := by
    rw [single,u,u,u,silentSlope,← exposed_eq,exposed]
    simp only [Function.comp_id,fair,pair_entropy]
    ring
  refine ⟨b.trans e,e ▸ lt_of_le_of_ne (single_nonneg _ _ _ _) (Ne.symm ?_)⟩
  intro w
  rw [single,sub_eq_zero,eq_comm] at w
  have l := ((support_given p (square p) id t).2.mp w).private_entropy false
  rw [u,Function.comp_id,fair] at l
  have k : binEntropy p.p < log 2 := binEntropy_lt_log_two.mpr (by linarith only [p.small])
  exact k.ne l.symm

theorem silent_bound (a : h.Silent s r) (u : 1 ≤ r) (b : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    n * binaryRate p.p + r * silentSlope p ≤ objective ν y s := by
  rw [← (blank_spec p).1,add_comm,← le_sub_iff_add_le]
  exact (finite_bounds p (Push.silent_iff.mp a) u b f g).1

/-- The public message can be exactly silent on every tuple of
the indicated sizes while its price converges to the optimum. -/
def SilentCode (n r : ℕ) (v : ℝ) : Prop :=
  ∃ (F S : Type) (_ : Fintype F) (_ : Fintype S) (ν : Law F)
      (z : F → Fin n → State) (s : F → S) (h : ν.Push ((square p).iid n) z),
    objective ν (fun i => words n read i ∘ z) s ≤ n * v ∧ h.Silent s r

theorem silent_iff {v : ℝ} :
    SilentCode p n r v ↔ ExactCode (square p) read (blank State) n r v := by
  constructor
  · rintro ⟨F,S,i,j,ν,z,s,h,c,a⟩
    exact ⟨F,S,i,j,ν,z,s,_,h,c,Push.silent_iff.mp a⟩
  rintro ⟨F,S,i,j,ν,z,s,d,h,c,a⟩
  exact ⟨F,S,i,j,ν,z,s,h,c,Push.silent_exact.mpr ⟨d,a⟩⟩

theorem silent_order_iff (k : ℕ → ℕ)
    (b : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, SilentCode p n (k n) (binaryRate p.p + ε)) ↔
      Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  simp only [silent_iff,exact_order_iff p (blank State) k b,dominates_blank,true_and]

end Rati.Condensation.NoisyParity.Words.Order
