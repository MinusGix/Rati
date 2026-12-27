/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactProduct
import Rati.Condensation.RefinementGain

/-!
# Exact price at full inspection

The entire label word is a feasible message. Every other message
with the same experiment on the full state and the required decoder
pays exactly the extra entropy left after reading the label word.
This endpoint applies to arbitrary finite sources and channels.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F G X S D : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G} {z : F → E} {s : F → S} {t : G → D} {p : G → E}
    {n r : ℕ} (x : Bool → E → X) {v : ℝ}

theorem objective_difference {h : ν.Push μ z} {g : ρ.Push μ p}
    (a : (h.observe s).decisions = (g.observe t).decisions) :
    objective ν (fun i => x i ∘ z) s =
      objective ρ (fun i => x i ∘ p) t + (ν.H s - ρ.H t) := by
  have e (i) : ν.given s (x i ∘ z) = ρ.given t (x i ∘ p) + (ν.H s - ρ.H t) := by
    linarith only [ν.given_swap s (x i ∘ z),ρ.given_swap t (x i ∘ p),h.H (x i),g.H (x i),
      Push.entropy_eq a (x i)]
  rw [objective,objective,info_pull h,info_pull g,e,e,
    ← max_add_add_right,← max_add_add_right]
  congr 1
  ring

omit [Fintype S] in
theorem objective_product (ν : Law F) (x : Bool → F → X) (s : F → S) (n : ℕ) :
    objective (ν.iid n) (words n x) (word n s) = n * objective ν x s := by
  rw [objective,objective,info_words]
  simp only [words,iid_given,iid_H,mul_max_of_nonneg _ _ (Nat.cast_nonneg n),mul_sub,mul_add]

theorem exact_product (h : ν.Push μ z) (s : F → S) (n r : ℕ) :
    ExactCode μ x (h.observe s) n r (objective ν (fun i => x i ∘ z) s) :=
  ⟨_,_,inferInstance,inferInstance,ν.iid n,word n z,word n s,word n s,h.iid n,
    (objective_product ν (fun i => x i ∘ z) s n).le,h.iid_exact s n r⟩

theorem full_price {w : F → Fin n → E} {d : F → Fin n → D}
    {l : ν.Push (μ.iid n) w} (g : ρ.Push μ p)
    (a : l.ExactViews s d (g.observe t) n) :
    objective ν (fun i => words n x i ∘ w) s =
      n * objective ρ (fun i => x i ∘ p) t + ν.given s d := by
  have m : l.observe d = (g.iid n).observe (word n t) :=
    (a.law (Function.injective_id (α := Fin n)) le_rfl).trans (g.observe_word t n).symm
  have u : (l.observe s).decisions = ((g.iid n).observe (word n t)).decisions := by
    rw [g.observe_word]
    exact a.decisions (Function.injective_id (α := Fin n)) le_rfl
  have b : ν.H d = (ρ.iid n).H (word n t) := ((Push.joint_of_observe m).map Prod.snd).entropy
  rw [objective_difference _ u,ν.given_of_factor a.read,b]
  exact congrArg (· + _) (objective_product ρ (fun i => x i ∘ p) t n)

theorem exact_full_iff (h : ν.Push μ z) (s : F → S) (b : 0 < n) :
    ExactCode μ x (h.observe s) n n v ↔ objective ν (fun i => x i ∘ z) s ≤ v := by
  refine ⟨?_,fun l => (exact_product x h s n n).mono l le_rfl⟩
  rintro ⟨G,T,_,_,ρ,w,u,d,g,l,a⟩
  rw [full_price x h a] at l
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_right (ρ.given_nonneg u d)).trans l)
    (Nat.cast_pos.mpr b)

/-- The same finite per-letter ceiling works at every length and
every inspection size, with no restrictions on the channel. -/
theorem product_ceiling (μ : Law E) (K : Channel E D ℝ) (v : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, ExactCode μ x K n r (v + C) := by
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel K
  let L := objective ρ (fun i => x i ∘ p) t - v
  exact ⟨max 1 L,zero_lt_one.trans_le (le_max_left _ _),fun n r =>
    (exact_product x g t n r).mono (sub_le_iff_le_add'.mp (le_max_right _ _)) le_rfl⟩

end Rati.Condensation.TwoReader.Experiment
