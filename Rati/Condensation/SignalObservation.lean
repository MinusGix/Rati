/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignalCharge
import Rati.Condensation.HistogramLoss
import Rati.Learning.SimulationKL

/-!
# What the public label says at a sampled position
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

theorem Push.simulatesKL_of_given {X F S T : Type} [Fintype X] [Fintype F]
    [Fintype S] [Fintype T] {μ : Law X} {ν : Law F} {p : F → X}
    (h : ν.Push μ p) (s : F → S) (f : S → T) :
    (h.observe (f ∘ s)).SimulatesKL (h.observe s) μ.p
      (ν.given p (f ∘ s) - ν.given p s) :=
  ⟨_,h.redraw_ac s f,(h.redraw_kl s f).le⟩

def letters (E : Type) (n : ℕ) (i : Fin n) (v : Fin n → E) := v i

theorem letters_symmetric (E : Type) (n : ℕ) : SymmetricTests (letters E n) :=
  fun g => ⟨g,fun _ _ => rfl⟩

variable {F E Q D B S : Type} [Fintype F] [Fintype E] [Fintype B] {n : ℕ} {ν : Law F} {μ : Law E}
    {z : F → E} {q : F → Q} {t : F → D}
    {ε : ℝ} {σ : Law B} {y : B → Fin n → F} {s : B → S}
    [NeZero n] (c : ν.SignalCover z q t (letters E n) ε σ y s)

open TwoReader

include c in
theorem SignalCover.joint :
    (σ.prod (position n)).SameLaw (fun a => (z (y a.1 a.2),t (y a.1 a.2))) ν
      (fun i => (z i,t i)) := by
  apply SameLaw.of_expect
  intro f
  apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n)
  exact (sampled_expect σ (fun a i => f (z (y a i),t (y a i)))).trans
    (c.additive (fun w => f (z w,t w)))

def extraCost (M d n : ℕ) (ε : ℝ) :=
  alphabetLoss M d + ε * (n * log M)

variable [Fintype D]

include c in
theorem SignalCover.extra (he : ε ∈ Icc (0 : ℝ) 1) :
    n * (ν.given z t - (σ.prod (position n)).given
      (fun a => z (y a.1 a.2)) (fun a => (s a.1,a.2))) ≤
        extraCost (Fintype.card E) (Fintype.card D) n ε := by
  have r := ν.sum_histogram_loss z t (n := n)
  have p : (1:ℝ) ≤ Fintype.card (E × D) :=
    by exact_mod_cast (show 0 < Fintype.card (E × D) from
      Fintype.card_pos_iff.mpr (ν.nonempty.map fun a => (z a,t a)))
  have nonneg : 0 ≤ alphabetLoss (Fintype.card E) (Fintype.card D) :=
    sub_nonneg.mpr (by simpa only [Fintype.card_prod,Nat.cast_mul] using p)
  have b := (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr he.2)).trans c.tests
  have u := mul_le_mul_of_nonneg_left ((ν.given_le_H z t).trans (ν.H_card z))
    (mul_nonneg he.1 (Nat.cast_nonneg n))
  rw [mul_sub,sampled_given]
  unfold extraCost
  unfold letters at b
  simp only [Function.comp_def,word] at b
  linarith only [b,u,mul_nonneg he.1 nonneg]

variable [Fintype S]

include c in
theorem SignalCover.observe (a : ν.Push μ z) (he : ε ∈ Icc (0 : ℝ) 1) :
    ((c.push a).withIndex s).BlackwellDominates (a.observe t) ∧
    (a.observe t).SimulatesKL ((c.push a).withIndex s) μ.p
      (extraCost (Fintype.card E) (Fintype.card D) n ε / n) := by
  have : Nonempty D := ν.nonempty.map t
  obtain ⟨g,h⟩ := (Function.factorsThrough_iff _).mp c.read
  let r := fun v : B × Fin n => (s v.1,v.2)
  let f := fun u : S × Fin n => g u.1 u.2
  have eq : f ∘ r = fun w => t (y w.1 w.2) := funext fun w => (congrFun (congrFun h w.1) w.2).symm
  have j : (σ.prod (position n)).SameLaw
      (fun u => ((word n z ∘ y) u.1 u.2,(f ∘ r) u)) ν (fun i => (z i,t i)) := by
    rw [eq]
    exact c.joint
  rw [← j.observe (s := f ∘ r) (c.push a).atPosition a]
  let p := (c.push a).atPosition
  refine ⟨⟨_,p.observe_map r f⟩,(p.simulatesKL_of_given r f).mono ?_⟩
  rw [j.given,le_div_iff₀' (Nat.cast_pos.mpr (NeZero.pos n))]
  exact c.extra he

end Rati.Condensation.Law
