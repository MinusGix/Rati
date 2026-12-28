/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SpectrumVote
import Rati.Condensation.FallbackRounding

/-!
# Simultaneous product estimates from a comparison

A single finite set of source moments supports every inspection
order. The table is evaluated exactly near agreement and uses the
rounded fallback everywhere else.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
variable {E D K I Y : Type} [Fintype E] [Fintype D] [Fintype K] [DecidableEq K]
    [Fintype I] [Fintype Y] {κ : Law D} {σ : Law E} {P : Spectrum κ K}
    {A : Set ℝ} {N t r : ℕ} {L ε : ℝ} {p : Y → ℝ} {W : I → I → ℂ}

namespace LocalBlock

omit [Fintype K] in
theorem estimate {S : Set ℝ} (B : LocalBlock σ P S N ε I)
    {F : (Slot t → I) → ℂ} {c : ℝ} (a : ∀ y, Tolerates r y B.origin → F y = ↑c) :
    OrthogonalBelow σ (r+1) (fun w =>
      (response (B.u ∘ blocks t B.size w) F).re - c) := by
  have z (i) (h : i ≠ B.origin) :
      ∑ x, ((σ.iid B.size).p x : ℂ) * B.u x i = 0 := B.off i h
  have f := (response_mean_of B.total z a).from_draw (μ := σ) (m := B.size)
    (push_id (σ.iid B.size))
  simp only [id_eq,Complex.ofReal_re] at f
  exact f

variable (B : LocalBlock σ P (products A (2048 + 1)) N (Consensus.accuracy L) I)

theorem product_grid (s : Sizes P L) (l : ∀ k d, ‖P.q k d‖ ≤ L)
    (a : Gate A B.mark (P.node ∘ B.mark) W) (u : ∀ d, κ.p d ∈ A) (q : ∀ y, p y ∈ A)
    {v : Y → K → ℂ} (z : ∀ i k, ∑ y, act i (p y) * v y k = Consensus.hit (P.node i) k)
    (n : 1 < N) : ProductGrid σ κ P.law N := by
  obtain ⟨C,g⟩ := Finite.bddAbove_range fun e : I × I => ‖W e.1 e.2‖ + ‖1 - W e.1 e.2‖
  let T := max 1 C
  have one : 1 ≤ T := le_max_left _ _
  have pos : 0 ≤ T := zero_le_one.trans one
  have bnd (i j) : ‖W i j‖ + ‖1 - W i j‖ ≤ T :=
    (g (Set.mem_range_self (i,j))).trans (le_max_right _ _)
  obtain ⟨R,h⟩ := control B p (T^8192)
  obtain ⟨b,b'⟩ := digit_budget h.pos n
  let M := max (8*2*B.size) ((b + B.precision*8)*2)
  refine ⟨M,fun r m => ?_⟩
  let α := fun w : Slot (2*r) → Fin B.size → E => mixture P.center (noise L) (B.votes ∘ w)
  refine ⟨8*(2*r)*B.size,?_,fun x i => (α (blocks (2*r) B.size x) i).re,
    fun x => (s.mixture_law (u := B.votes ∘ blocks (2*r) B.size x)
      (fun _ => B.row _) P.center).weights,fun j k d => ?_⟩
  · rw [← mul_assoc,mul_right_comm]
    exact Nat.mul_le_mul_right _ (le_max_left _ _)
  have t : 0 < 2*r := by omega
  have e : j ≤ 2*r := by omega
  obtain ⟨F,f,w⟩ := B.vote_error s l t e d
  obtain ⟨G,U,y⟩ := a.split bnd one u t (show 2*r ≤ 2*r from le_rfl) e d f
  obtain ⟨V,o,c⟩ := y.round h (pow_nonneg pos _) (Nat.zero_lt_of_lt n) q z (b' (2*r))
  refine ⟨fun x => (response (B.u ∘ blocks (2*r) B.size x) V).re,
    fun x => (Radix.re (c _).1).mono ?_,fun x => ?_,B.estimate (fun x v => ?_)⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  · let a := blocks (2*r) B.size x
    exact (abs_sub_le _ (response (B.u ∘ a) (fun x => F (P.node ∘ B.mark ∘ x))).re _).trans
      ((add_le_add (c a).2 (w a)).trans (half_error m))
  rw [o x _ v]
  refine (f _ (P.node ident) ?_).trans (P.principal d)
  obtain ⟨S,b,c⟩ := v
  exact ⟨S,by omega,fun j u => by simp only [comp_apply,c j u,B.principal]⟩

end LocalBlock

end Rati.Condensation.Law.Marginal.Arithmetic
