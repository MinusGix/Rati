/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.VectorObservation

/-!
# A finite basis for decisions under mixing

An observed dimension bound gives an affine coordinate system in
which two parameters are equal exactly when they give the same
answer in every background. The affine coordinates are chosen at
actual parameters, including the case of no relevant directions.
-/

noncomputable section
namespace Rati.Learning.Experiments.Mixtures
open Filter Set
open scoped Topology

variable {Θ D : Type*} [TopologicalSpace Θ] [MetricSpace D]
    {M : Mixtures Θ} {F : Θ → D} {x y : Θ}
    {d k : ℕ} {o : Θ} {a : Fin d → Θ} {v : Θ → Fin d → ℝ}

omit [TopologicalSpace Θ] in
theorem finite_basis {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Θ → V)
    (bound : ∀ a : Fin (k + 1) → Θ, ¬ LinearIndependent ℝ (fun i => f (a i))) :
    ∃ d ≤ k, ∃ a : Fin d → Θ, LinearIndependent ℝ (fun i => f (a i)) ∧
      ∀ x, f x ∈ Submodule.span ℝ (range fun i => f (a i)) := by
  classical
  let P (n : ℕ) := ∀ a : Fin n → Θ, ¬ LinearIndependent ℝ (fun i => f (a i))
  have hp : ∃ n, P n := ⟨k + 1, bound⟩
  have hz : Nat.find hp ≠ 0 := by
    intro e
    have he := Nat.find_spec hp
    rw [e] at he
    exact he Fin.elim0 linearIndependent_empty_type
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hle : Nat.find hp ≤ k + 1 := Nat.find_min' hp bound
  have hi : ¬ P d := Nat.find_min hp (by omega)
  unfold P at hi
  push Not at hi
  obtain ⟨a, ha⟩ := hi
  refine ⟨d, by omega, a, ha, fun x => ?_⟩
  by_contra he
  have hb := Nat.find_spec hp
  rw [hd] at hb
  apply hb (Fin.cons x a)
  have hv : (fun i => f ((Fin.cons x a : Fin (d+1) → Θ) i)) =
      (Fin.cons (f x) (fun i => f (a i)) : Fin (d+1) → V) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [hv]
  exact ha.finCons he

/-- The coordinate system is normalized by its origin and axes. -/
structure Frame (M : Mixtures Θ) (F : Θ → D) (o : Θ) (a : Fin d → Θ)
    (v : Θ → Fin d → ℝ) : Prop where
  affine : ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, v (M.mix x y t) = (1-t) • v x + t • v y
  origin : v o = 0
  axes : ∀ i j, v (a i) j = if i = j then 1 else 0
  same : ∀ x y, v x = v y ↔ M.Same F x y
  target : Continuous F

theorem Frame.test (h : M.Frame F o a v) (i : Fin d) : M.Affine fun x => v x i :=
  fun x y t ht => congrFun (h.affine x y t ht) i

theorem Frame.realize (h : M.Frame F o a v) (C : M.Cube o a)
    {w : Fin d → ℝ} (hw : ‖w‖ ≤ 2) :
    v (C.map w) - v (C.map 0) = C.r • w := by
  funext j
  have hi := C.slope ⟨_, h.test j⟩ w hw
  simpa [h.axes, h.origin] using hi

variable [Nonempty Θ]

theorem frame_of_span (hr : M.Respects F) (hf : Continuous F)
    (hi : LinearIndependent ℝ (fun j => value hr hf (a j) - value hr hf o))
    (hs : ∀ x, value hr hf x - value hr hf o ∈
      Submodule.span ℝ (range fun j => value hr hf (a j) - value hr hf o)) :
    ∃ v, M.Frame F o a v := by
  let f (x) := value hr hf x - value hr hf o
  let U := Submodule.span ℝ (range fun j => f (a j))
  let b : Module.Basis (Fin d) ℝ U := Module.Basis.span hi
  let w (x) : U := ⟨f x, hs x⟩
  refine ⟨fun x => b.equivFun (w x), fun x y t ht => ?_, ?_, fun i j => ?_,
    fun x y => ?_, hf⟩
  · rw [← map_smul, ← map_smul, ← map_add]
    rw [b.equivFun.injective.eq_iff]
    apply Subtype.ext
    change f _ = (1-t) • f x + t • f y
    unfold f value
    rw [M.read_mix _ _ ht, map_add, map_smul, map_smul, smul_sub, smul_sub,
      ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
  · have he : w o = 0 := Subtype.ext (sub_self _)
    rw [he, map_zero]
  · have he : w (a i) = b i := Subtype.ext (Module.Basis.coe_span_apply hi i).symm
    rw [he, b.equivFun_self]
  rw [b.equivFun.injective.eq_iff, same_iff hr hf]
  exact ⟨fun he => sub_left_inj.mp (show f x = f y from congrArg Subtype.val he),
    fun he => Subtype.ext (show f x = f y from congrArg (· - value hr hf o) he)⟩

theorem Observes.frame {A I : ℕ → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (I i)]
    {P : Sequence Θ A} {R : Rule A D} {u : ∀ i, I i → M.Test}
    (h : Observes P u) (hc : Consistent P F R) (hf : Continuous F)
    (hk : ∃ᶠ i in atTop, Fintype.card (I i) ≤ k) (o : Θ) :
    ∃ d ≤ k, ∃ (a : Fin d → Θ) (v : Θ → Fin d → ℝ), M.Frame F o a v := by
  let f (x) := value (h.respects hc) hf x - value (h.respects hc) hf o
  have hb (a : Fin (k+1) → Θ) : ¬ LinearIndependent ℝ (fun i => f (a i)) := by
    intro hi
    have he := h.dimension (o := o) (a := a) hc hf (h.respects hc) hi
    obtain ⟨i, hi, hg⟩ := (hk.and_eventually he).exists
    rw [Fintype.card_fin] at hg
    omega
  obtain ⟨d, hd, a, hi, hs⟩ := finite_basis f hb
  exact ⟨d, hd, a, frame_of_span (h.respects hc) hf hi hs⟩

end Rati.Learning.Experiments.Mixtures
