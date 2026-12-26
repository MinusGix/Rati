/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Correspondence
import Rati.Condensation.Canonical

/-!
# Comparing models on different extensions

An amalgamation must give the same base context along both projections.
The finite fibre product has a positive weight on every compatible pair.
Conditional independence is useful for constructing a coupling but is
not required for the comparison bound on an arbitrary coupling.
-/

noncomputable section
namespace Rati.Condensation

open Rati.Learning

variable {E D F G : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype G]
    {μ : Law E} {ν : Law D} {ρ : Law F} {ξ : Law G}
    {π : D → E} {σ : F → E}

namespace Law

/-- Any probability-preserving projections with a commuting square. -/
structure Coupling (ν : Law D) (ρ : Law F) (π : D → E) (σ : F → E)
    (ξ : Law G) (left : G → D) (right : G → F) : Prop where
  fst : ξ.Push ν left
  snd : ξ.Push ρ right
  agree : ∀ w, π (left w) = σ (right w)

private theorem sum_on {T : Type} [Fintype T] (s : T → Prop) [DecidablePred s] (f : T → ℝ) :
    ∑ x : Subtype s, f x.val = ∑ x, if s x then f x else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp : ∀ x, x ∈ Finset.univ.filter s ↔ s x)]

/-- Finite amalgamation over the base, with no normalization on null fibres. -/
theorem couple (h : ν.Push μ π) (k : ρ.Push μ σ) :
    ∃ (T : Type) (_ : Fintype T) (p : Law T) (l : T → D) (r : T → F),
      Coupling ν ρ π σ p l r := by
  classical
  let S := fun v : D × F => π v.1 = σ v.2
  let w := fun v : D × F => ν.p v.1 * ρ.p v.2 / μ.p (π v.1)
  have left (f : D → ℝ) : (∑ v : Subtype S, w v.val * f v.val.1) = ν.p.expect f := by
    rw [sum_on S (fun v => w v * f v.1), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = ν.p a * (∑ b, if σ b = π a then ρ.p b else 0) / μ.p (π a) * f a := by
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        by_cases eq : π a = σ b <;> simp [S, w, eq, eq_comm]
      _ = _ := by
        rw [show (∑ b, if σ b = π a then ρ.p b else 0) = μ.p (π a) from k _,
          mul_div_cancel_right₀ _ (μ.pos _).ne']
  have right (f : F → ℝ) : (∑ v : Subtype S, w v.val * f v.val.2) = ρ.p.expect f := by
    rw [sum_on S (fun v => w v * f v.2), Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    calc
      _ = (∑ a, if π a = σ b then ν.p a else 0) * ρ.p b / μ.p (σ b) * f b := by
        rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        by_cases eq : π a = σ b <;> simp [S, w, eq]
      _ = _ := by
        rw [show (∑ a, if π a = σ b then ν.p a else 0) = μ.p (σ b) from h _,
          mul_div_cancel_left₀ _ (μ.pos _).ne']
  have pos (v : Subtype S) : 0 < w v.val :=
    div_pos (mul_pos (ν.pos _) (ρ.pos _)) (μ.pos _)
  let p : Law (Subtype S) := {
    p := ⟨fun v => w v.val, fun v => (pos v).le, by simpa using left (fun _ => 1)⟩
    pos := pos }
  refine ⟨Subtype S, inferInstance, p, fun v => v.val.1, fun v => v.val.2,
    ?_, ?_, fun v => v.property⟩
  · intro a
    simpa [mass, p, ProbDist.expect, mul_ite] using left (fun x => if x = a then 1 else 0)
  · intro b
    simpa [mass, p, ProbDist.expect, mul_ite] using right (fun x => if x = b then 1 else 0)

variable {I : Type} [Fintype I] [DecidableEq I]
    {X : I → Type} {Y Z : Finset I → Type}

omit [Fintype I] [DecidableEq I] in
theorem Push.joint (h : ν.Push μ π) (obs : (i : I) → E → X i) (A : Finset I) :
    ν.joint (fun i => obs i ∘ π) A = μ.joint obs A := h.H (block obs A)

theorem Push.score (h : ν.Push μ π) (a : (B : Finset I) → E → Y B) (A : Finset I) :
    ν.score (fun B => a B ∘ π) A = μ.score a A :=
  Finset.sum_congr rfl fun B _ => congrArg₂ (· - ·) (h.joint a (cone B))
    (h.joint a ((cone B).erase B))

/-- Splitting rows with the same total mass and recoding each reader's
realized labels preserves existence in both directions. -/
theorem Push.hasPerfect_iff (h : ν.Push μ π) {W : I → Type}
    {obs : (i : I) → E → X i} {view : (i : I) → D → W i}
    (cells : ∀ i x y, view i x = view i y ↔ obs i (π x) = obs i (π y)) :
    HasPerfect view ν ↔ HasPerfect obs μ := by
  have eq (A : Finset I) : ν.joint view A = ν.joint (fun i => obs i ∘ π) A := by
    apply ν.H_congr
    intro x y
    simp only [block_eq, cells, Function.comp_apply]
  constructor
  · intro fine
    have p := canonical_iff.mp fine
    exact ⟨D, inferInstance, ν, π, _, part view, h,
      fun i x y he => (cells i x y).mp (p.decode i he), fun A => (p.tight A).trans (eq A)⟩
  · intro coarse
    have p := canonical_iff.mp coarse
    refine ⟨D, inferInstance, ν, id, _, fun B => part obs B ∘ π, ν.push_id,
      fun i x y he => (cells i x y).mpr (p.decode i he), ?_⟩
    intro A
    exact (h.score (part obs) A).trans
      ((p.tight A).trans ((h.joint obs A).symm.trans (eq A).symm))

/-- The observed joint distribution determines existence. Neither support
needs to map to the other. Both project to the realized observation tuples. -/
theorem hasPerfect_iff_of_joint {a : (i : I) → D → X i} {b : (i : I) → F → X i}
    (same : ∀ t : (i : I) → X i,
      ν.mass (fun x i => a i x) t = ρ.mass (fun y i => b i y) t) :
    HasPerfect a ν ↔ HasPerfect b ρ := by
  classical
  let f := fun x i => a i x
  let g := fun y i => b i y
  let S := Finset.univ.image f
  let l : D → ↥S := fun x => ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let r : F → ↥S := fun y => ⟨g y, by
    obtain ⟨x, eq⟩ := (ν.mass_pos_iff f (g y)).mp ((same (g y)).symm ▸ ρ.mass_pos g y)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, eq⟩⟩
  have left (t : ↥S) : ν.p.map l t = ν.mass f t.val := by
    simp only [ProbDist.map_apply, mass, l, Subtype.ext_iff]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : f x = t.val <;> simp [h]
  let base : Law ↥S := ⟨ν.p.map l, fun t => by
    rw [left]
    obtain ⟨x, _, eq⟩ := Finset.mem_image.mp t.property
    exact (ν.mass_pos_iff _ _).mpr ⟨x, eq⟩⟩
  have hl : ν.Push base l := by
    intro t
    change ν.mass l t = ν.p.map l t
    rw [left]
    simp only [mass, l, Subtype.ext_iff]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : f x = t.val <;> simp [h]
  have hr : ρ.Push base r := by
    intro t
    change ρ.mass r t = ν.p.map l t
    rw [left, show ν.mass f t.val = ρ.mass g t.val from same _]
    simp only [mass, r, Subtype.ext_iff]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : g y = t.val <;> simp [h]
  let read := fun (i : I) (t : ↥S) => t.val i
  exact (hl.hasPerfect_iff (obs := read) (view := a) (fun _ _ _ => Iff.rfl)).trans
    (hr.hasPerfect_iff (obs := read) (view := b) (fun _ _ _ => Iff.rfl)).symm

/-- The two terms on the right are evaluated in the original models.
Only the left side depends on the chosen coupling. -/
theorem Coupling.compare {l : G → D} {r : G → F}
    (c : Coupling ν ρ π σ ξ l r) (h : ν.Push μ π)
    (obs : (i : I) → E → X i)
    {a : (B : Finset I) → D → Y B} {b : (B : Finset I) → F → Z B}
    (da : Decodes (fun i => obs i ∘ π) a) (db : Decodes (fun i => obs i ∘ σ) b)
    {A : Finset I} (ha : A.Nonempty) :
    ξ.given (block a (cone A) ∘ l) (block b (cone A) ∘ r) ≤
      (∑ i ∈ A, (ν.score a {i} - μ.H (obs i))) +
      ((A.card : ℝ) - 1) * (ρ.score b Finset.univ - μ.joint obs Finset.univ) := by
  have dl : Decodes (fun i => (obs i ∘ π) ∘ l) (fun B => a B ∘ l) :=
    fun i _ _ he => da i he
  have dr : Decodes (fun i => (obs i ∘ π) ∘ l) (fun B => b B ∘ r) := by
    intro i x y he
    simp only [Function.comp_apply, c.agree]
    exact db i he
  have bound := score_correspondence ξ dl dr ha
  simp only [c.fst.score, c.snd.score, c.fst.H, h.H, c.fst.joint, h.joint] at bound
  exact bound

/-- Corollary 5.16 on any commuting coupling. The two bundles induce
exactly the same partition, even if their codes have different types. -/
theorem Coupling.same_cells {l : G → D} {r : G → F}
    (c : Coupling ν ρ π σ ξ l r) (h : ν.Push μ π) (k : ρ.Push μ σ)
    (obs : (i : I) → E → X i)
    {a : (B : Finset I) → D → Y B} {b : (B : Finset I) → F → Z B}
    (pa : Perfect (fun i => obs i ∘ π) a ν) (pb : Perfect (fun i => obs i ∘ σ) b ρ)
    {A : Finset I} (ha : A.Nonempty) (x y : G) :
    block a (cone A) (l x) = block a (cone A) (l y) ↔
      block b (cone A) (r x) = block b (cone A) (r y) := by
  rw [pa.cone_eq_iff h ha, pb.cone_eq_iff k ha, c.agree, c.agree]

end Law
end Rati.Condensation
