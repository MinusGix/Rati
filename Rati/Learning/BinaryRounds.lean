/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinarySplit
import Rati.Learning.BinaryPrepared

/-!
# Two group questions as a sequential survey

Concatenating the two experiments uses every link exactly once,
in its original order. The first vector of replies determines
the question for every respondent in the second group.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

variable {Y U : Type*} [Fintype Y] {n m l : ℕ}
    {K : Fin n → Channel Bool Y ℝ} {A : Fin m → Channel Bool Y ℝ}
    {B : Fin l → Channel Bool Y ℝ}

open Panel.RandomReport

private def prepend (p : ProbDist Y ℝ) (q : Y → ProbDist (Fin n → Y) ℝ) :
    ProbDist (Fin (n+1) → Y) ℝ where
  prob z := p (z 0) * q (z 0) (Fin.tail z)
  nonneg _ := mul_nonneg (p.nonneg _) ((q _).nonneg _)
  sum_eq_one := by
    rw [← (Fin.consEquiv (fun _ => Y)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum,
      ProbDist.sum_eq_one, mul_one]

private def prependEquiv (e : (Fin n → Y) ≃ (Fin m → Y) × (Fin l → Y)) :
    (Fin (n+1) → Y) ≃ (Fin (m+1) → Y) × (Fin l → Y) :=
  (Fin.consEquiv (fun _ => Y)).symm.trans (((Equiv.refl Y).prodCongr e).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((Fin.consEquiv (fun _ => Y)).prodCongr (Equiv.refl _))))

theorem Split.implements [Fintype U] {J : Type*} (h : Split K A B) :
    ∃ e : (Fin n → Y) ≃ (Fin m → Y) × (Fin l → Y),
      ∀ (g : J → Channel U Bool ℝ) (u : J) (q : (Fin m → Y) → J),
      ∃ H : (Fin n → U) → ProbDist (Fin n → Y) ℝ, FromList g K H ∧
        ∀ (p : ProbDist U ℝ) z, (p.iid n).bind H z = followup A B p (g u) (g ∘ q) (e z) := by
  induction h with
  | @start n K =>
    refine ⟨(Equiv.uniqueProd _ _).symm, fun g u q =>
      ⟨_, FromList.preassign K g (fun _ => q default), fun p z => ?_⟩⟩
    rw [independent_bind]
    change _ = replies (Fin.elim0 : Fin 0 → Channel Bool Y ℝ) (p.bind (g u).kernel) default *
      replies K (p.bind (g (q default)).kernel) z
    simp [independent, replies, Channel.comp, ← ProbDist.bind_assoc]
  | @next n m l K A B c h ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨prependEquiv e, fun g u q => ?_⟩
    let a := g u
    let b := g ∘ q
    choose G hg eq using fun y => he g u (fun w => q (Fin.cons y w))
    let H (w : Fin (n + 1) → U) :=
      prepend (c.comp a (w 0)) (fun y => G y (Fin.tail w))
    have recH (w : Fin (n + 1) → U) (z : Fin (n + 1) → Y) : H w z =
        ((Fin.cons c K : Fin (n+1) → Channel Bool Y ℝ) 0).comp a (w 0) (z 0) *
          G (z 0) (Fin.tail w) (Fin.tail z) := by
      rw [Fin.cons_zero]
      rfl
    refine ⟨H, ⟨u, G, ?_, recH⟩, fun p z => ?_⟩
    · simpa using hg
    rw [step p (G := a) (K := Fin.cons c K) recH, eq, Fin.cons_zero]
    let v := e (Fin.tail z)
    change transmit a c p (z 0) * (replies A (p.bind a.kernel) v.1 *
        replies B (p.bind (b (Fin.cons (z 0) v.1)).kernel) v.2) =
      replies (Fin.cons c A) (p.bind a.kernel) (Fin.cons (z 0) v.1) *
        replies B (p.bind (b (Fin.cons (z 0) v.1)).kernel) v.2
    rw [← mul_assoc]
    congr 1
    simp only [replies, ProbDist.pi_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      transmit]

section Sequence

open Experiments

variable {Θ D : Type*} [MetricSpace D] {V W : ℕ → Type*}
    [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] {N : ℕ → ℕ}
    {L : ∀ i, Fin (N i) → Channel Bool (W i) ℝ} {p : Sequence Θ V} {F : Θ → D}

/-- Two common questions on the original survey. The cut between
groups is predetermined but the second question sees all the
received replies from the first group. Require uniform success. -/
def WithFollowup (L : ∀ i, Fin (N i) → Channel Bool (W i) ℝ)
    (p : Sequence Θ V) (I : ℕ → Type*) (F : Θ → D) :=
  ∃ (m l : ℕ → ℕ) (A : ∀ i, Fin (m i) → Channel Bool (W i) ℝ)
    (B : ∀ i, Fin (l i) → Channel Bool (W i) ℝ),
    (∀ i, Split (L i) (A i) (B i)) ∧ TwoRounds A B p I F

/-- A two-round procedure is a valid sequential survey with exactly
the same individual records and links. -/
theorem WithFollowup.prepared {I : ℕ → Type*} (h : WithFollowup L p I F) :
    Prepared L p (fun i => Option (I i)) F := by
  classical
  obtain ⟨m, l, A, B, cut, a, b, q, R, hu⟩ := h
  let g (i) (j : Option (I i)) := j.elim (a i) (b i)
  choose e he using fun i => (cut i).implements (U := V i) (J := Option (I i))
  choose H hh eq using fun i => he i (g i) none (fun w => some (q i w))
  refine ⟨g, H, fun i => R i ∘ e i, hh, fun x ε hε => ?_⟩
  refine (hu.consistent x ε hε).congr fun i => ?_
  unfold error ProbDist.chance ProbDist.expect
  exact (Fintype.sum_equiv (e i) _ _ fun z => by rw [eq]; rfl).symm

theorem WithFollowup.adaptive {I : ℕ → Type*} (h : WithFollowup L p I F) : Adaptive L p F :=
  h.prepared.adaptive

end Sequence

end Rati.Learning.BinaryLink
