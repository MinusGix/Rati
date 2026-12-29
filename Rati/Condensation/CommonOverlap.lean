/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CommonPart
import Rati.Learning.LabelRecovery

/-!
# Common labels for noisy observations

Join states that some selected reader cannot separate to a
specified tolerance. Collapse the links for each reader first,
then use the original common part. The component gives a
simultaneous decoding guarantee and an obstruction to finer labels.
-/

noncomputable section
namespace Rati.Condensation.CommonRecovery
open Set Rati.Learning Filter
open scoped Topology

variable {I Θ A : Type} (S : Finset I)

/-- Each link is a pair that a reader is required to treat alike. -/
def view (R : I → Θ → Θ → Prop) (i : I) (x : Θ) : Set Θ :=
  {y | Relation.EqvGen (R i) x y}

def components (R : I → Θ → Θ → Prop) : Θ → Set Θ := part (view R) S

theorem view_eq (R : I → Θ → Θ → Prop) (i : I) (x y : Θ) :
    view R i x = view R i y ↔ Relation.EqvGen (R i) x y := by
  constructor
  · intro h
    change y ∈ view R i x
    rw [h]
    exact .refl _
  intro h
  ext z
  exact ⟨fun e => .trans _ _ _ (.symm _ _ h) e,fun e => .trans _ _ _ h e⟩

theorem factors (R : I → Θ → Θ → Prop) (f : Θ → A) :
    Function.FactorsThrough f (components S R) ↔
      ∀ i ∈ S, ∀ x y, R i x y → f x = f y := by
  rw [components,universal]
  constructor
  · exact fun h i k x y e => h i k ((view_eq _ _ _ _).mpr (.rel _ _ e))
  intro h i k x y e
  have l := (view_eq _ _ _ _).mp e
  clear e
  induction l with
  | rel x y b => exact h i k x y b
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem linked {R : I → Θ → Θ → Prop} {i : I} (k : i ∈ S) {x y : Θ} (h : R i x y) :
    components S R x = components S R y :=
  (factors S R (components S R)).mp (fun _ _ a => a) i k x y h

theorem congr {R T : I → Θ → Θ → Prop}
    (h : ∀ i ∈ S, ∀ x y, R i x y ↔ T i x y) :
    components S R = components S T := by
  have e : Edge (view R) S = Edge (view T) S := by
    funext x y
    apply propext
    exact exists_congr fun i => and_congr_right fun k => by
      rw [view_eq,view_eq,show R i = T i from funext fun x => funext fun y =>
        propext (h i k x y)]
  unfold components part Linked
  rw [e]

variable {Y : I → Type} [∀ i, Fintype (Y i)] (K : ∀ i, Channel Θ (Y i) ℝ)

/-- The threshold uses strict inequality, so zero discards
precisely the pairs of rows with disjoint support. -/
def overlap (t : ℝ) (i : I) (x y : Θ) := t < 1 - tvDist (K i x) (K i y)

abbrev partAt (t : ℝ) := components S (overlap K t)

omit [∀ i, Fintype (Y i)] in
theorem of_views (R : I → Θ → Θ → Prop) (o : (i : I) → Θ → Y i)
    (a : ∀ i ∈ S, ∀ x y, R i x y ↔ o i x = o i y) :
    components S R = part o S := by
  have l (i) (k : i ∈ S) (x y) : view R i x = view R i y ↔ o i x = o i y := by
    rw [view_eq]
    refine ⟨fun h => ?_,fun h => .rel _ _ ((a _ k _ _).mpr h)⟩
    induction h with
    | rel _ _ e => exact (a _ k _ _).mp e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ b c => exact b.trans c
  have e : Edge (view R) S = Edge o S :=
    funext fun x => funext fun y => propext (exists_congr fun i =>
      and_congr_right fun k => l i k x y)
  change part (view R) S = part o S
  unfold part Linked
  rw [e]

/-- For deterministic observations, the zero threshold gives
literally the original partition, with the same component names. -/
theorem deterministic [∀ i, DecidableEq (Y i)] (o : (i : I) → Θ → Y i) :
    partAt S (fun i => Channel.ofDet (o i)) 0 = part o S := by
  apply of_views
  intro i _ x y
  change 0 < 1 - tvDist (ProbDist.dirac (o i x) (R := ℝ)) (ProbDist.dirac (o i y)) ↔ _
  rw [Channel.tvDist_point, ProbDist.dirac_apply]
  split <;> simp_all only [sub_self, sub_zero, zero_lt_one, lt_self_iff_false]

theorem full_support {i : I} (k : i ∈ S) (a : Y i) (h : ∀ x, 0 < K i x a)
    (x y : Θ) : partAt S K 0 x = partAt S K 0 y := by
  apply linked S (R := overlap K 0) k
  unfold overlap
  rw [← sum_min_eq_one_sub_tvDist]
  exact Finset.sum_pos' (fun z _ => le_min ((K i x).nonneg z) ((K i y).nonneg z))
    ⟨a, Finset.mem_univ a, lt_min (h x) (h y)⟩

variable [Fintype A] [DecidableEq A] {f : Θ → A} {t : ℝ}

/-- A uniformly t/2-accurate label is constant on each component,
even if its individual decoders are randomized. -/
theorem necessary (h : ∀ i ∈ S, (K i).Simulates (Channel.ofDet f) (t / 2)) :
    Function.FactorsThrough f (partAt S K t) := by
  apply (factors S (overlap K t) f).mpr
  intro i k x y a
  by_contra v
  unfold overlap at a
  linarith only [a,(h i k).label_overlap v]

variable [Nonempty Θ]

/-- Maximum likelihood followed by the component map works for
each selected reader. This bound applies to its coarsenings too. -/
theorem sufficient [Fintype Θ] (p : 0 ≤ t) (h : Function.FactorsThrough f (partAt S K t))
    {i : I} (k : i ∈ S) :
    (K i).Simulates (Channel.ofDet f) (↑(Fintype.card Θ - 1) * t) := by
  classical
  apply Channel.simulates_label
  intro x
  let r (y : Θ) := if f x = f y then (0 : ℝ) else 1 - tvDist (K i x) (K i y)
  have a (y) : r y ≤ t := by
    unfold r
    split
    · exact p
    next b => exact le_of_not_gt fun m => b ((factors S (overlap K t) f).mp h i k x y m)
  change (∑ y, r y) ≤ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),show r x = 0 by simp [r],add_zero]
  refine (Finset.sum_le_sum fun y _ => a y).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ]

open scoped Classical in
theorem decode [Fintype Θ] (p : 0 ≤ t) {i : I} (k : i ∈ S) :
    (K i).Simulates (Channel.ofDet (partAt S K t)) (↑(Fintype.card Θ - 1) * t) :=
  sufficient S K p (fun _ _ e => e) k

theorem exact_iff [Finite Θ] :
    Function.FactorsThrough f (partAt S K 0) ↔
      ∀ i ∈ S, (K i).BlackwellDominates (Channel.ofDet f) := by
  let _ := Fintype.ofFinite Θ
  constructor
  · intro h i k
    simpa only [mul_zero,Channel.simulates_zero] using sufficient S K le_rfl h k
  intro h
  apply necessary S K
  simpa only [zero_div,Channel.simulates_zero]

end Rati.Condensation.CommonRecovery
