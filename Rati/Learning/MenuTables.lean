/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.MenuActions

/-!
# A finite set of normalized decision problems

Fix the observation experiment and an action alphabet. Bound each
weighted action by the prior and its scores by one cap per observation.
The resulting compact polytope does not depend on any competitor.
-/

noncomputable section
namespace Rati.Learning.Channel.Menu
open Set Rati.Math

variable {X Y A : Type*} [Fintype X] [Fintype Y]
    (K : Channel X Y ℝ)

/-- Prior, caps, weighted rewards. -/
abbrev Table (X Y A : Type*) := (X → ℝ) × (Y → ℝ) × (X → A → ℝ)

abbrev Constraints (X Y A : Type*) :=
  (Bool × Y) ⊕ Bool ⊕ (A × (X ⊕ X ⊕ Y))

def slack (i : Constraints X Y A) (t : Table X Y A) : ℝ :=
  match i with
  | .inl (false,y) => t.2.1 y
  | .inl (true,y) => 1 - t.2.1 y
  | .inr (.inl false) => (∑ x, t.1 x) - 1
  | .inr (.inl true) => 1 - ∑ x, t.1 x
  | .inr (.inr (a,.inl x)) => t.2.2 x a
  | .inr (.inr (a,.inr (.inl x))) => t.1 x - t.2.2 x a
  | .inr (.inr (a,.inr (.inr y))) => t.2.1 y - value K y (fun x => t.2.2 x a)

def feasible (A : Type*) : Set (Table X Y A) :=
  {t | (∑ x, t.1 x) = 1 ∧ t.2.1 ∈ Icc 0 1 ∧
    ∀ a, (fun x => t.2.2 x a) ∈ actions K t.1 t.2.1}

theorem mem (t : Table X Y A) : t ∈ feasible K A ↔ ∀ i, 0 ≤ slack K i t := by
  simp only [feasible,mem_ofPred_eq,Sum.forall,Prod.forall,Bool.forall_bool,slack,
    actions,mem_inter_iff,mem_Icc,Pi.le_def,Pi.zero_apply,Pi.one_apply,sub_nonneg,
    le_antisymm_iff,and_assoc]
  tauto

theorem lines (i : Constraints X Y A) : AlongLines (slack K i) := by
  rintro u v t
  have s : (∑ x, ((1 + t) • u + (-t) • v).1 x) =
      (1 + t) * (∑ x, u.1 x) - t * ∑ x, v.1 x := by
    simp only [Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,← Finset.mul_sum,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  rcases i with ⟨_|_,y⟩|(_|_)|⟨a,x|x|y⟩
  all_goals simp only [slack]
  · simp; ring
  · simp; ring
  · rw [s]; ring
  · rw [s]; ring
  · simp; ring
  · simp; ring
  rw [show (fun x => ((1 + t) • u + (-t) • v).2.2 x a) =
    (1 + t) • (fun x => u.2.2 x a) + (-t) • (fun x => v.2.2 x a) from rfl,
    value_lines]
  simp
  ring

theorem closed (A : Type*) : IsClosed (feasible K A) := by
  simp_rw [show feasible K A = {t | ∀ i, 0 ≤ slack K i t} from Set.ext (mem K),
    ofPred_forall]
  apply isClosed_iInter
  rintro (⟨_|_,y⟩|(_|_)|⟨a,x|x|y⟩) <;> apply isClosed_le continuous_const <;>
    unfold slack <;> simp only [value] <;> fun_prop

variable [Nonempty A]

def prior {t : Table X Y A} (h : t ∈ feasible K A) : ProbDist X ℝ :=
  ⟨t.1,fun x => le_trans ((h.2.2 (Classical.arbitrary A)).1.1 x)
    ((h.2.2 (Classical.arbitrary A)).1.2 x),h.1⟩

theorem compact (A : Type*) [Nonempty A] : IsCompact (feasible K A) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Table X Y A)) (b := 1))
    (closed K A) ?_
  intro t h
  let π := prior K h
  exact ⟨⟨π.nonneg,h.2.1.1,fun x a => (h.2.2 a).1.1 x⟩,
    π.le_one,h.2.1.2,fun x a => ((h.2.2 a).1.2 x).trans (π.le_one x)⟩

theorem nonempty [Nonempty X] (A : Type*) : (feasible K A).Nonempty := by
  let p : ProbDist X ℝ := ProbDist.uniform
  refine ⟨(p.prob,0,0),p.sum_eq_one,⟨le_rfl,zero_le_one⟩,fun a =>
    ⟨⟨le_rfl,p.nonneg⟩,fun y => ?_⟩⟩
  simp [value]

/-- Recover bounded utilities, choosing zero on prior-null rows. -/
theorem utilities {t : Table X Y A} (h : t ∈ feasible K A) :
    ∃ u : X → A → ℝ, UnitPayoff u ∧ weighted (prior K h) u = t.2.2 := by
  let π := prior K h
  have b (x a) : t.2.2 x a ∈ Icc 0 (π x) := ⟨(h.2.2 a).1.1 x,(h.2.2 a).1.2 x⟩
  refine ⟨fun x a => t.2.2 x a / π x,fun x a => ⟨div_nonneg (b x a).1 (π.nonneg _),
    div_le_one_of_le₀ (b x a).2 (π.nonneg _)⟩,?_⟩
  funext x a
  change π x * (t.2.2 x a / π x) = t.2.2 x a
  rcases (π.nonneg x).eq_or_lt with e|e
  · rw [← e,zero_mul]
    exact (b x a).1.antisymm ((b x a).2.trans_eq e.symm)
  exact mul_div_cancel₀ _ e.ne'

variable [Fintype A]

theorem bounded (π : ProbDist X ℝ) {u : X → A → ℝ} (h : UnitPayoff u) :
    caps K (weighted π u) ∈ Icc 0 1 := by
  have b (y : Y) (a : A) : value K y (fun x => weighted π u x a) ∈ Icc 0 1 := by
    have c := (available K π h a).1
    exact ⟨Finset.sum_nonneg fun x _ => mul_nonneg ((K x).nonneg y) (c.1 x),
      (Finset.sum_le_sum (g := π.prob) fun x _ =>
        (mul_le_of_le_one_left (c.1 x) ((K x).le_one _)).trans (c.2 x)).trans_eq π.sum_eq_one⟩
  constructor <;> intro y
  · obtain ⟨a,d⟩ := finMax_exists (fun i => value K y (fun x => weighted π u x i))
    exact (b y a).1.trans_eq d.symm
  exact finMax_le_iff.mpr fun a => (b y a).2

/-- Given any decision problem, move to the fixed set of tables.
The same replacement gives at least the original advantage to
each possible rival. -/
theorem reduce (π : ProbDist X ℝ) {u : X → A → ℝ} (h : UnitPayoff u) :
    ∃ t ∈ feasible K (Actions X Y), (∑ y, t.2.1 y) = K.bayesValue π u ∧
      ∀ {D : Type*} [Fintype D] (M : Channel X D ℝ), M.bayesValue π u ≤ M.optimum t.2.2 := by
  obtain ⟨v,c,f⟩ := replace_actions K π h
  exact ⟨(π.prob,caps K (weighted π u),v),⟨π.sum_eq_one,bounded K π h,c⟩,
    (sum_caps K _).symm,f⟩

end Rati.Learning.Channel.Menu
