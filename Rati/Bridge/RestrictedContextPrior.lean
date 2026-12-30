/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContext

/-!
# What changes when all posteriors must come from one prior?

A general safe rule needs one balancing vector on each possible terminal
support. Conditioning a single strictly positive prior can demand more.
For a family closed under nonempty intersections, exactly the cells of
its membership partition must balance separately. In particular, along
one decreasing chain every group of hypotheses eliminated together has
to balance, as do the survivors.

Sufficiency of the cell test holds for arbitrary families. The closure
hypothesis is only used to extract individual cells from prior equations.
-/

namespace Rati.Bridge.RestrictedContext

open Finset Rati.LogicalInduction Rati.LogicalInduction.FinitePosterior

variable {X Z M H : Type} (store : X → M) (v : H → X × Z → ℚ) (F : Set (Set H))

/-- Hypotheses with the same pattern of membership in the whole family. -/
def cell (w : H) : Set H := {u | ∀ S ∈ F, u ∈ S ↔ w ∈ S}

/-- Disjoint supports need not have their empty intersection listed. -/
def Meets : Prop := ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty → S ∩ T ∈ F

variable [Finite H]

/-- Simultaneous conditional-mean pricing on every specified support. -/
def SharedPrior : Prop :=
  ∃ μ : H → ℚ, (∀ w, 0 < μ w) ∧ ∀ S ∈ F, Reads store (mean v S μ)

/-- Cells outside the union of all observations impose no constraints. -/
def CellTest : Prop := ∀ w, (∃ S ∈ F, w ∈ S) → Joint store v (cell F w)

private theorem no_points : points (∅ : Set H) = ∅ := Finset.ext (by simp)

private theorem reads_empty (μ : H → ℚ) : Reads store (aggregate v ∅ μ) := by
  intro z x y _
  simp [aggregate,no_points]

/-- Normalization has no effect on the record, including for empty supports. -/
theorem reads_mean_iff (S : Set H) {μ : H → ℚ} (pos : ∀ w, 0 < μ w) :
    Reads store (mean v S μ) ↔ Reads store (aggregate v S μ) := by
  rcases S.eq_empty_or_nonempty with rfl | liveS
  · exact ⟨fun _ => reads_empty store v μ,fun _ _ _ _ _ => by simp [mean,no_points]⟩
  have mass := mass_pos liveS (μ := μ) (fun w _ => pos w)
  exact ⟨fun h z _ _ e => (div_left_inj₀ mass.ne').mp (h z e),
    fun h z _ _ e => (div_left_inj₀ mass.ne').mpr (h z e)⟩

/-- Without any closure assumption, one finite collection of equations
pooled across supports suffices. The choice of tests is independent of
the proposed prior. Finding them need not be computable. -/
theorem prior_finite_test :
    ∃ s : Finset ({S // S ∈ F} × Test store Z),
      s.card ≤ (points (Set.univ : Set H)).card ∧ ∀ μ : H → ℚ, (∀ w, 0 < μ w) →
        ((∀ p ∈ s, aggregate v p.1.val μ (p.2.left,p.2.query) =
          aggregate v p.1.val μ (p.2.right,p.2.query)) ↔
        ∀ S ∈ F, Reads store (mean v S μ)) := by
  classical
  let d := fun (p : {S // S ∈ F} × Test store Z) w =>
    if w ∈ p.1.val then gap v (spread store) p.2 w else 0
  obtain ⟨s,hs,test⟩ := Rati.Math.Stiemke.finite_test (points Set.univ) d
  refine ⟨s,hs,fun μ pos => ?_⟩
  have eq (p : {S // S ∈ F} × Test store Z) :
      (∑ w ∈ points Set.univ, μ w * d p w) = 0 ↔
      aggregate v p.1.val μ (p.2.left,p.2.query) =
        aggregate v p.1.val μ (p.2.right,p.2.query) := by
    have cut : (points Set.univ).filter (· ∈ p.1.val) = points p.1.val :=
      Finset.ext (by simp)
    simp only [d,mul_ite,mul_zero,← sum_filter,cut,spread_gap,mul_sub,
      sum_sub_distrib,sub_eq_zero,aggregate]
  constructor
  · intro ok S hS
    have all := test μ (fun p hp => (eq p).mpr (ok p hp))
    exact (reads_mean_iff store v S pos).mpr fun z x y hit =>
      (eq (⟨S,hS⟩,⟨x,y,hit,z⟩)).mp (all _)
  intro ok p _
  exact (reads_mean_iff store v p.1.val pos).mp (ok _ p.1.property) p.2.query p.2.same

private theorem reads_diff {μ : H → ℚ} {S T : Set H}
    (sub : T ⊆ S) (hS : Reads store (aggregate v S μ))
    (hT : Reads store (aggregate v T μ)) : Reads store (aggregate v (S \ T) μ) := by
  classical
  have diff : points (S \ T) = points S \ points T := Finset.ext (by simp)
  have le : points T ⊆ points S := fun _ h => mem_points.mpr (sub (mem_points.mp h))
  intro z x y e
  simp only [aggregate,diff,sum_sdiff_eq_sub le]
  exact congrArg₂ (· - ·) (hS z e) (hT z e)

private def slice (w : H) (s : Finset (Set H)) : Set H :=
  {u | ∀ T ∈ s, u ∈ T ↔ w ∈ T}

private theorem read_slice (closed : Meets F) {μ : H → ℚ}
    (ok : ∀ S ∈ F, Reads store (aggregate v S μ))
    (w : H) (s : Finset (Set H)) (hs : ∀ T ∈ s, T ∈ F) :
    ∀ S ∈ F, Reads store (aggregate v (S ∩ slice w s) μ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have full : slice w ∅ = Set.univ := Set.ext (by simp [slice])
    simpa only [full,Set.inter_univ] using ok
  | @insert T s _ ih =>
    intro S hS
    have hT := hs T (mem_insert_self _ _)
    specialize ih (fun U hU => hs U (mem_insert_of_mem hU))
    have both : Reads store (aggregate v ((S ∩ T) ∩ slice w s) μ) := by
      rcases (S ∩ T).eq_empty_or_nonempty with empty | liveST
      · rw [empty,Set.empty_inter]
        exact reads_empty store v μ
      exact ih _ (closed S hS T hT liveST)
    by_cases seen : w ∈ T
    · have eq : S ∩ slice w (insert T s) = (S ∩ T) ∩ slice w s := by
        ext u
        simp [slice,seen,and_assoc]
      rw [eq]
      exact both
    have eq : S ∩ slice w (insert T s) =
        (S ∩ slice w s) \ ((S ∩ T) ∩ slice w s) := by
      have drop : slice w (insert T s) = slice w s \ T := by
        ext u
        simp [slice,seen,and_comm]
      rw [drop]
      ext u
      simp only [Set.mem_inter_iff,Set.mem_sdiff]
      tauto
    rw [eq]
    exact reads_diff store v (fun _ h => ⟨h.1.1,h.2⟩) (ih S hS) both

theorem cells_of_prior (closed : Meets F) (h : SharedPrior store v F) :
    CellTest store v F := by
  obtain ⟨μ,pos,read⟩ := h
  rintro w ⟨S,hS,hw⟩
  refine ⟨μ,fun u _ => pos u,?_⟩
  have eq : S ∩ slice w (points F) = cell F w := by
    have h : slice w (points F) = cell F w := Set.ext (by simp [slice,cell])
    rw [h,Set.inter_eq_right]
    exact fun _ hu => (hu S hS).mpr hw
  rw [← eq]
  exact read_slice store v F closed (fun T hT => (reads_mean_iff store v T pos).mp (read T hT))
    w _ (fun _ ht => mem_points.mp ht) S hS


/-- Add the cellwise vectors, extended by zero. A cell may be counted
more than once. Each copy still balances and the sum is positive. -/
theorem prior_of_cells (h : CellTest store v F) : SharedPrior store v F := by
  classical
  have each (w : H) : ∃ ν : H → ℚ, (∀ u ∈ cell F w, 0 < ν u) ∧
      ∀ S ∈ F, Reads store (aggregate v (S ∩ cell F w) ν) := by
    have localWeight : ∃ ν : H → ℚ, (∀ u ∈ cell F w, 0 < ν u) ∧
        ((∃ S ∈ F, w ∈ S) → Reads store (aggregate v (cell F w) ν)) := by
      by_cases seen : ∃ S ∈ F, w ∈ S
      · obtain ⟨ν,pos,read⟩ := h w seen
        exact ⟨ν,pos,fun _ => read⟩
      exact ⟨fun _ => 1,fun _ _ => zero_lt_one,fun yes => (seen yes).elim⟩
    obtain ⟨ν,pos,read⟩ := localWeight
    refine ⟨ν,pos,fun S hS => ?_⟩
    by_cases seen : w ∈ S
    · rw [Set.inter_eq_right.mpr (show cell F w ⊆ S from fun _ hu => (hu S hS).mpr seen)]
      exact read ⟨S,hS,seen⟩
    have disjoint : S ∩ cell F w = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hu => seen ((hu.2 S hS).mp hu.1)
    rw [disjoint]
    exact reads_empty store v ν
  choose ν ok using each
  let μ := fun u : H => ∑ w ∈ points Set.univ, if u ∈ cell F w then ν w u else 0
  have pos (u : H) : 0 < μ u := by
    have self : u ∈ cell F u := fun _ _ => Iff.rfl
    refine sum_pos' (fun w _ => ?_) ⟨u,mem_points.mpr (Set.mem_univ _),?_⟩
    · split
      · next hu => exact ((ok w).1 u hu).le
      · exact le_rfl
    rw [ite_eq_left self]
    exact (ok u).1 u self
  refine ⟨μ,pos,fun S hS => (reads_mean_iff store v S pos).mpr ?_⟩
  have split (q : X × Z) : aggregate v S μ q =
      ∑ w ∈ points Set.univ, aggregate v (S ∩ cell F w) (ν w) q := by
    simp only [aggregate,μ,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    have cut : points (S ∩ cell F w) = (points S).filter (· ∈ cell F w) :=
      Finset.ext (by simp)
    rw [cut,sum_filter]
    simp only [ite_mul,zero_mul]
  intro z x y e
  dsimp only
  rw [split,split]
  exact sum_congr rfl fun w _ => (ok w).2 S hS z e

/-- A prior exists iff every membership cell that occurs in an observation
passes the same local test used for an unrestricted choice of market. -/
theorem shared_iff (closed : Meets F) :
    SharedPrior store v F ↔ CellTest store v F :=
  ⟨cells_of_prior store v F closed, prior_of_cells store v F⟩

/-- All supports where a record must supply a price, including transients. -/
def reached (streams : Set (WorldStream H)) : Set (Set H) :=
  {S | ∃ W ∈ streams, ∃ n, W.atDay n = S}

theorem safe_mean (W : WorldStream H) {μ : H → ℚ} (pos : ∀ w, 0 < μ w) :
    IsLogicalInductorStream W v Set.univ (fun n => mean v (W.atDay n) μ) := by
  refine all_traders (μ := μ) ?_ (fun w _ => pos w)
  intro n q
  change ∑ w ∈ points (W.atDay n), μ w * (v w q - mean v (W.atDay n) μ q) = 0
  rcases (W.atDay n).eq_empty_or_nonempty with empty | liveS
  · simp [empty,no_points]
  exact mean_fair v liveS (fun w _ => pos w) 0 q

/-- Exact price factorization on every date under one prior, across all
admissible streams. Safety follows for every trading schedule. -/
theorem conditioning_iff (streams : Set (WorldStream H)) (closed : Meets (reached streams)) :
    (∃ μ : H → ℚ, (∀ w, 0 < μ w) ∧ ∀ W ∈ streams,
      IsLogicalInductorStream W v Set.univ (fun n => mean v (W.atDay n) μ) ∧
      ∀ n, Reads store (mean v (W.atDay n) μ)) ↔
      CellTest store v (reached streams) := by
  rw [← shared_iff store v _ closed]
  constructor
  · rintro ⟨μ,pos,ok⟩
    refine ⟨μ,pos,?_⟩
    rintro _ ⟨W,hW,n,rfl⟩
    exact (ok W hW).2 n
  rintro ⟨μ,pos,read⟩
  exact ⟨μ,pos,fun W hW => ⟨safe_mean v W pos,fun n => read _ ⟨W,hW,n,rfl⟩⟩⟩

end Rati.Bridge.RestrictedContext
