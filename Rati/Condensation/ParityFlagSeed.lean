/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagLift

/-!
# Removing the seed at equality

Revealing the independent seed to one reader makes a table with no
greater cost. The equality case of conditional entropy then rules out
any genuine use of that seed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

open Priority TwoReader
variable {n : Noise} {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V} {s : E → S}

/-- All shared records obtained from the two pinned flags in either order,
allowing arbitrary names for the three realized labels. -/
def PinnedShared (n : Noise) (μ : Law U) (ν : Law V) (proj : E → World U V) (s : E → S) : Prop :=
  ∃ f, PinnedTable n (Axis.ofMask μ) (Axis.ofMask ν) f ∧ s = f ∘ proj

omit [Fintype E] in
theorem PinnedShared.deterministic (form : PinnedShared n μ ν proj s) :
    Function.FactorsThrough s proj := by
  obtain ⟨f,_,rfl⟩ := form
  exact fun _ _ eq => congrArg f eq

variable (h : High n) (push : ρ.Push (law n μ ν) proj)
include push

variable (classify : ∀ {I : Type} [Fintype I] (x : Axis I) (t : I × (Bool × V) → S),
    ρ.SameLaw s (Axis.table n x (Axis.ofMask ν)) t →
    Axis.cost n x (Axis.ofMask ν) t ≤ pinScore n → AtPin n x (Axis.ofMask ν) t)
include classify

/-- The extra seed cannot change an optimal shared record. Equality in
the first singleton budget allows the label to be spliced with any seed
on that row. In a pinned table a shared label is already enough to
identify the other row's entry in the original column. -/
private theorem seed_fixed (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ pinScore n) :
    Function.FactorsThrough s proj := by
  obtain ⟨I,_,x,e,lift,reads,right,le⟩ := Axis.reveal push s
  let τ := Axis.table n x (Axis.ofMask ν)
  let u := (obs false ∘ proj) ∘ e
  have tight := classify x (s ∘ e) (Law.SameLaw.symm (lift.mass s)) (le.trans cheap)
  have given : τ.given (s ∘ e) Prod.fst = τ.given (s ∘ e) u := by
    have a : τ.given (s ∘ e) u = ρ.given s (obs false ∘ proj) :=
      lift.given s (obs false ∘ proj)
    rw [objective,max_le_iff,max_le_iff] at cheap
    exact (τ.given_le _ reads).antisymm (a.trans_le (cheap.1.1.trans_eq tight.first.symm))
  have ind := (τ.given_refinement (s ∘ e) reads).2.mp given
  intro a b eq
  obtain ⟨⟨i,j⟩,rfl⟩ := lift.surjective a
  obtain ⟨⟨k,l⟩,rfl⟩ := lift.surjective b
  have col : j = l := (right (i, j)).symm.trans ((congrArg Prod.snd eq).trans (right (k, l)))
  subst l
  have row : u (i, j) = u (k, j) := congrArg (obs false) eq
  obtain ⟨⟨z,w⟩,pair,line⟩ := ind.splice row
  change z = k at line
  subst z
  exact tight.form.row_eq i k j ⟨w,congrArg Prod.fst pair⟩

/-- Only tables with the given label law need to be classified. -/
theorem pinned_of_matching (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ pinScore n) :
    PinnedShared n μ ν proj s := by
  have ne : Nonempty E := by
    by_contra! empty
    simpa using ρ.p.sum_eq_one
  have : Nonempty S := ne.map s
  obtain ⟨f,hf⟩ := (Function.factorsThrough_iff s).mp (seed_fixed push classify cheap)
  have same (a b : E) : s a = s b ↔ f (proj a) = f (proj b) := by rw [hf]; rfl
  rw [Local.objective_eq push same] at cheap
  have dist : ρ.SameLaw s (Axis.table n (Axis.ofMask μ) (Axis.ofMask ν)) f := by
    rw [hf]
    intro z
    exact (push.mass f z).trans ((Axis.ofMask_push n μ ν).mass f z).symm
  exact ⟨f,(classify _ _ dist cheap).form,hf⟩

omit classify
include h

theorem High.shared_of_le (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ pinScore n) :
    PinnedShared n μ ν proj s :=
  pinned_of_matching push (fun _ _ _ => h.classify) cheap

theorem High.deterministic (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ pinScore n) :
    Function.FactorsThrough s proj :=
  (h.shared_of_le push cheap).deterministic

theorem High.shared_iff : objective ρ (fun i => obs i ∘ proj) s = pinScore n ↔
    PinnedShared n μ ν proj s := by
  refine ⟨fun eq => h.shared_of_le push eq.le,?_⟩
  rintro ⟨f,form,rfl⟩
  rw [Local.objective_eq push (f := f) (s := f ∘ proj) (fun _ _ => Iff.rfl)]
  exact h.table_iff.mpr form

omit h in
/-- The two singleton costs and entropy of the message depend only on
the pinned rates, for any realizing mask laws or extension. -/
theorem PinnedShared.budgets (root : Pinned n (pinScore n)) (form : PinnedShared n μ ν proj s) :
    ρ.H s = information n + pinScore n ∧
      ∀ i, ρ.given s (obs i ∘ proj) = pinScore n := by
  obtain ⟨f,t,rfl⟩ := form
  have tight := t.tight root
  have tab := Axis.ofMask_push n μ ν
  let τ := Axis.table n (Axis.ofMask μ) (Axis.ofMask ν)
  refine ⟨(push.H f).trans ((tab.H f).symm.trans tight.entropy),?_⟩
  intro i
  rw [push.given,← tab.given]
  have left : τ.given f (obs false) = τ.given f Prod.fst :=
    congrArg₂ (· - ·) (τ.H_congr (by simp [obs])) (τ.H_congr (by simp [obs]))
  have right : τ.given f (obs true) = τ.given f Prod.snd :=
    congrArg₂ (· - ·) (τ.H_congr (by simp [obs])) (τ.H_congr (by simp [obs]))
  cases i
  · exact left.trans tight.first
  · exact right.trans tight.second

/-- At every optimum the three pairwise mutual informations agree. -/
theorem High.budgets (form : PinnedShared n μ ν proj s) :
    ρ.H s = information n + pinScore n ∧
      ∀ i, ρ.given s (obs i ∘ proj) = pinScore n :=
  form.budgets push h.pin

end Rati.Condensation.NoisyParity.Masks.Weak
