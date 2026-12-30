import Rati.Bridge.RestrictedContextPrior

/-!
# Two distinctions about a common prior

The two claims pay on world 0 and on its complement. One memory state
forces them to have the same price. With nested evidence supports this
is feasible for a common causal rule but may preclude every fixed prior.
For two overlapping supports, adding their intersection can itself
change which records work under a prior.
-/

namespace RestrictedContextExamples.Prior

open Rati.Bridge.RestrictedContext Rati.LogicalInduction

def store (_ : Bool) := ()

def payoff (w : Fin 3) (q : Bool × Unit) : ℚ :=
  if q.1 = decide (w = 0) then 1 else 0

abbrev left : Set (Fin 3) := {0,1}
abbrev right : Set (Fin 3) := {0,2}

private theorem reads (p : Bool × Unit → ℚ) :
    Reads store p ↔ p (true,()) = p (false,()) := by
  refine ⟨fun h => h () rfl,?_⟩
  intro eq z x y _
  cases z
  cases x <;> cases y <;> first | rfl | exact eq | exact eq.symm

private theorem equations (μ : Fin 3 → ℚ) :
    (Reads store (aggregate payoff left μ) ↔ μ 0 = μ 1) ∧
    (Reads store (aggregate payoff right μ) ↔ μ 0 = μ 2) ∧
    (Reads store (aggregate payoff Set.univ μ) ↔ μ 0 = μ 1 + μ 2) := by
  have a : points left = {0,1} := Finset.ext (by simp [left])
  have b : points right = {0,2} := Finset.ext (by simp [right])
  have c : (points Set.univ : Finset (Fin 3)) = {0,1,2} := by
    ext w
    rw [mem_points]
    fin_cases w <;> decide
  norm_num [reads,aggregate,payoff,a,b,c]

def paths : Set (WorldStream (Fin 3)) := {.const left,.const Set.univ}

/-- On the smaller support take unit weights. On the larger support
double the weight on world 0. A single rule works on both streams. -/
theorem causal : Causal store payoff paths := by
  apply (causal_iff _ _ _).mpr
  apply (supports_iff _ _ _).mpr
  intro W h
  simp only [paths,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl | rfl <;> rw [WorldStream.const_limit]
  · exact ⟨fun _ => 1,fun _ _ => zero_lt_one,(equations _).1.mpr rfl⟩
  have pos : ∀ w, (0 : ℚ) < ![2,1,1] w := by decide +kernel
  exact ⟨![2,1,1],fun w _ => pos w,(equations _).2.2.mpr (by decide +kernel)⟩

/-- The smaller support forces μ₀ = μ₁, so the larger one would
require zero mass on world 2. Both supports are terminal. -/
theorem no_shared_prior : ¬ SharedPrior store payoff (reached paths) := by
  rintro ⟨μ,pos,ok⟩
  have small : left ∈ reached paths := ⟨.const left,Or.inl rfl,0,rfl⟩
  have full : Set.univ ∈ reached paths := ⟨.const Set.univ,Or.inr rfl,0,rfl⟩
  have a := (equations μ).1.mp ((reads_mean_iff _ _ _ pos).mp (ok left small))
  have b := (equations μ).2.2.mp ((reads_mean_iff _ _ _ pos).mp (ok Set.univ full))
  linarith [pos 2]

/-- For overlapping supports, the uniform prior works on both. -/
theorem overlap : SharedPrior store payoff {left,right} := by
  refine ⟨fun _ => 1,fun _ => zero_lt_one,fun S h => ?_⟩
  apply (reads_mean_iff _ _ _ (fun _ => zero_lt_one)).mpr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl | rfl
  · exact (equations _).1.mpr rfl
  exact (equations _).2.1.mpr rfl

/-- The intersection is missing, and its cell cannot balance. The
intersection hypothesis in `shared_iff` cannot simply be dropped. -/
theorem unbalanced_cell : ¬ CellTest store payoff {left,right} := by
  intro h
  have eq : cell {left,right} 0 = {0} := by
    ext w
    fin_cases w <;> simp [cell,left,right]
  have j := h 0 ⟨left,Or.inl rfl,Or.inl rfl⟩
  rw [eq] at j
  obtain ⟨μ,pos,ok⟩ := j
  have one : points ({0} : Set (Fin 3)) = {0} := Finset.ext (by simp)
  have zero : μ 0 = 0 := by simpa [aggregate,payoff,one] using (reads _).mp ok
  exact (pos 0 rfl).ne' zero

end RestrictedContextExamples.Prior
