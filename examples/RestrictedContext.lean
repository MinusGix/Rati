import Rati.Bridge.RestrictedContextOrder

/-!
# Three claims can merge, four cannot

Four Boolean events on five worlds have two balanced pairs of differences.
Each triple can share one price. But C + D − A − B is positive on the
last world and zero on every other one. Thus even the two disjoint mergers
A = C and B = D are jointly impossible.

The example uses only the constant stream with every world plausible.
-/

namespace RestrictedContextExamples

open Rati.Bridge.RestrictedContext Rati.LogicalInduction

/-- The rows are the payoffs of A, B, C, D respectively. -/
def events : Fin 4 → Fin 5 → ℚ :=
  ![![1,1,0,0,0], ![0,0,1,1,0], ![1,0,1,0,0], ![0,1,0,1,1]]

def payoff (w : Fin 5) (q : Fin 4 × Unit) : ℚ := events q.1 w

def paths : Set (WorldStream (Fin 5)) := {.const Set.univ}

def sums (μ : Fin 5 → ℚ) : Fin 4 → ℚ :=
  ![μ 0 + μ 1, μ 2 + μ 3, μ 0 + μ 2, μ 1 + μ 3 + μ 4]

theorem sums_eq (μ : Fin 5 → ℚ) (x : Fin 4) :
    aggregate payoff Set.univ μ (x,()) = sums μ x := by
  have list : (points Set.univ : Finset (Fin 5)) = {0,1,2,3,4} := by
    ext w
    rw [mem_points]
    fin_cases w <;> decide
  fin_cases x <;> norm_num [aggregate,list,payoff,events,sums]
  ring

/-- One bit identifies the exceptional event. -/
def isolate (j x : Fin 4) : Bool := decide (x = j)

/-- A different balancing distribution for each exceptional event. -/
def weights : Fin 4 → Fin 5 → ℚ :=
  ![![1,1,2,1,1], ![2,1,1,1,1], ![2,1,2,1,1], ![1,1,1,1,1]]

theorem triple (j : Fin 4) : SupportsOn (isolate j) payoff paths := by
  have pos : ∀ i w, 0 < weights i w := by decide +kernel
  have eq : ∀ i x y, isolate i x = isolate i y → sums (weights i) x = sums (weights i) y := by
    decide +kernel
  refine (supports_iff _ _ _).mpr ?_
  rintro W (rfl : W = .const Set.univ)
  rw [WorldStream.const_limit]
  refine ⟨weights j,fun _ _ => pos _ _,fun z x y h => ?_⟩
  cases z
  exact (sums_eq _ x).trans ((eq j x y h).trans (sums_eq _ y).symm)

theorem every_pair (x y : Fin 4) :
    ∃ store : Fin 4 → Bool, store x = store y ∧ SupportsOn store payoff paths := by
  have others : ∀ a b, ∃ j, isolate j a = isolate j b := by decide
  obtain ⟨j,h⟩ := others x y
  exact ⟨isolate j,h,triple j⟩

/-- Every safe record must prevent at least one of two disjoint mergers. -/
theorem conflict {M : Type} {store : Fin 4 → M} (ok : SupportsOn store payoff paths)
    (ac : store 0 = store 2) (bd : store 1 = store 3) : False := by
  have joint := (supports_iff _ _ _).mp ok (.const Set.univ) rfl
  rw [WorldStream.const_limit] at joint
  obtain ⟨μ,pos,read⟩ := joint
  have forced (x y : Fin 4) (eq : store x = store y) : sums μ x = sums μ y :=
    (sums_eq μ x).symm.trans ((read () eq).trans (sums_eq μ y))
  have a : μ 0 + μ 1 = μ 0 + μ 2 := forced _ _ ac
  have b : μ 2 + μ 3 = μ 1 + μ 3 + μ 4 := forced _ _ bd
  linarith [pos 4 (Set.mem_univ _)]

/-- Two records suffice and one record cannot. -/
theorem memory_iff (M : Type) : (∃ store : Fin 4 → M, SupportsOn store payoff paths) ↔
    Nontrivial M := by
  constructor
  · rintro ⟨store,ok⟩
    by_cases ac : store 0 = store 2
    · exact ⟨store 1,store 3,conflict ok ac⟩
    exact ⟨store 0,store 2,ac⟩
  rintro ⟨a,b,ab⟩
  let encode := fun t : Bool => if t then a else b
  have inj : Function.Injective encode := by
    intro x y
    cases x <;> cases y <;> simp [encode,ab,ab.symm]
  refine ⟨encode ∘ isolate 0,fun W hw => ?_⟩
  obtain ⟨P,safe,read⟩ := triple 0 W hw
  exact ⟨P,safe,fun n z _ _ e => read n z (inj e)⟩

/-- A minimum cardinality exists, yet there is no coarsest feasible record. -/
theorem no_coarsest : ¬ HasCoarsest payoff paths := by
  rintro ⟨M,store,ok,least⟩
  exact conflict ok (least Bool _ (triple 1) rfl) (least Bool _ (triple 0) rfl)

/-- The day-by-day record alternates between two optimal partitions. -/
def alternating (n : ℕ) : Fin 4 → Bool := if n % 2 = 0 then isolate 0 else isolate 1

theorem each_day (n : ℕ) : SupportsOn (alternating n) payoff paths := by
  unfold alternating
  split <;> apply triple

/-- Each partition passes on its own. No safe market can follow this
alternation, even allowing pointwise errors that tend to zero. -/
theorem cannot_alternate : ¬ Dynamic payoff paths alternating := by
  intro ok
  apply conflict ((dynamic_iff _ _ _).mp ok)
  · apply Quot.sound
    intro n
    refine ⟨2*n+1,by omega,?_⟩
    rw [alternating,ite_eq_right (by omega)]
    rfl
  · apply Quot.sound
    intro n
    refine ⟨2*n,by omega,?_⟩
    rw [alternating,ite_eq_left (by omega)]
    rfl

end RestrictedContextExamples
