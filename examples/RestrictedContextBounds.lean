import Rati.Bridge.RestrictedContextOrder
import Rati.Bridge.RestrictedContextLearning

/-!
# Sharpness of finite-memory tests

A unary threshold machine needs the entire probe depth in the capacity test.
A sequence of binary records on infinitely many inputs separates pointwise
approximation from exact factorization at every date.
-/

namespace RestrictedContextExamples

open Rati.Bridge Rati.Bridge.RestrictedContext Rati.LogicalInduction
  Rati.Condensation.ContextLearning

namespace Depth

def advance (x : ℕ) (_ : Unit) := x + 1

def output (k x : ℕ) (_ : Unit) : ℚ := if x < k then 0 else 1

def reps (k : ℕ) (i : Fin (k + 1)) := i.val

theorem value_at (k x : ℕ) (z : List Unit) (w : Unit) :
    future advance (output k) x z w = if x + z.length < k then 0 else 1 := by
  have length (a : ℕ) : z.foldl advance a = a + z.length := by
    induction z generalizing a with
    | nil => rfl
    | cons _ _ ih => rw [List.foldl_cons, ih, List.length_cons, advance]; omega
  rw [future, length]
  rfl

theorem cover (k : ℕ) : Covers advance (output k) (reps k) := by
  intro x
  refine ⟨⟨min x k,by omega⟩,?_⟩
  funext z w
  rw [value_at,value_at,reps]
  dsimp only
  split_ifs <;> first | rfl | omega

/-- Merging states 0 and 1 fools all tests shorter than k−1, including
even tests of the original outputs before any weighting. -/
theorem misses (k : ℕ) (pos : 0 < k) :
    ∃ f : Fin (k+1) → Fin k, ∀ i j, f i = f j → ∀ z : List Unit, z.length < k - 1 →
      future advance (output k) (reps k i) z = future advance (output k) (reps k j) z := by
  refine ⟨fun i => ⟨i.val - 1,by omega⟩,fun i j same z hz => ?_⟩
  have eq : i.val - 1 = j.val - 1 := congrArg Fin.val same
  funext w
  rw [value_at,value_at,reps,reps]
  split_ifs <;> first | rfl | omega

/-- There are k+1 distinct behaviors. A k-state record cannot work.
Together with `misses` and `cover` this shows the strict word-length
bound in `labels_iff` cannot be reduced, for any positive k. -/
theorem impossible (k : ℕ) :
    ¬ ∃ store : ℕ → Fin k,
      SupportsOn store (ContextMarket.payoff advance (output k)) Set.univ := by
  rintro ⟨store,ok⟩
  have exactFuture := ContextMarket.necessary _ _ _ ((unrestricted _ _ _).mp ok)
  have diff (i j : Fin (k+1)) (h : i < j) :
      future advance (output k) (reps k i) ≠ future advance (output k) (reps k j) := by
    intro same
    have e := congrFun (congrFun same (List.replicate (k - j.val) ())) ()
    rw [value_at,value_at,reps,reps,List.length_replicate,ite_eq_left (by omega),
      ite_eq_right (by omega)] at e
    exact zero_ne_one e
  have inj : Function.Injective (store ∘ reps k) := by
    intro i j same
    by_contra h
    rcases lt_or_gt_of_ne h with lt | gt
    · exact diff i j lt (exactFuture same)
    exact diff j i gt (exactFuture same.symm)
  have le := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at le
  exact Nat.not_succ_le_self k le

end Depth

namespace Moving

/-- Today's code makes one new merger with the only true input. -/
def code (n x : ℕ) : Bool := decide (x = 0 ∨ x = n+1)

def payoff (_ : Unit) (q : ℕ × Unit) : ℚ := if q.1 = 0 then 1 else 0

/-- Any specific input is misclassified only finitely often. -/
theorem pointwise : Dynamic payoff Set.univ code := by
  apply (dynamic_iff _ _ _).mpr
  apply (quotient_iff _ _ _).mpr
  intro W _
  refine ⟨fun _ => 1,fun _ _ => zero_lt_one,fun x y recur z => ?_⟩
  obtain ⟨n,hn,hit⟩ := recur (max x y)
  have h : (x = 0) = (y = 0) := by
    simpa [code,show x ≠ n+1 by omega,show y ≠ n+1 by omega] using hit
  simp [aggregate,payoff,h]

/-- Against exact factorization, a predetermined two-leg schedule
makes a certain unit profit every day, even on a single world. -/
theorem no_exact (P : Market (ℕ × Unit) ℚ) (reads : ∀ n, Reads (code n) (P n)) :
    ¬ IsLogicalInductorStream (.const Set.univ) payoff Set.univ P := by
  let T : Trader (ℕ × Unit) ℚ :=
    fun n => Finsupp.single (0,()) 1 + Finsupp.single (n+1,()) (-1)
  have gain (n : ℕ) (w : Unit) : dayProfit P payoff T w n = 1 := by
    have eq : P n (0,()) = P n (n+1,()) := reads n () (by simp [code])
    unfold dayProfit T
    rw [portfolioProfit_add,portfolioProfit_single,portfolioProfit_single,eq]
    simp [payoff]
  intro safe
  exact safe T (Set.mem_univ _)
    (exploitsStream_of_nonneg_and_inf_gain (w := ()) (by simp) (ε := 1) zero_lt_one
      (fun n w _ => (gain n w).trans_ge zero_le_one)
      (fun n => ⟨n,le_rfl,(gain n ()).ge⟩))

end Moving

end RestrictedContextExamples
