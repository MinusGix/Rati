import Rati.Bridge.ActivationMarket
import examples.Activation

/-!
# Individually plausible prices from incompatible scenarios

A workload either has both signals together or apart. Two possible worlds
swap the roles of the two workloads. A hypothetical proposal uses the
trigger valuations of one world and the setup savings of the other.
The paired critics exclude these persistent quotes on a protected market.
-/

namespace ActivationMarketExamples

open Rati.LogicalInduction AdaptiveTests Rati.Bridge.ActivationMarket ActivationExamples

def tables (w i : Bool) : Sheet Bool Bool :=
  ⟨if w = i then together else apart, gain, fee, by intro; norm_num [fee],
    1/10, by norm_num, 1/2⟩

theorem affordable (w i : Bool) : (tables w i).Affordable := by
  norm_num [Sheet.Affordable, tables, gain, fee, Fintype.sum_bool]

theorem prices (i : Bool) :
    (tables i i).saving {false} {true} = 3/20 ∧
    (tables (!i) i).saving {false} {true} = 0 := by
  cases i <;> decide +kernel

def proposal : Market (Claim Bool Bool) ℚ := fun _ q =>
  match q.2 with
  | .inl _ => payout tables true q
  | .inr _ => payout tables false q

theorem plausible (n : ℕ) (q : Claim Bool Bool) :
    ∃ w, proposal n q = payout tables w q := by
  rcases q with ⟨i, T | p⟩
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- Switch workloads if the last published saving on the first is positive. -/
def follow : Selector Bool Bool
  | 0, _ => ⟨false, {false}, {true}⟩
  | n+1, h => ⟨decide (0 < h ⟨n, Nat.lt_succ_self n⟩ (shared false {false} {true})),
      {false}, {true}⟩

theorem sign_change :
    discrepancy follow proposal 0 = -3/20 ∧ ∀ n, discrepancy follow proposal (n+1) = 3/20 := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  change discrepancy follow proposal 1 = 3/20
  decide +kernel

def worlds : WorldStream Bool := WorldStream.const Set.univ

variable (base : ℕ → Adaptive.Policy (Claim Bool Bool))

theorem protected_exists :
    ∃ P, Protected base (audits (fun _ => follow)) worlds (payout tables) P := by
  obtain ⟨P, _, li⟩ := exists_market base (fun _ => follow) worlds tables
    (fun w _ => affordable w)
  exact ⟨P, li⟩

theorem not_protected :
    ¬ Protected base (audits (fun _ => follow)) worlds (payout tables) proposal := by
  intro li
  obtain ⟨C, h⟩ := bounded_disagreement base (fun _ => follow)
    (fun _ => ⟨true, Set.mem_univ _⟩) li 0
  have sq (n : ℕ) : discrepancy follow proposal n ^ 2 = 9/400 := by
    cases n <;> norm_num [sign_change.1, sign_change.2]
  obtain ⟨N, big⟩ := exists_nat_gt (400 * C / 9)
  specialize h N
  simp only [sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ] at h
  linarith

end ActivationMarketExamples
