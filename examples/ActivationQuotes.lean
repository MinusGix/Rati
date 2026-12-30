import Rati.LogicalInduction.AdaptiveIdentity

/-!
# A shared fee changes a real trigger choice

Five claims about two possible ledgers. A is signal 6. B is either 7 or 15.
Each plan pays setup on first use. The fifth claim pays only the shared
setup charge, without the common offset. Aggregates are inputs measured in
raw heartbeats and independently reconstructed by `activation_quotes.py`.

The initial predictor adds net gains and therefore pays the shared setup
twice. A critic picks which sign of the accounting identity to test from
the last published quotes. A failed check makes the proposer add the
omitted credit. This tests price consistency on two fixed tables, not
forecast accuracy on another sample.
-/

namespace ActivationQuotes

open Rati.LogicalInduction Rati.LogicalInduction.Adaptive
open Rati.LogicalInduction.AdaptiveTests Rati.LogicalInduction.MovingClaims

inductive Claim where
  | skip | left | right | union | shared
  deriving DecidableEq, Repr

open Claim

structure Ledger where
  count : ℕ
  left : ℤ
  right : ℤ
  union : ℤ
  shared : ℕ

def train : Ledger := ⟨103, -1228439, 13354682, 13539699, 1413456⟩
def validation : Ledger := ⟨17, -656668, 1200131, 900619, 357156⟩

def prices (t : Ledger) (c : Claim) : ℚ :=
  let scale : ℚ := 500000 * t.count
  match c with
  | .skip => 1/2
  | .left => 1/2 + t.left / scale
  | .right => 1/2 + t.right / scale
  | .union => 1/2 + t.union / scale
  | .shared => t.shared / scale

def worlds : WorldStream Bool := .const Set.univ

def payoff (w : Bool) := prices (if w then validation else train)

def table := Proposer.finiteTable worlds payoff (dec := fun _ _ => isTrue (Set.mem_univ _))

theorem unit : ∀ w ∈ worlds.atDay 0, ∀ c, 0 ≤ payoff w c ∧ payoff w c ≤ 1 := by
  intro w _ c
  cases w <;> cases c <;> decide +kernel

def gap (v : Claim → ℚ) := v left + v right + v shared - v union - v skip

theorem accounting (w : Bool) : gap (payoff w) = 0 := by cases w <;> decide +kernel

def test (positive : Bool) : Test Claim :=
  let q : ℚ := if positive then 1 else -1
  ⟨[(left,q), (right,q), (shared,q), (union,-q), (skip,-q)], 0, 1024, by decide⟩

def quote (sign : Bool) (v : Claim → ℚ) : ℚ := if sign then gap v else -gap v

theorem exact_value (sign : Bool) (v : Claim → ℚ) : (test sign).quote v = quote sign v := by
  cases sign <;> simp [test, Test.quote, quote, gap] <;> ring

def sign : (n : ℕ) → (Fin n → Claim → ℚ) → Bool
  | 0, _ => false
  | n+1, h => decide (0 < gap (h ⟨n, Nat.lt_succ_self n⟩))

/-- The first bank only probes yesterday's sign. In the second bank critic
zero always detects a missing credit, the others detect an excess credit. -/
def audits (both : Bool) (k : ℕ) : Audit Claim := fun n h =>
  test (if both then decide (k = 0) else sign n h)

def naive (c : Claim) : ℚ :=
  if c == union then prices train left + prices train right - prices train skip else prices train c

theorem naive_unit : ∀ c, 0 ≤ naive c ∧ naive c ≤ 1 := by
  intro c
  cases c <;> decide +kernel

theorem correct (s : Bool) (w : Bool) : (test s).quote (payoff w) = (test s).upper := by
  rw [exact_value]
  cases s <;> simp [quote, accounting, test]

def rule (both : Bool) : Rule Claim := fun n h =>
  if Identity.accepts (audits both) h.val n naive then ⟨naive, naive_unit⟩
  else ⟨prices train, unit false (Set.mem_univ _)⟩

def published (both : Bool) := Rule.market (rule both)

theorem zero (s : Bool) : (test s).loss (prices train) = 0 := by
  have eq : (test s).quote (prices train) = (test s).upper := correct s false
  simp [Test.loss, Test.excess, eq]

theorem protectedPrices (both : Bool) :
    IsLogicalInductorStream worlds payoff
      (Set.range fun k => (Identity.policies (audits both) k).toTrader (published both))
      (published both) := by
  apply Rule.li (rule both) table unit
  intro n h
  apply (Identity.accepts_iff table (audits both) h.val n (rule both n h).val
    ⟨false, Set.mem_univ _⟩
    (fun _ _ _ _ w _ => correct _ w)).mp
  unfold rule
  split
  · assumption
  · have z (k : ℕ) : (selected (audits both k) h.val n).loss (prices train) = 0 := zero _
    change Identity.accepts (audits both) h.val n (prices train) = true
    simp only [Identity.accepts, decide_eq_true_eq, Identity.charge, z, mul_zero,
      Finset.sum_const_zero]
    positivity

theorem decision :
    naive union < naive right ∧ prices train right < prices train union ∧
      prices validation union < prices validation right := by decide +kernel

theorem raw_gap : 0 < gap naive := by decide +kernel

theorem raw_loss : 1/2 < (test true).loss naive ∧ (test true).loss naive ≤ 1 := by
  decide +kernel

theorem no_charge : (test false).loss naive = 0 := by decide +kernel

/-- From day one, a positive test in slot zero suffices for rejection. -/
theorem reject (both : Bool) (h : Market Claim ℚ) (n : ℕ)
    (active : selected (audits both 0) h (n + 1) = test true) :
    Identity.accepts (audits both) h (n+1) naive = false := by
  have lower : (1/2 : ℚ)^(0+1 : ℕ) * (selected (audits both 0) h (n+1)).loss naive ≤
      Identity.charge (audits both) h (n+1) naive := by
    apply Finset.single_le_sum (f := fun k : ℕ => (1/2 : ℚ)^(k+1) *
      (selected (audits both k) h (n+1)).loss naive)
    · exact fun k _ => mul_nonneg (by positivity)
        (mul_nonneg (selected (audits both k) h (n+1)).nonneg (sq_nonneg _))
    · simp
  have rate : (1/2 : ℚ)^(n+1+1) ≤ (1/2 : ℚ)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [active, pow_one] at lower
  apply decide_eq_false
  linarith [raw_loss.1]

theorem first (both : Bool) : published both 0 = naive := by
  rw [published, Rule.market_eq]
  have ok : Identity.accepts (audits both) (Rule.history (rule both) 0).val 0 naive = true := by
    cases both <;> decide +kernel
  rw [rule, ite_eq_left ok]

theorem next_day (n : ℕ) : published false (n+1) =
    if 0 < gap (published false n) then prices train else naive := by
  let h := Rule.history (rule false) (n+1)
  have prev : h.val n = published false n := Rule.past _ _ _ (Nat.lt_succ_self _)
  have sel (k : ℕ) : selected (audits false k) h.val (n+1) =
      test (decide (0 < gap (published false n))) := by
    simp [selected, audits, sign, prev]
  rw [show published false (n+1) = (rule false (n+1) h).val from Rule.market_eq _ _]
  by_cases pos : 0 < gap (published false n)
  · have bad := reject false h.val n (by rw [sel, decide_eq_true pos])
    rw [rule, ite_eq_right (by simp [bad]), ite_eq_left pos]
  · have ok : Identity.accepts (audits false) h.val (n+1) naive = true := by
      simp only [Identity.accepts, decide_eq_true_eq, Identity.charge, sel,
        decide_eq_false pos, no_charge, mul_zero, Finset.sum_const_zero]
      positivity
    rw [rule, ite_eq_left ok, ite_eq_right pos]

/-- A single sign chosen from yesterday's quotes leaves an exploitable cycle. -/
theorem alternating (n : ℕ) :
    published false (2*n) = naive ∧ published false (2*n+1) = prices train := by
  have next (i : ℕ) (hi : published false i = naive) :
      published false (i+1) = prices train := by rw [next_day, hi, ite_eq_left raw_gap]
  induction n with
  | zero => exact ⟨first _, next _ (first _)⟩
  | succ n ih =>
    have eq : gap (prices train) = 0 := accounting false
    have restart : published false (2*(n+1)) = naive := by
      rw [show 2*(n+1) = 2*n+1+1 by omega, next_day, ih.2, eq, ite_eq_right (by simp)]
    exact ⟨restart, next _ restart⟩

theorem corrected (n : ℕ) : published true (n+1) = prices train := by
  rw [published, Rule.market_eq]
  have bad := reject true (Rule.history (rule true) (n+1)).val n rfl
  rw [rule, ite_eq_right (by simp [bad])]

theorem unregistered :
    ExploitsStream worlds payoff (published false)
      ((critic (fun _ _ => test true)).toTrader (published false)) := by
  refine exploitsStream_of_nonneg_and_inf_gain (w := false) (by simp [worlds])
    (ε := 1/2) (by norm_num) ?_ ?_
  · intro n w _
    rw [Identity.profit_eq (eval := payoff) (fun _ _ => test true) (published false) w n
      (correct true w)]
    exact mul_nonneg (test true).nonneg (sq_nonneg _)
  · intro n
    refine ⟨2*n, by omega, ?_⟩
    rw [Identity.profit_eq (eval := payoff) (fun _ _ => test true) (published false) false
      (2*n) (correct true false), (alternating n).1]
    exact raw_loss.1.le

def trace (both : Bool) (n : ℕ) : List Bool :=
  (List.range n).map fun day => decide (published both day right < published both day union)

/- Execute six dates in each market. -/
#guard trace false 6 = [false, true, false, true, false, true]
#guard trace true 6 = [false, true, true, true, true, true]

end ActivationQuotes
