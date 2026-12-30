/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontier

/-!
# A quantitative obstruction to approximate product closure

If a Boolean language has infinitely many distinct profiles and a price
of depth K, uniform product error ε must satisfy 4ε(K + 1) ≥ 1.

Use the binary mistake trees from online learning. Along a deep tree,
choose each bit to keep the price of a running square low. A branch of
length n yields payoff n² at cost at most n + 4ε n². If the tree depth
is bounded, finite prediction tables instead let us select many pairs
of distinct claims whose disagreements are uniformly sparse.
-/

namespace Rati.LogicalInduction.BooleanFrontier

/-- One affine portfolio per pair, with a common absolute error bound
on the entire support. -/
def ApproxProducts {Φ : Type*} (s : Set (Φ → ℚ)) (ε : ℚ) : Prop :=
  ∀ a b : Φ, ∃ g : Gamble Φ ℚ, ∀ v ∈ s, |value g v - v a * v b| ≤ ε

namespace Approx

open Universal (Centered)

def bit (x : Bool) : ℚ := if x then 1 else 0

variable {Φ H : Type*} {v : H → Φ → ℚ} {p : Φ → ℚ} {ε K : ℚ}

def Boolean (v : H → Φ → ℚ) : Prop := ∀ w i, v w i = 0 ∨ v w i = 1

/-- A complete binary tree of questions. The next question can depend
on earlier answers. Every path has at least one witness in s. -/
def Tree (v : H → Φ → ℚ) : ℕ → Set H → Prop
  | 0, s => s.Nonempty
  | n + 1, s => ∃ i, ∀ b : Bool, Tree v n {w ∈ s | v w i = bit b}

private def sign (x : ℚ) := 2 * x - 1

private theorem sq_sign {x} (h : x = 0 ∨ x = 1) : sign x ^ 2 = 1 := by
  rcases h with rfl | rfl <;> norm_num [sign]

private theorem signed_product (prod : ApproxProducts (Set.range v) ε) (a i : Φ) :
    ∃ g : Gamble Φ ℚ, ∀ w, |value g (v w) - sign (v w a) * sign (v w i)| ≤ 4 * ε := by
  obtain ⟨g, h⟩ := prod a i
  let r : Gamble Φ ℚ := (1, 0) + (-2 : ℚ) •
    ((0, Finsupp.single a 1) + (0, Finsupp.single i 1) : Gamble Φ ℚ) + (4 : ℚ) • g
  refine ⟨r, fun w => ?_⟩
  have eq : value r (v w) - sign (v w a) * sign (v w i) =
      4 * (value g (v w) - v w a * v w i) := by
    simp only [r, value_add, value_cash, value_scale, sign]
    simp [value]
    ring
  rw [eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 4)]
  exact mul_le_mul_of_nonneg_left (h _ ⟨w, rfl⟩) (by norm_num)

/-- Track the true signed sum, a superhedge of its square, and approximate
cross terms with all possible next questions. -/
private structure Running (v : H → Φ → ℚ) (p : Φ → ℚ) (ε : ℚ) (s : Set H) (m : ℕ) where
  total : H → ℚ
  square : Gamble Φ ℚ
  cross : Φ → Gamble Φ ℚ
  along : ∀ w ∈ s, total w = m
  cover : ∀ w, total w ^ 2 ≤ value square (v w)
  cost : value square p ≤ m + 4 * ε * (m : ℚ) ^ 2
  error : ∀ i w, |value (cross i) (v w) - total w * sign (v w i)| ≤ 4 * ε * m

private def start : Running v p ε Set.univ 0 where
  total _ := 0
  square := (0, 0)
  cross _ := (0, 0)
  along := by simp
  cover := by simp
  cost := by simp
  error := by simp

private theorem advance (bo : Boolean v) (prod : ApproxProducts (Set.range v) ε)
    (pos : 0 ≤ ε) {m : ℕ} {s : Set H} (r : Running v p ε s m) (a : Φ) :
    ∃ b : Bool, Nonempty (Running v p ε {w ∈ s | v w a = bit b} (m+1)) := by
  choose g hg using signed_product prod a
  let b := decide (value (r.cross a) p ≤ 0)
  let t := sign (bit b)
  have sq : t ^ 2 = 1 := sq_sign (by cases b <;> simp [bit])
  have unit : |t| = 1 := by
    unfold t
    cases b <;> norm_num [sign, bit]
  have cheap : t * value (r.cross a) p ≤ 0 := by
    by_cases h : value (r.cross a) p ≤ 0
    · have eq : t = 1 := by norm_num [t, sign, bit, b, h]
      rwa [eq, one_mul]
    · simp [t, sign, bit, b, h, le_of_not_ge h]
  refine ⟨b, ⟨⟨fun w => r.total w + t * sign (v w a),
    r.square + (1 + 8 * ε * m, 0) + (2 * t) • r.cross a,
    fun i => r.cross i + t • g i, ?_, ?_, ?_, ?_⟩⟩⟩
  · rintro w ⟨hw, ew⟩
    rw [ew, r.along w hw, Nat.cast_succ, ← show t = sign (bit b) from rfl, ← pow_two, sq]
  · intro w
    have eq : (r.total w + t * sign (v w a)) ^ 2 =
        r.total w ^ 2 + 1 + 2 * t * (r.total w * sign (v w a)) := by
      rw [add_sq, mul_pow, sq, sq_sign (bo w a)]
      ring
    have scalar : |t * (value (r.cross a) (v w) - r.total w * sign (v w a))| ≤
        4 * ε * m := by rw [abs_mul, unit, one_mul]; exact r.error a w
    rw [eq, value_add, value_scale, value_add, value_cash]
    linarith only [r.cover w, (abs_le.mp scalar).1]
  · rw [value_add, value_scale, value_add, value_cash, Nat.cast_succ]
    linarith only [r.cost, cheap, pos]
  · intro i w
    rw [value_add, value_scale, Nat.cast_succ]
    calc
      _ = |(value (r.cross i) (v w) - r.total w * sign (v w i)) +
          t * (value (g i) (v w) - sign (v w a) * sign (v w i))| := by congr 1; ring
      _ ≤ _ := by
        apply (abs_add_le ..).trans
        rw [abs_mul t, unit, one_mul, mul_add, mul_one]
        exact add_le_add (r.error i w) (hg i w)

theorem tree_bound (bo : Boolean v) (prod : ApproxProducts (Set.range v) ε) (pos : 0 ≤ ε)
    (c : Centered Set.univ v p K) (n : ℕ) (tree : Tree v n Set.univ) :
    (n : ℚ) ^ 2 ≤ (K + 1) * (n + 4 * ε * (n : ℚ) ^ 2) := by
  have go (k m : ℕ) (s : Set H) (t : Tree v k s) (r : Running v p ε s m) :
      ((m+k : ℕ) : ℚ)^2 ≤ (K + 1) * ((m+k : ℕ) + 4 * ε * ((m+k : ℕ) : ℚ)^2) := by
    induction k generalizing m s with
    | zero =>
      obtain ⟨w, hw⟩ := (show s.Nonempty from t)
      have hK := centered_nonneg c ⟨w, trivial⟩
      have z := r.cover w
      rw [r.along w hw] at z
      exact z.trans ((centered_iff.mp c r.square (fun i _ =>
        (sq_nonneg _).trans (r.cover i)) w trivial).trans
          (mul_le_mul_of_nonneg_left r.cost (by positivity)))
    | succ k ih =>
      rw [Tree] at t
      obtain ⟨a, split⟩ := t
      obtain ⟨b, ⟨next⟩⟩ := advance bo prod pos r a
      rw [show m + (k+1) = m+1+k by omega]
      exact ih _ _ (split b) next
  simpa using go n 0 Set.univ tree start


/-- A finite prediction table cannot distinguish all observable columns
of an infinite Boolean profile set. -/
private theorem collision {I : Type*} (bo : Boolean v) (inf : (Set.range v).Infinite)
    (t : Finset I) (e : I → Φ → Bool) :
    ∃ a b w, (∀ z ∈ t, e z a = e z b) ∧ v w a ≠ v w b := by
  classical
  by_contra! same
  let code := fun a => fun z : t => e z.val a
  let read := fun r : (↥t → Bool) → Bool => fun a => bit (r (code a))
  apply inf
  apply (Set.finite_range read).subset
  rintro _ ⟨w, rfl⟩
  let r := fun c => decide (∃ i, code i = c ∧ v w i = 1)
  refine ⟨r, funext fun a => ?_⟩
  have eq : (∃ i, code i = code a ∧ v w i = 1) ↔ v w a = 1 := by
    refine ⟨?_, fun h => ⟨a, rfl, h⟩⟩
    rintro ⟨i, he, hi⟩
    exact (same i a w (fun z hz => congrFun he ⟨z, hz⟩)).symm.trans hi
  simp only [r, read, bit, decide_eq_true_eq, eq]
  rcases bo w a with ha | ha <;> simp [ha]

/-- Approximate exclusive-or, shifted up to cover its entire error. -/
private theorem ticket (bo : Boolean v) (prod : ApproxProducts (Set.range v) ε)
    (c : Centered Set.univ v p K) (a b : Φ) (u : H) (ne : v u a ≠ v u b) :
    ∃ g : Gamble Φ ℚ, 1 ≤ (K + 1) * value g p ∧
      ∀ w, value g (v w) ≤ (if v w a = v w b then 0 else 1) + 4 * ε := by
  obtain ⟨h, err⟩ := prod a b
  let g : Gamble Φ ℚ := (2 * ε, Finsupp.single a 1) + (0, Finsupp.single b 1) +
    (-2 : ℚ) • h
  have bound (w) : (if v w a = v w b then 0 else 1) ≤ value g (v w) ∧
      value g (v w) ≤ (if v w a = v w b then 0 else 1) + 4 * ε := by
    have eq : value g (v w) = 2 * ε + v w a + v w b + -2 * value h (v w) := by
      simp only [g, value_add, value_scale]
      simp [value]
    have parity : (if v w a = v w b then 0 else 1) =
        v w a + v w b - 2 * (v w a * v w b) := by
      rcases bo w a with ha | ha <;> rcases bo w b with hb | hb <;> norm_num [ha, hb]
    obtain ⟨lo, hi⟩ := abs_le.mp (err _ ⟨w, rfl⟩)
    rw [eq, parity]
    constructor <;> linarith only [lo, hi]
  refine ⟨g, ?_, fun w => (bound w).2⟩
  have nn (w) (_ : w ∈ Set.univ) : 0 ≤ value g (v w) := by
    apply le_trans _ (bound w).1
    split <;> norm_num
  exact le_trans (by simpa [ne] using (bound u).1) (centered_iff.mp c g nn u trivial)

private abbrev State (H : Type*) := Set H × ℕ

/-- Each state stores a version space and a forbidden tree height.
When both claims have the same prediction, disagreement makes one of
them wrong. Follow that branch and decrease the remaining height. -/
private theorem sparse (bo : Boolean v) (prod : ApproxProducts (Set.range v) ε)
    (inf : (Set.range v).Infinite) (c : Centered Set.univ v p K) (m : ℕ)
    (t : Finset (State H)) (low : ∀ z ∈ t, ¬ Tree v z.2 z.1) :
    ∃ g : Gamble Φ ℚ, m ≤ (K + 1) * value g p ∧
      ∀ z ∈ t, ∀ w ∈ z.1, value g (v w) ≤ z.2 + 4 * ε * m := by
  classical
  induction m generalizing t with
  | zero => exact ⟨(0, 0), by simp⟩
  | succ m ih =>
    have wrong (z) (hz : z ∈ t) (i : Φ) :
        ∃ b : Bool, ¬ Tree v (z.2 - 1) {w ∈ z.1 | v w i = bit b} := by
      obtain ⟨s, n⟩ := z
      have bad : ¬ Tree v n s := low _ hz
      cases n with
      | zero =>
        refine ⟨false, ?_⟩
        rintro ⟨w, hw, _⟩
        exact bad ⟨w, hw⟩
      | succ n =>
        by_contra! split
        exact bad ⟨i, split⟩
    choose! e error using wrong
    obtain ⟨a, b, u, coincide, ne⟩ := collision bo inf t e
    obtain ⟨g, cost, cap⟩ := ticket bo prod c a b u ne
    let bad := fun (i : Φ) (z : State H) =>
      (({w ∈ z.1 | v w i = bit (e z i)}, z.2 - 1) : State H)
    let t' := t ∪ t.image (bad a) ∪ t.image (bad b)
    have lower (z) (hz : z ∈ t') : ¬ Tree v z.2 z.1 := by
      rcases Finset.mem_union.mp hz with h | h
      · rcases Finset.mem_union.mp h with old | h
        · exact low z old
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        exact error y hy a
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact error y hy b
    obtain ⟨f, price, payoff⟩ := ih t' lower
    refine ⟨f + g, ?_, fun z hz w hw => ?_⟩
    · rw [value_add, mul_add, Nat.cast_succ]
      exact add_le_add price cost
    rw [value_add, Nat.cast_succ]
    have bound := cap w
    by_cases eq : v w a = v w b
    · rw [ite_eq_left eq] at bound
      have stay : z ∈ t' := Finset.mem_union_left _ (Finset.mem_union_left _ hz)
      linarith only [bound, payoff z stay w hw]
    rw [ite_eq_right eq] at bound
    have paid : value f (v w) ≤ ((z.2 - 1 : ℕ) : ℚ) + 4 * ε * m := by
      by_cases hit : v w a = bit (e z a)
      · have mem : bad a z ∈ t' := Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hz))
        exact payoff _ mem w ⟨hw, hit⟩
      have other : v w b = bit (e z b) := by
        rw [← coincide z hz]
        rcases bo w a with ha | ha <;> rcases bo w b with hb | hb <;>
          cases he : e z a <;> simp [ha, hb, he, bit] at eq hit ⊢
      have mem : bad b z ∈ t' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
      exact payoff _ mem w ⟨hw, other⟩
    have pos : 1 ≤ z.2 := Nat.one_le_iff_ne_zero.mpr fun zero =>
      low z hz (by rw [zero]; exact ⟨w, hw⟩)
    rw [Nat.cast_sub pos, Nat.cast_one] at paid
    linarith only [paid, bound]


private theorem price_cap (c : Centered Set.univ v p K) (u : H)
    (g : Gamble Φ ℚ) (d : ℚ) (bound : ∀ w, value g (v w) ≤ d) : value g p ≤ d := by
  let r := ((d, 0) : Gamble Φ ℚ) + (-1 : ℚ) • g
  have eq (x) : value r x = d - value g x := by
    simp only [r, value_add, value_scale, value_cash, neg_one_mul, sub_eq_add_neg]
  have nn (w) (_ : w ∈ Set.univ) : 0 ≤ value r (v w) := by
    rw [eq]
    exact sub_nonneg.mpr (bound w)
  have hK := centered_nonneg c ⟨u, trivial⟩
  have le := nonneg_of_mul_nonneg_right
    ((nn u trivial).trans (centered_iff.mp c r nn u trivial)) (by positivity : 0 < K + 1)
  rwa [eq, sub_nonneg] at le

/-- The product error on an infinite profile set has to scale at least
as the reciprocal of the depth plus one. No countability hypothesis. -/
theorem lower_bound (bo : Boolean v) (prod : ApproxProducts (Set.range v) ε)
    (pos : 0 ≤ ε) (c : Centered Set.univ v p K) (inf : (Set.range v).Infinite) :
    1 ≤ 4 * ε * (K + 1) := by
  classical
  obtain ⟨_, u, _⟩ := inf.nonempty
  have hK := centered_nonneg c ⟨u, trivial⟩
  by_contra! small
  have gap := sub_pos.mpr small
  obtain ⟨n, hn⟩ := exists_nat_gt ((K + 1) / (1 - 4 * ε * (K + 1)))
  have pn : (0 : ℚ) < n := (div_pos (by positivity) gap).trans hn
  have low : ¬ Tree v n Set.univ := by
    intro t
    have high := mul_lt_mul_of_pos_right ((div_lt_iff₀ gap).mp hn) pn
    linarith only [high, tree_bound bo prod pos c n t]
  obtain ⟨m, hm⟩ := exists_nat_gt ((K + 1) * n / (1 - 4 * ε * (K + 1)))
  let root : State H := (Set.univ, n)
  obtain ⟨g, price, paid⟩ := sparse bo prod inf c m {root} (by simpa [root])
  have le := price_cap c u g (n + 4 * ε * m)
    (fun w => paid root (Finset.mem_singleton_self _) w trivial)
  linarith only [(div_lt_iff₀ gap).mp hm, price, mul_le_mul_of_nonneg_left le
    (by positivity : 0 ≤ K + 1)]

theorem finite_of_small_error {s : Set H} (bo : Boolean v)
    (prod : ApproxProducts (v '' s) ε) (pos : 0 ≤ ε)
    (c : Centered s v p K) (small : 4 * ε * (K + 1) < 1) : (v '' s).Finite := by
  let u := fun w : s => v w.val
  have eq : Set.range u = v '' s := by ext; simp [u]
  have cu : Centered Set.univ u p K :=
    fun g risk w _ => c g (fun i hi => risk ⟨i, hi⟩ trivial) w.val w.property
  rw [← eq] at prod ⊢
  by_contra inf
  exact small.not_ge (lower_bound (fun w => bo w.val) prod pos cu inf)

/-- Approximations only have to get arbitrarily accurate on arbitrarily
late dates. The portfolios and dates may depend on the requested accuracy. -/
theorem vanishing_iff {W : WorldStream H} (bo : Boolean v)
    (often : ∀ N : ℕ, ∀ δ : ℚ, 0 < δ →
      ∃ n ≥ N, ∃ ε, 0 ≤ ε ∧ ε < δ ∧ ApproxProducts (v '' W.atDay n) ε) :
    (∃ P, IsLogicalInductorStream W v Set.univ P) ↔ ∃ n, (v '' W.atDay n).Finite := by
  constructor
  · rintro ⟨P, safe⟩
    obtain ⟨N, K, hK, deep⟩ := Universal.depth_of_li safe
    have pos : 0 < 4 * (K + 1) := by linarith
    obtain ⟨n, hn, ε, nn, small, prod⟩ := often N _ (one_div_pos.mpr pos)
    refine ⟨n, finite_of_small_error bo prod nn (deep n hn) ?_⟩
    linarith only [(lt_div_iff₀ pos).mp small]
  intro fin
  obtain ⟨t, N, stable⟩ := (finite_iff_stable W v).mp fin
  refine ⟨_, uniform_safe ?_ stable⟩
  intro i
  refine ⟨1, fun w _ => ?_⟩
  rcases bo w i with e | e <;> simp [e]

end Approx
end Rati.LogicalInduction.BooleanFrontier
