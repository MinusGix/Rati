/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# What a bargain must look like if it does not matter where we draw the boundaries

A world has levers `L`; lever `l` has settings `A l`. Parties own levers, carry a weight given from
outside, and have utilities that can be paid across (transferable utility). A rule says what each
party ends up with. It is *split invariant* if treating several parties as one changes nothing: the
merged party gets the sum, and everybody else gets what they had.

* `one_cake`: split invariance, efficiency and the guarantee that nobody gets less than they can
  secure alone are incompatible, whatever the weights, in every world with one real choice. The
  errors in the first and third together are at least one third of the stake (`one_cake_error`).
* `factory_error`: a secure, efficient rule that never pays for options all sides like less must
  sometimes pay a party to split up.
* `common_baseline`: a split-invariant rule that never leaves a bystander below their worst outcome
  is a public lottery over outcomes, the same for all, plus a share attached to levers and weight.
* `baselineRule`: rules of this form exist, are efficient, and leave nobody below the baseline.
-/

namespace Rati.Bargaining.Splitting

open Finset

variable {L : Type} {A : L → Type} {W : Type} [AddCommGroup W]

/-- Who owns each lever, what weight each party carries, and what each party wants. -/
@[ext] structure Problem (A : L → Type) (W ι : Type) where
  owner : L → ι
  weight : ι → W
  util : ι → (∀ l, A l) → ℝ

/-- Treat all parties with the same image under `f` as one. -/
def Problem.merge {ι κ : Type} [Fintype ι] [DecidableEq κ] (P : Problem A W ι) (f : ι → κ) :
    Problem A W κ where
  owner l := f (P.owner l)
  weight k := ∑ i with f i = k, P.weight i
  util k x := ∑ i with f i = k, P.util i x

/-- A rule assigns final payoffs. It may use the weights in any way. -/
abbrev Rule (A : L → Type) (W : Type) := ∀ ι : Type, Problem A W ι → ι → ℝ

/-- `C` is the set of weights a party may carry. -/
def Problem.Valid {ι : Type} (C : AddSubmonoid W) (P : Problem A W ι) : Prop :=
  ∀ i, P.weight i ∈ C

/-- Merging parties changes payoffs by at most `e`. -/
def SplitWithin (C : AddSubmonoid W) (R : Rule A W) (e : ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (P : Problem A W ι) (f : ι → κ),
    P.Valid C → Function.Surjective f →
      ∀ k, |R κ (P.merge f) k - ∑ i with f i = k, R ι P i| ≤ e

/-- Acting as one gains a group at most `e`. -/
def MergingPaysAtMost (C : AddSubmonoid W) (R : Rule A W) (e : ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (P : Problem A W ι) (f : ι → κ),
    P.Valid C → Function.Surjective f →
      ∀ k, R κ (P.merge f) k ≤ ∑ i with f i = k, R ι P i + e

/-- Splitting up gains a party at most `e`. -/
def SplittingPaysAtMost (C : AddSubmonoid W) (R : Rule A W) (e : ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (P : Problem A W ι) (f : ι → κ),
    P.Valid C → Function.Surjective f →
      ∀ k, ∑ i with f i = k, R ι P i ≤ R κ (P.merge f) k + e

theorem SplitWithin.merging {C : AddSubmonoid W} {R : Rule A W} {e : ℝ} (h : SplitWithin C R e) :
    MergingPaysAtMost C R e := fun ι κ _ _ _ P f hv hf k => by
  linarith [(abs_le.mp (h ι κ P f hv hf k)).2]

theorem SplitWithin.splitting {C : AddSubmonoid W} {R : Rule A W} {e : ℝ}
    (h : SplitWithin C R e) : SplittingPaysAtMost C R e := fun ι κ _ _ _ P f hv hf k => by
  linarith [(abs_le.mp (h ι κ P f hv hf k)).1]

/-- If one outcome is best for everybody at once, everybody simply gets it. Nobody is paid for
options that all sides like less. -/
def Harmony (C : AddSubmonoid W) (R : Rule A W) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Problem A W ι), P.Valid C → ∀ x₀ : ∀ l, A l,
    (∀ i x, P.util i x ≤ P.util i x₀) → ∀ i, R ι P i = P.util i x₀

/-- It does not matter where the boundaries between parties are drawn. -/
def SplitInvariant (C : AddSubmonoid W) (R : Rule A W) : Prop := SplitWithin C R 0

/-- Nobody falls more than `s` short of what they can secure with their own levers. -/
def SecureWithin (C : AddSubmonoid W) (R : Rule A W) (s : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Problem A W ι), P.Valid C → ∀ (i : ι) (a : ∀ l, A l) (c : ℝ),
    (∀ x : ∀ l, A l, (∀ l, P.owner l = i → x l = a l) → c ≤ P.util i x) → c - s ≤ R ι P i

/-- Nobody gets less than they can secure alone. -/
def Secure (C : AddSubmonoid W) (R : Rule A W) : Prop := SecureWithin C R 0

/-- A party without levers never gets less than its worst outcome. -/
def BystanderSafe (C : AddSubmonoid W) (R : Rule A W) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Problem A W ι), P.Valid C → ∀ (i : ι) (c : ℝ),
    (∀ l, P.owner l ≠ i) → (∀ x, c ≤ P.util i x) → c ≤ R ι P i

/-- Payoffs add up to the largest attainable total, whenever the weights add up to `w₀`. -/
def EfficientAt (C : AddSubmonoid W) (R : Rule A W) (w₀ : W) : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Problem A W ι), P.Valid C → ∑ i, P.weight i = w₀ →
    IsGreatest (Set.range fun x => ∑ i, P.util i x) (∑ i, R ι P i)

/-! ### One cake -/

section Cake

variable [DecidableEq L]

open Classical in
/-- Party `0` owns every lever and does not care. If lever `l` is at `a` the cake goes to party
`1`, and otherwise to party `2`. -/
noncomputable def cake (w : Fin 3 → W) (l : L) (a : A l) : Problem A W (Fin 3) where
  owner _ := 0
  weight := w
  util := ![fun _ => 0, fun x => if x l = a then 1 else 0, fun x => if x l = a then 0 else 1]

/-- **One cake.** For every efficient rule, the shortfall in security and the most that acting as one
can pay add up to at least a third of the stake, whatever the weights. So secure rules reward
cartels. -/
theorem one_cake_error {C : AddSubmonoid W} {R : Rule A W} {s e : ℝ} (x₀ : ∀ l, A l) (l : L)
    {a b : A l} (hab : a ≠ b) (w : Fin 3 → W) (hw : ∀ i, w i ∈ C) (hsplit : MergingPaysAtMost C R e)
    (hsec : SecureWithin C R s) (heff : EfficientAt C R (∑ i, w i)) : 1 / 3 ≤ s + e := by
  classical
  set P : Problem A W (Fin 3) := cake w l a with hP
  have hv : P.Valid C := hw
  have htot : ∑ i, R _ P i = 1 := by
    obtain ⟨x, hx⟩ := (heff _ P hv rfl).1
    rw [← hx]
    simp only [hP, cake, Fin.sum_univ_three]
    by_cases h : x l = a <;> simp [h]
  have hmv : ∀ f : Fin 3 → Bool, (P.merge f).Valid C := fun f k => by
    change ∑ i with f i = k, w i ∈ C
    exact C.sum_mem fun i _ => hw i
  -- in each pair, one merged party can make sure of the cake
  have h01 : 1 - s ≤ R _ (P.merge ![true, true, false]) true := by
    refine hsec _ _ (hmv _) true (Function.update x₀ l a) 1 fun x hx => ?_
    have : x l = a := by simpa using hx l (by simp [Problem.merge, hP, cake])
    simp [Problem.merge, hP, cake, sum_filter, Fin.sum_univ_three, this]
  have h02 : 1 - s ≤ R _ (P.merge ![true, false, true]) true := by
    refine hsec _ _ (hmv _) true (Function.update x₀ l b) 1 fun x hx => ?_
    have : x l = b := by simpa using hx l (by simp [Problem.merge, hP, cake])
    simp [Problem.merge, hP, cake, sum_filter, Fin.sum_univ_three, this, hab.symm]
  have h12 : 1 - s ≤ R _ (P.merge ![false, true, true]) true := by
    refine hsec _ _ (hmv _) true x₀ 1 fun x _ => ?_
    by_cases h : x l = a <;>
      simp [Problem.merge, hP, cake, sum_filter, Fin.sum_univ_three, h]
  have s01 := (hsplit _ _ P ![true, true, false] hv
    (fun k => by cases k; exacts [⟨2, rfl⟩, ⟨0, rfl⟩]) true)
  have s02 := (hsplit _ _ P ![true, false, true] hv
    (fun k => by cases k; exacts [⟨1, rfl⟩, ⟨0, rfl⟩]) true)
  have s12 := (hsplit _ _ P ![false, true, true] hv
    (fun k => by cases k; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]) true)
  simp [sum_filter, Fin.sum_univ_three] at s01 s02 s12 htot
  linarith

/-- No efficient rule both ignores where boundaries are drawn and gives everyone what they can
secure alone. Weights given from outside do not help. -/
theorem one_cake {C : AddSubmonoid W} {R : Rule A W} (x₀ : ∀ l, A l) (l : L) {a b : A l}
    (hab : a ≠ b) (w : Fin 3 → W) (hw : ∀ i, w i ∈ C) (hsplit : SplitInvariant C R)
    (hsec : Secure C R) (heff : EfficientAt C R (∑ i, w i)) : False := by
  have := one_cake_error x₀ l hab w hw hsplit.merging hsec heff
  norm_num at this

open Classical in
/-- Party `0` owns every lever. Setting lever `l` to `a` gains it `1` and costs each neighbour
`2`. -/
noncomputable def factory (w : Fin 3 → W) (l : L) (a : A l) : Problem A W (Fin 3) where
  owner _ := 0
  weight := w
  util := ![fun x => if x l = a then 1 else 0, fun x => if x l = a then -2 else 0,
    fun x => if x l = a then -2 else 0]

/-- **One factory, two neighbours.** If a rule wastes nothing and never pays for options that all
sides like less, then the shortfall in security and twice the most that splitting up can pay add
up to at least the whole stake, whatever the weights. -/
theorem factory_error {C : AddSubmonoid W} {R : Rule A W} {s e : ℝ} (x₀ : ∀ l, A l) (l : L)
    {a b : A l} (hab : a ≠ b) (w : Fin 3 → W) (hw : ∀ i, w i ∈ C)
    (hsplit : SplittingPaysAtMost C R e) (hsec : SecureWithin C R s) (hharm : Harmony C R)
    (heff : EfficientAt C R (∑ i, w i)) : 1 ≤ s + 2 * e := by
  classical
  set P : Problem A W (Fin 3) := factory w l a with hP
  have hv : P.Valid C := hw
  have hmv : ∀ f : Fin 3 → Bool, (P.merge f).Valid C := fun f k => by
    change ∑ i with f i = k, w i ∈ C
    exact C.sum_mem fun i _ => hw i
  -- the factory alone can make sure of `1`
  have h0 : 1 - s ≤ R _ P 0 := hsec _ _ hv 0 (Function.update x₀ l a) 1 fun x hx => by
    have : x l = a := by simpa using hx l rfl
    simp [hP, factory, this]
  have htot : 0 ≤ ∑ i, R _ P i := by
    refine (heff _ P hv rfl).2 ⟨Function.update x₀ l b, ?_⟩
    simp [hP, factory, Fin.sum_univ_three, hab.symm]
  -- together with either neighbour it has no reason to pollute
  have clean : ∀ f : Fin 3 → Bool, f = ![true, true, false] ∨ f = ![true, false, true] →
      R _ (P.merge f) true = 0 := fun f hf => by
    have := hharm _ (P.merge f) (hmv f) (Function.update x₀ l b) (fun k x => by
      rcases hf with rfl | rfl <;> cases k <;> by_cases h : x l = a <;>
        simp [Problem.merge, hP, factory, sum_filter, Fin.sum_univ_three, h, hab.symm]) true
    rw [this]
    rcases hf with rfl | rfl <;>
      simp [Problem.merge, hP, factory, sum_filter, Fin.sum_univ_three, hab.symm]
  have s1 := hsplit _ _ P ![true, true, false] hv
    (fun k => by cases k; exacts [⟨2, rfl⟩, ⟨0, rfl⟩]) true
  have s2 := hsplit _ _ P ![true, false, true] hv
    (fun k => by cases k; exacts [⟨1, rfl⟩, ⟨0, rfl⟩]) true
  rw [clean _ (Or.inl rfl)] at s1
  rw [clean _ (Or.inr rfl)] at s2
  simp [sum_filter, Fin.sum_univ_three] at s1 s2 htot
  linarith

end Cake

/-! ### The common baseline -/

section Baseline

theorem SplitInvariant.eq {C : AddSubmonoid W} {R : Rule A W} (h : SplitInvariant C R)
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (P : Problem A W ι) (f : ι → κ)
    (hv : P.Valid C) (hf : Function.Surjective f) (k : κ) :
    R κ (P.merge f) k = ∑ i with f i = k, R ι P i :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (h ι κ P f hv hf k))

/-- A bystander with utility `u`, facing everyone else rolled into one. -/
def bystander (T : (∀ l, A l) → ℝ) (w₀ : W) (u : (∀ l, A l) → ℝ) : Problem A W Bool where
  owner _ := false
  weight k := if k then 0 else w₀
  util k := if k then u else T - u

open Classical in
/-- A party with levers `S` and weight `w` that wants nothing, facing everyone else. -/
noncomputable def indifferent (T : (∀ l, A l) → ℝ) (w₀ : W) (S : Set L) (w : W) :
    Problem A W Bool where
  owner l := decide (l ∈ S)
  weight k := if k then w else w₀ - w
  util k := if k then 0 else T

/-- Two bystanders and the rest. -/
def twoBystanders (T : (∀ l, A l) → ℝ) (w₀ : W) (u v : (∀ l, A l) → ℝ) :
    Problem A W (Fin 3) where
  owner _ := 0
  weight := ![w₀, 0, 0]
  util := ![T - u - v, u, v]

variable {C : AddSubmonoid W} {R : Rule A W}

theorem bystander_add (h : SplitInvariant C R) (T : (∀ l, A l) → ℝ) {w₀ : W} (hw : w₀ ∈ C)
    (u v : (∀ l, A l) → ℝ) :
    R _ (bystander T w₀ (u + v)) true =
      R _ (bystander T w₀ u) true + R _ (bystander T w₀ v) true := by
  set Q := twoBystanders T w₀ u v with hQ
  have hv : Q.Valid C := fun i => by
    fin_cases i <;> simp [hQ, twoBystanders, hw, C.zero_mem]
  have e1 : Q.merge ![false, true, true] = bystander T w₀ (u + v) := by
    ext k
    · simp [Problem.merge, hQ, twoBystanders, bystander]
    · cases k <;> simp [Problem.merge, hQ, twoBystanders, bystander, sum_filter, Fin.sum_univ_three]
    · cases k <;>
        simp [Problem.merge, hQ, twoBystanders, bystander, sum_filter, Fin.sum_univ_three]
      ring
  have e2 : Q.merge ![false, true, false] = bystander T w₀ u := by
    ext k
    · simp [Problem.merge, hQ, twoBystanders, bystander]
    · cases k <;> simp [Problem.merge, hQ, twoBystanders, bystander, sum_filter, Fin.sum_univ_three]
    · cases k <;>
        simp [Problem.merge, hQ, twoBystanders, bystander, sum_filter, Fin.sum_univ_three]
  have e3 : Q.merge ![false, false, true] = bystander T w₀ v := by
    ext k
    · simp [Problem.merge, hQ, twoBystanders, bystander]
    · cases k <;> simp [Problem.merge, hQ, twoBystanders, bystander, sum_filter, Fin.sum_univ_three]
    · cases k <;>
        simp [Problem.merge, hQ, twoBystanders, bystander, sum_filter, Fin.sum_univ_three]
      ring
  rw [← e1, ← e2, ← e3,
    h.eq Q _ hv (fun k => by cases k; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]),
    h.eq Q _ hv (fun k => by cases k; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]),
    h.eq Q _ hv (fun k => by cases k; exacts [⟨0, rfl⟩, ⟨2, rfl⟩])]
  simp [sum_filter, Fin.sum_univ_three]

theorem sum_point {ι M : Type*} [Fintype ι] [AddCommMonoid M] (k : ι)
    {_ : DecidablePred fun j : ι => j = k} (a : ι → M) :
    ∑ j, (if j = k then a j else 0) = a k := by
  rw [sum_eq_single k] <;> simp +contextual

theorem sum_drop {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] (a : ι → M) (i : ι) :
    ∑ j, (if j = i then 0 else a j) = (∑ j, a j) - a i := by
  have h : ∑ j, (if j = i then a j else 0) = a i := by simp
  rw [eq_sub_iff_add_eq, ← h, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- Take a party apart into its wants and its means. -/
theorem wants_and_means (h : SplitInvariant C R) {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Problem A W ι) (hv : P.Valid C) (i : ι) :
    R ι P i = R _ (bystander (∑ j, P.util j) (∑ j, P.weight j) (P.util i)) true +
      R _ (indifferent (∑ j, P.util j) (∑ j, P.weight j) {l | P.owner l = i} (P.weight i))
        true := by
  let Q : Problem A W (Option ι) :=
    { owner := fun l => some (P.owner l)
      weight := fun k => k.elim 0 P.weight
      util := fun k => k.elim (P.util i) fun j => if j = i then 0 else P.util j }
  have hQ : Q.Valid C := fun k => by cases k; exacts [C.zero_mem, hv _]
  have e1 : Q.merge (fun k => k.elim i id) = P := by
    ext k x
    · simp [Problem.merge, Q]
    · simp [Problem.merge, Q, sum_filter, Fintype.sum_option, -sum_ite_eq']
      refine (congrArg₂ (· + ·) rfl (sum_point k _)).trans ?_
      by_cases hk : i = k <;> simp [hk]
    · simp [Problem.merge, Q, sum_filter, Fintype.sum_option, -sum_ite_eq']
      refine (congrArg₂ (· + ·) rfl (sum_point k _)).trans ?_
      by_cases hk : i = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
  have hu : ∀ x, ∑ j, (if j = i then (0 : (∀ l, A l) → ℝ) else P.util j) x =
      (∑ j, P.util j x) - P.util i x := fun x => by
    rw [← sum_drop (fun j => P.util j x) i]
    exact sum_congr rfl fun j _ => by split_ifs <;> rfl
  have hu' : ∀ x, ∑ j, (if j = i then 0 else P.util j x) =
      (∑ j, P.util j x) - P.util i x := fun x => sum_drop (fun j => P.util j x) i
  have e2 : Q.merge (fun k => k.isNone) =
      bystander (∑ j, P.util j) (∑ j, P.weight j) (P.util i) := by
    ext k x
    · simp [Problem.merge, Q, bystander]
    · cases k <;> simp [Problem.merge, Q, bystander, sum_filter, Fintype.sum_option]
    · cases k <;> simp [Problem.merge, Q, bystander, sum_filter, Fintype.sum_option, hu]
  have e3 : Q.merge (fun k => decide (k = some i)) =
      indifferent (∑ j, P.util j) (∑ j, P.weight j) {l | P.owner l = i} (P.weight i) := by
    ext k x
    · simp [Problem.merge, Q, indifferent]
    · cases k <;> simp [Problem.merge, Q, indifferent, sum_filter, Fintype.sum_option, sum_drop]
    · have h1 : ∀ j, (if j = i then (if j = i then (0 : (∀ l, A l) → ℝ) else P.util j) x
          else 0) = 0 := fun j => by split_ifs <;> rfl
      have h2 : ∀ j, (if j = i then 0
          else (if j = i then (0 : (∀ l, A l) → ℝ) else P.util j) x) =
          if j = i then 0 else P.util j x := fun j => by split_ifs <;> rfl
      cases k <;>
        simp [Problem.merge, Q, indifferent, sum_filter, Fintype.sum_option, h1, h2, hu']
  conv_lhs => rw [← e1]
  rw [← e2, ← e3, h.eq Q _ hQ (fun k => ⟨some k, rfl⟩),
    h.eq Q _ hQ (fun k => by cases k; exacts [⟨some i, rfl⟩, ⟨none, rfl⟩]),
    h.eq Q _ hQ (fun k => by cases k; exacts [⟨none, by simp⟩, ⟨some i, by simp⟩])]
  simp [sum_filter, Fintype.sum_option]
  exact sum_point i _

/-- **The common baseline.** Let boundaries not matter and let no bystander fall below their worst
outcome. Then for each total of wants and weights there is one public lottery `r` over outcomes,
the same for everybody, and a share `m` that sees only levers and weight, such that each party gets
its expected utility under `r` plus its share. -/
theorem common_baseline [Fintype (∀ l, A l)] [Nonempty (∀ l, A l)] (h : SplitInvariant C R)
    (hb : BystanderSafe C R) (T : (∀ l, A l) → ℝ) {w₀ : W} (hw : w₀ ∈ C) :
    ∃ (r : (∀ l, A l) → ℝ) (m : Set L → W → ℝ), (∀ x, 0 ≤ r x) ∧ ∑ x, r x = 1 ∧
      ∀ (ι : Type) [Fintype ι] (P : Problem A W ι), P.Valid C → ∑ i, P.util i = T →
        ∑ i, P.weight i = w₀ → ∀ i,
          R ι P i = ∑ x, r x * P.util i x + m {l | P.owner l = i} (P.weight i) := by
  classical
  have hval : ∀ u, (bystander (A := A) T w₀ u).Valid C := fun u k => by
    cases k <;> simp [bystander, hw, C.zero_mem]
  let E : ((∀ l, A l) → ℝ) →+ ℝ :=
    AddMonoidHom.mk' (fun u => R _ (bystander T w₀ u) true) (bystander_add h T hw)
  have low : ∀ u c, (∀ x, c ≤ u x) → c ≤ E u := fun u c hu =>
    hb _ _ (hval u) true c (by simp [bystander]) (by simpa [bystander] using hu)
  have hbd : ∀ u, ‖E u‖ ≤ 1 * ‖u‖ := fun u => by
    have h1 := low u (-‖u‖) fun x => (abs_le.mp (norm_le_pi_norm u x)).1
    have h2 := low (-u) (-‖u‖) fun x => neg_le_neg (abs_le.mp (norm_le_pi_norm u x)).2
    rw [map_neg] at h2
    rw [one_mul, Real.norm_eq_abs, abs_le]
    exact ⟨h1, by linarith⟩
  have hc : Continuous E := AddMonoidHomClass.continuous_of_bound E 1 hbd
  let F := E.toRealLinearMap hc
  have hF : ∀ u, E u = ∑ x, E (Pi.single x 1) * u x := fun u => by
    have : F u = ∑ x, F (Pi.single x 1) * u x := by
      conv_lhs => rw [pi_eq_sum_univ' u]
      rw [map_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    exact this
  refine ⟨fun x => E (Pi.single x 1), fun S w => R _ (indifferent T w₀ S w) true, fun x => ?_,
    ?_, ?_⟩
  · exact low _ 0 fun y => by by_cases hy : y = x <;> simp [hy]
  · have h1 := low (fun _ => 1) 1 fun _ => le_rfl
    have h2 := low (-(fun _ => 1)) (-1) fun _ => le_rfl
    rw [map_neg] at h2
    have := hF (fun _ => 1)
    simp only [mul_one] at this
    linarith
  · intro ι _ P hv hT hW i
    rw [wants_and_means h P hv i, hT, hW]
    exact congrArg (· + _) (hF (P.util i))

/-- **No payments.** If boundaries do not matter and nobody is paid for options all sides like
less, then nobody is ever paid: everyone gets their expected utility under one public lottery. -/
theorem no_payments [Fintype (∀ l, A l)] [Nonempty (∀ l, A l)] (h : SplitInvariant C R)
    (hb : BystanderSafe C R) (hh : Harmony C R) (T : (∀ l, A l) → ℝ) {w₀ : W} (hw : w₀ ∈ C) :
    ∃ r : (∀ l, A l) → ℝ, (∀ x, 0 ≤ r x) ∧ ∑ x, r x = 1 ∧
      ∀ (ι : Type) [Fintype ι] (P : Problem A W ι), P.Valid C → ∑ i, P.util i = T →
        ∑ i, P.weight i = w₀ → ∀ i, R ι P i = ∑ x, r x * P.util i x := by
  classical
  obtain ⟨r, m, h0, h1, hr⟩ := common_baseline h hb T hw
  refine ⟨r, h0, h1, fun ι _ P hv hT hW i => ?_⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max T
  let Q := indifferent T w₀ {l | P.owner l = i} (P.weight i)
  have hQ : Q.Valid C := fun k => by
    cases k
    · have : w₀ - P.weight i = ∑ j ∈ univ.erase i, P.weight j := by
        rw [← hW, ← Finset.add_sum_erase univ P.weight (mem_univ i), add_sub_cancel_left]
      change w₀ - P.weight i ∈ C
      rw [this]
      exact C.sum_mem fun j _ => hv j
    · simpa [Q, indifferent] using hv i
  have hm := hr Bool Q hQ (by simp [Q, indifferent]) (by simp [Q, indifferent]) true
  rw [hh _ Q hQ x₀ (fun k x => by cases k <;> simp [Q, indifferent, hx₀]) true] at hm
  have hS : {l | Q.owner l = true} = {l | P.owner l = i} := by ext; simp [Q, indifferent]
  rw [hS] at hm
  rw [hr ι P hv hT hW i]
  simpa [Q, indifferent] using hm.symm

end Baseline

/-! ### Rules of this form exist -/

section Rule

variable [Fintype (∀ l, A l)] [Nonempty (∀ l, A l)]

/-- The largest attainable total. -/
noncomputable def best (T : (∀ l, A l) → ℝ) : ℝ := univ.sup' univ_nonempty T

open Classical in
/-- Start from a public outcome `x₀` and divide the gain over it by weight. -/
noncomputable def baselineRule (x₀ : ∀ l, A l) : Rule A ℝ := fun ι P i =>
  if h : Nonempty (Fintype ι) then
    letI := h.some
    P.util i x₀ + P.weight i / (∑ j, P.weight j) *
      (best (fun x => ∑ j, P.util j x) - ∑ j, P.util j x₀)
  else 0

theorem baselineRule_apply (x₀ : ∀ l, A l) {ι : Type} [Fintype ι] (P : Problem A ℝ ι) (i : ι) :
    baselineRule x₀ ι P i = P.util i x₀ + P.weight i / (∑ j, P.weight j) *
      (best (fun x => ∑ j, P.util j x) - ∑ j, P.util j x₀) := by
  have h : Nonempty (Fintype ι) := ⟨inferInstance⟩
  rw [baselineRule, dite_eq_left h]
  congr!

/-- Boundaries do not matter to it. -/
theorem baselineRule_split (x₀ : ∀ l, A l) (C : AddSubmonoid ℝ) :
    SplitInvariant C (baselineRule (A := A) x₀) := by
  intro ι κ _ _ _ P f _ _ k
  have hu : ∀ x, ∑ k, (P.merge f).util k x = ∑ i, P.util i x := fun x =>
    sum_fiberwise univ f fun i => P.util i x
  have hw : ∑ k, (P.merge f).weight k = ∑ i, P.weight i := sum_fiberwise univ f P.weight
  simp only [baselineRule_apply, hu, hw]
  rw [sum_add_distrib, ← sum_mul, ← Finset.sum_div]
  simp [Problem.merge]

/-- It wastes nothing. -/
theorem baselineRule_efficient (x₀ : ∀ l, A l) {ι : Type} [Fintype ι] (P : Problem A ℝ ι)
    (hw : ∑ i, P.weight i ≠ 0) :
    IsGreatest (Set.range fun x => ∑ i, P.util i x) (∑ i, baselineRule x₀ ι P i) := by
  have : ∑ i, baselineRule x₀ ι P i = best fun x => ∑ i, P.util i x := by
    simp only [baselineRule_apply]
    rw [sum_add_distrib, ← sum_mul, ← Finset.sum_div, div_self hw]
    ring
  rw [this]
  obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' univ_nonempty fun x => ∑ i, P.util i x
  exact ⟨⟨x, hx.symm⟩, by rintro _ ⟨y, rfl⟩; exact le_sup' (fun x => ∑ i, P.util i x) (mem_univ y)⟩

/-- Nobody ends below the public baseline. This is the guarantee that survives. -/
theorem baselineRule_ge (x₀ : ∀ l, A l) {ι : Type} [Fintype ι] (P : Problem A ℝ ι)
    (hw : ∀ i, 0 ≤ P.weight i) (i : ι) : P.util i x₀ ≤ baselineRule x₀ ι P i := by
  rw [baselineRule_apply]
  have h1 : ∑ j, P.util j x₀ ≤ best fun x => ∑ j, P.util j x :=
    le_sup' (fun x => ∑ i, P.util i x) (mem_univ x₀)
  have := mul_nonneg (div_nonneg (hw i) (sum_nonneg (s := univ) fun j _ => hw j)) (sub_nonneg.mpr h1)
  linarith

end Rule

end Rati.Bargaining.Splitting
