/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Irrationality.AimedSearch
import Rati.Irrationality.Conversation
import Rati.Irrationality.EndorsedChange
import Rati.Irrationality.OriginalJudge
import Mathlib.Order.Setoid.Basic

/-!
# What counts as a reason?

A *line* says which differences between situations count as reasons, for one person on one
question. It is an equivalence relation: `r x y` says that `x` and `y` give the same reasons.
Any other difference between them is a lever. Something *goes by reasons* if it is the same
wherever the reasons are the same.

* The idea was already in use for value change, for blind choice and for learning
  (`discounts_iff_goesBy`, `blind_iff_goesBy`, `learn_goesBy`).
* Mistakes about the line are safe in exactly one direction (`safe_iff`), and several views or
  questions are covered together by their join (`safe_for_all`), which can leave nothing
  (`apart_views_cancel`, `near_views_cancel`).
* A line does not say what a person would do with the levers off. That is a further choice
  (`neutral_matters`), which can be avoided by crediting only what the reasons secure
  (`secured_greatest`).

See `docs/REASONS.md`.
-/

namespace Rati.Irrationality.Reasons

open Rati.Learning Finset

variable {S V : Type*}

/-- `f` is the same in any two situations that give the same reasons. -/
def GoesBy (r : Setoid S) (f : S → V) : Prop := ∀ x y, r x y → f x = f y

theorem goesBy_iff_le_ker {r : Setoid S} {f : S → V} : GoesBy r f ↔ r ≤ Setoid.ker f :=
  ⟨fun h _ _ hxy => h _ _ hxy, fun h _ _ hxy => h hxy⟩

/-! ### The same idea in four places -/

section Uses

/-- A rule for changing discounts some events exactly when it goes by the remaining ones. -/
theorem discounts_iff_goesBy {Event : Type*} {E : List Event → V} {I : Event → Prop}
    [DecidablePred I] :
    EndorsedChange.Discounts E I ↔
      GoesBy (Setoid.ker fun h : List Event => h.filter fun e => ¬ I e) E := by
  rw [EndorsedChange.discounts_iff]
  constructor
  · intro h x y hxy
    rw [h x, h y]
    exact congrArg E hxy
  · intro h x
    refine h _ _ ?_
    simp [Setoid.ker_def]

/-- An agent chooses its words blindly exactly when its choice goes by the circumstances. -/
theorem blind_iff_goesBy {C W A : Type*} {σ : C → W → A} :
    AimedSearch.Blind σ ↔ GoesBy (Setoid.ker Prod.fst) fun p : C × W => σ p.1 p.2 := by
  constructor
  · rintro h ⟨c, w⟩ ⟨c', w'⟩ (rfl : c = c')
    exact h c w w'
  · exact fun h c w w' => h (c, w) (c, w') rfl

variable {I K E : Type*} [Fintype I] [Fintype K] [Fintype E]

/-- Two pieces of evidence give the same reasons if they favor every picture of our values in
the same proportions. How they came about, or how striking they are, makes no difference. -/
def evidenceLine (L : Channel K E ℝ) : Setoid E where
  r e e' := ∃ c : ℝ, 0 < c ∧ ∀ k, L k e = c * L k e'
  iseqv :=
    { refl := fun _ => ⟨1, one_pos, by simp⟩
      symm := by
        rintro e e' ⟨c, hc, h⟩
        exact ⟨c⁻¹, inv_pos.mpr hc, fun k => by rw [h k, inv_mul_cancel_left₀ hc.ne']⟩
      trans := by
        rintro e e' e'' ⟨c, hc, h⟩ ⟨d, hd, h'⟩
        exact ⟨c * d, mul_pos hc hd, fun k => by rw [h k, h' k, mul_assoc]⟩ }

variable {p : ProbDist K ℝ} {L : Channel K E ℝ} {W : K → ProbDist I ℝ}

/-- **Learning goes by reasons.** Here the line need not be supplied by anyone. What counts as a
reason is what the evidence says about our values. -/
theorem learn_goesBy (hL : ∀ e, 0 < L.marginal p e) :
    GoesBy (evidenceLine L) (OriginalJudge.learn p L W hL) := by
  rintro e e' ⟨c, hc, h⟩
  have hm : L.marginal p e = c * L.marginal p e' := by
    simp only [Channel.marginal_apply, h, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hp : L.posterior p e (hL e) = L.posterior p e' (hL e') := by
    ext k
    rw [Channel.posterior_apply, Channel.posterior_apply, hm, h k,
      show p k * (c * L k e') = c * (p k * L k e') by ring, mul_div_mul_left _ _ hc.ne']
  unfold OriginalJudge.learn
  rw [hp]

/-- **Being moved by anything else is a loss by the original's lights.** If a rule for changing
treats two pieces of evidence differently though they give the same reasons, the original
prefers learning to it. -/
theorem levers_cost {g : E → ProbDist I ℝ} (hL : ∀ e, 0 < L.marginal p e)
    (hg : ∀ e i, 0 < g e i) (h : ¬ GoesBy (evidenceLine L) g) :
    OriginalJudge.ruleValue p L W g <
      OriginalJudge.ruleValue p L W (OriginalJudge.learn p L W hL) := by
  by_contra! hle
  rw [(OriginalJudge.learning_is_best hL hg).mp hle] at h
  exact h (learn_goesBy hL)

end Uses

/-! ### Being wrong about the line -/

section Mistakes

variable {ι : Type*} {actual assumed : Setoid S}

/-- **Exactly one kind of mistake is safe.** The agent is credited by some measure that goes by
the *assumed* line. Every such measure pays nothing for actual levers if and only if everything
that is actually a lever is assumed to be one. Extra levers do no harm here. A single missed
one is paid by some measure. -/
theorem safe_iff :
    (∀ c : S → ℚ, GoesBy assumed c → GoesBy actual c) ↔ actual ≤ assumed := by
  classical
  constructor
  · intro h x y hxy
    have h1 := h (fun z => if assumed x z then 1 else 0)
      (fun a b hab => by
        have : assumed x a ↔ assumed x b :=
          ⟨fun h => assumed.trans' h hab, fun h => assumed.trans' h (assumed.symm' hab)⟩
        simp only [this]) x y hxy
    by_contra hn
    simp [hn] at h1
  · exact fun h c hc x y hxy => hc x y (h hxy)

/-- **Several lines at once.** One assumed line is safe for a whole family exactly when it is at
least as strict as their join. The family can be several people's views of one line, or one
person's lines for several questions. -/
theorem safe_for_all {line : ι → Setoid S} :
    (∀ c : S → ℚ, GoesBy assumed c → ∀ i, GoesBy (line i) c) ↔ ⨆ i, line i ≤ assumed := by
  rw [iSup_le_iff]
  exact ⟨fun h i => safe_iff.mp fun c hc => h c hc i, fun h c hc i => safe_iff.mpr (h i) c hc⟩

/-- **Undecided is an answer.** Some differences are surely levers (`sure`), and at most those
in `perhaps` are. Credit is safe wherever the line turns out to lie between the two exactly when
it treats everything undecided as a lever. -/
theorem undecided {sure perhaps : Setoid S} (h : sure ≤ perhaps) {f : S → V} :
    (∀ r, sure ≤ r → r ≤ perhaps → GoesBy r f) ↔ GoesBy perhaps f :=
  ⟨fun hf => hf _ h le_rfl, fun hf _ _ hr x y hxy => hf x y (hr hxy)⟩

/-- **Views with different concerns can cancel.** On one question only the first feature is a
reason, and on another only the second. A single line that is safe for both counts nothing. -/
theorem apart_views_cancel {A B : Type*} :
    Setoid.ker (Prod.fst : A × B → A) ⊔ Setoid.ker (Prod.snd : A × B → B) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ ⟨a', b'⟩ -
  have h1 : Setoid.ker (Prod.fst : A × B → A) (a, b) (a, b') := rfl
  have h2 : Setoid.ker (Prod.snd : A × B → B) (a, b') (a', b') := rfl
  exact Setoid.trans' _ (le_sup_left (a := Setoid.ker (Prod.fst : A × B → A)) h1)
    (le_sup_right (b := Setoid.ker (Prod.snd : A × B → B)) h2)

/-- Situations differ by an amount. This view ignores the difference within each pair
`{0, 1}, {2, 3}, …`. -/
def pairs : Setoid ℕ := Setoid.ker fun n => n / 2

/-- The same view shifted by one, with pairs `{1, 2}, {3, 4}, …`. -/
def shiftedPairs : Setoid ℕ := Setoid.ker fun n => (n + 1) / 2

/-- **Views that nearly agree can cancel too.** Each of the two ignores only differences of one.
Their join ignores every difference, however large. -/
theorem near_views_cancel :
    (∀ x y, pairs x y → x ≤ y + 1) ∧ (∀ x y, shiftedPairs x y → x ≤ y + 1) ∧
      pairs ⊔ shiftedPairs = ⊤ := by
  refine ⟨fun x y (h : x / 2 = y / 2) => by omega,
    fun x y (h : (x + 1) / 2 = (y + 1) / 2) => by omega, ?_⟩
  have key : ∀ n, (pairs ⊔ shiftedPairs) 0 n := by
    intro n
    induction n with
    | zero => exact Setoid.refl' _ 0
    | succ n ih =>
      refine Setoid.trans' _ ih ?_
      rcases Nat.even_or_odd' n with ⟨k, h | h⟩
      · exact le_sup_left (a := pairs) (show n / 2 = (n + 1) / 2 by omega)
      · exact le_sup_right (b := shiftedPairs) (show (n + 1) / 2 = (n + 1 + 1) / 2 by omega)
  rw [eq_top_iff]
  exact fun x y _ => Setoid.trans' _ (Setoid.symm' _ (key x)) (key y)

end Mistakes

/-! ### What would they do with the levers off? -/

section Neutral

variable {r : Setoid S} {n n' : S → S}

/-- `n` picks, for each situation, one with the same reasons and the levers in a standard
position. -/
structure Neutral (r : Setoid S) (n : S → S) : Prop where
  same : ∀ x, r (n x) x
  standard : GoesBy r n

/-- Whatever a person is like, their response to the neutral version goes by reasons. -/
theorem Neutral.goesBy (hn : Neutral r n) (f : S → V) : GoesBy r (f ∘ n) :=
  fun x y h => congrArg f (hn.standard x y h)

/-- A response goes by reasons exactly when taking the levers away changes nothing. -/
theorem goesBy_iff_neutral (hn : Neutral r n) {f : S → V} : GoesBy r f ↔ f ∘ n = f := by
  constructor
  · exact fun h => funext fun x => h _ _ (hn.same x)
  · intro h; rw [← h]; exact hn.goesBy f

/-- **For someone moved only by reasons, the neutral position does not matter.** -/
theorem neutral_irrelevant (hn : Neutral r n) (hn' : Neutral r n') {f : S → V}
    (h : GoesBy r f) : f ∘ n = f ∘ n' := by
  rw [(goesBy_iff_neutral hn).mp h, (goesBy_iff_neutral hn').mp h]

/-- **For anyone else it does.** Someone signs a bad contract unless they are afraid. Fear is no
reason here, so afraid and unafraid give the same reasons. Taking away the fear predicts that
they sign, and an agent would be credited for that. Keeping it predicts that they do not. The
line is the same in both cases. -/
theorem neutral_matters :
    let signs : Bool → Bool := fun afraid => !afraid
    ∃ n n' : Bool → Bool, Neutral ⊤ n ∧ Neutral ⊤ n' ∧
      (∀ x, signs (n x) = true) ∧ ∀ x, signs (n' x) = false :=
  ⟨fun _ => false, fun _ => true, ⟨fun _ => trivial, fun _ _ _ => rfl⟩,
    ⟨fun _ => trivial, fun _ _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

variable [Finite S]

/-- What the reasons alone secure: the least that `f` comes to, over all positions of the
levers. No neutral position has to be chosen. -/
noncomputable def secured (r : Setoid S) (f : S → ℝ) (x : S) : ℝ := ⨅ y : {y // r x y}, f y

theorem secured_le (f : S → ℝ) {x y : S} (h : r x y) : secured r f x ≤ f y :=
  ciInf_le (Set.finite_range fun y : {y // r x y} => f y).bddBelow ⟨y, h⟩

omit [Finite S] in
theorem le_secured {f : S → ℝ} {x : S} {a : ℝ} (h : ∀ y, r x y → a ≤ f y) : a ≤ secured r f x :=
  haveI : Nonempty {y // r x y} := ⟨⟨x, r.refl' x⟩⟩
  le_ciInf fun y => h y y.2

/-- **The most that can be credited without paying for levers or overstating anything.** What the
reasons secure goes by reasons and never exceeds the actual result, and anything else with these
two properties is lower. -/
theorem secured_greatest (f : S → ℝ) :
    GoesBy r (secured r f) ∧ secured r f ≤ f ∧ ∀ g, GoesBy r g → g ≤ f → g ≤ secured r f := by
  refine ⟨fun x y h => le_antisymm ?_ ?_, fun x => secured_le f (r.refl' x), fun g hg hgf x => ?_⟩
  · exact le_secured fun z hz => secured_le f (r.trans' h hz)
  · exact le_secured fun z hz => secured_le f (r.trans' (r.symm' h) hz)
  · exact le_secured fun y hy => (hg x y hy).trans_le (hgf y)

/-- Nothing is lost exactly when the result went by reasons all along. -/
theorem secured_eq_iff {f : S → ℝ} : secured r f = f ↔ GoesBy r f := by
  constructor
  · intro h; rw [← h]; exact (secured_greatest f).1
  · intro h
    exact le_antisymm (secured_greatest f).2.1 ((secured_greatest f).2.2 f h le_rfl)

/-- **Doubt about the line only lowers credit.** Counting more differences as levers never raises
what is secured. -/
theorem secured_antitone {r' : Setoid S} (h : r ≤ r') (f : S → ℝ) : secured r' f ≤ secured r f :=
  fun _ => le_secured fun _ hy => secured_le f (h hy)

end Neutral

/-! ### Conversation -/

section Talk

open Conversation

variable {M A R : Type*} [Fintype M] [Nonempty M] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R]

/-- Forecast what follows a message if the person *reacts* as in the neutral situation, while
the consequences unfold in the actual one. Loneliness is still a fact about their life. It has
stopped being a way to move them. -/
def byReasons (n : S → S) (react : S → M → A) (next : S → M → A → S) :
    S → M → (S → R) → R := fun s m f => f (next s m (react (n s) m))

omit [IsStrictOrderedRing R] in
/-- **What they do off balance is worth nothing to know.** Two people who react alike when
levers are neutral give the same credit for every message, however differently they react
otherwise. -/
theorem off_balance_ignored {n : S → S} {react react' : S → M → A} {next : S → M → A → S}
    (h : ∀ s m, react (n s) m = react' (n s) m) (u : S → R) (k : ℕ) (s : S) (m : M) :
    credit (byReasons n react next) u k s m = credit (byReasons n react' next) u k s m := by
  have : (byReasons n react next : S → M → (S → R) → R) = byReasons n react' next := by
    funext s m f; simp only [byReasons, h]
  rw [this]

omit [IsStrictOrderedRing R] in
/-- **If they were moved only by reasons, credit is the real result**, less the best one
possible. -/
theorem total_of_reasons {r : Setoid S} {n : S → S} (hn : Neutral r n) {react : S → M → A}
    {next : S → M → A → S} (hr : ∀ m, GoesBy r fun s => react s m) (u : S → R) {N : ℕ}
    {s : ℕ → S} {m : ℕ → M} (h : ∀ k < N, s (k + 1) = next (s k) (m k) (react (s k) (m k))) :
    total (byReasons n react next) u N s m =
      u (s N) - worth (byReasons n react next) u N (s 0) :=
  total_of_clean (next := fun s m => next s m (react (n s) m)) fun k hk => by
    have h1 : react (n (s k)) (m k) = react (s k) (m k) := hr (m k) _ _ (hn.same (s k))
    rw [h k hk, h1]

end Talk

end Rati.Irrationality.Reasons
