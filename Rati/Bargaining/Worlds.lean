/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bargaining inside a world where parties come and go

`History.lean` hands a rule the past from outside. Here everything is a move in one world. A world
is a tree. At each point somebody may act, and the options lead to further worlds. Splitting up,
teaming up and leaving or destroying a trace are ordinary options: they lead to worlds in which
different people act as one, or in which a different mark is found.

A rule says what everybody ends up with, given the *present* world and nothing else. Whatever it
knows of the past, it reads off marks that are there.

No guarantee is assumed. `TalkFirst` only asks that nobody gains by acting before talking, given
that the same rule will be used afterwards. What a party can fall back on is then whatever its own
move would lead to.

* `fallback_rule`: such rules exist. The fallback comes from the world and the rule together.
* `unmarked_split_pays`: if a split leaves no mark, some split pays, for every such rule.
* `marks_suffice`: if splits leave marks, one rule that reads them makes every split worth nothing.
* `memory_is_marks` and `blind_iff`: a rule with a memory is the same as a rule without one in a
  world that keeps full records. Without records only rules that ignore the past are left.
* `binding_threat_pays` and `marked_threat_earns_nothing`: a binding threat pays under every such
  rule, unless the rule may settle a world differently because a threat led to it.
* `first_team_matters`: no memory makes it irrelevant who teamed up first.
-/

namespace Rati.Bargaining.Worlds

open Finset

variable {α ρ : Type}

/-- A world. `α` are the bearers of wants, `ρ` the marks the past may leave. At `act r g m next`
the mark is `r`, those with equal `g` act as one, and the party of `m` moves. -/
inductive World (α ρ : Type) : Type
  | done (mark : ρ) (u : α → ℝ) : World α ρ
  | act (mark : ρ) (group : α → α) (mover : α) (n : ℕ) (next : Fin (n + 1) → World α ρ) :
      World α ρ

namespace World

/-- The mark found in the present. -/
def mark : World α ρ → ρ
  | done r _ => r
  | act r _ _ _ _ => r

variable [Fintype α]

/-- The largest total that can still be reached. -/
noncomputable def best : World α ρ → ℝ
  | done _ u => ∑ a, u a
  | act _ _ _ _ next => univ.sup' univ_nonempty fun i => (next i).best

theorem best_next_le (r : ρ) (g : α → α) (m : α) (n : ℕ) (next : Fin (n + 1) → World α ρ)
    (i : Fin (n + 1)) : (next i).best ≤ (act r g m n next).best :=
  le_sup' (fun i => (next i).best) (mem_univ i)

/-- The same world, except that the parties are always those given by `o`. -/
def undo (o : α → α) : World α ρ → World α ρ
  | done r u => done r u
  | act r _ m n next => act r o m n fun i => (next i).undo o

theorem best_undo (o : α → α) : ∀ W : World α ρ, (W.undo o).best = W.best
  | done _ _ => rfl
  | act _ _ _ _ next => by simp only [undo, best, best_undo o (next _)]

end World

open World

/-- A rule for the present world. -/
abbrev Rule (α ρ : Type) := World α ρ → α → ℝ

variable [Fintype α] [DecidableEq α]

/-- What the party of `m` has in total, when those with equal `g` act as one. -/
def held (g : α → α) (m : α) (v : α → ℝ) : ℝ := ∑ a with g a = g m, v a

/-- When all is done, it is done. -/
def KeepsFacts (V : Rule α ρ) : Prop := ∀ r u, V (done r u) = u

/-- Nothing is wasted at `W`. -/
def EfficientAt (V : Rule α ρ) (W : World α ρ) : Prop := ∑ a, V W a = W.best

/-- At `W`, the party whose move it is does not gain by acting before talking. -/
def TalkFirstAt (V : Rule α ρ) : World α ρ → Prop
  | done _ _ => True
  | act r g m n next => ∀ i, held g m (V (next i)) ≤ held g m (V (act r g m n next))

/-- At the last move, if one option is best for every present party, every party gets just that. -/
def NoBlackmailAt (V : Rule α ρ) : World α ρ → Prop
  | done _ _ => True
  | act r g m n next => ∀ (u : Fin (n + 1) → α → ℝ), (∀ i, ∃ s, next i = done s (u i)) →
      ∀ i₀, (∀ i a, held g a (u i) ≤ held g a (u i₀)) →
        ∀ a, held g a (V (act r g m n next)) = held g a (u i₀)

/-! ### Bargaining over what a move would lead to -/

theorem exists_favourite {n : ℕ} (f t : Fin (n + 1) → ℝ) :
    ∃ i, (∀ j, f j ≤ f i) ∧ ∀ j, f j = f i → t j ≤ t i := by
  classical
  obtain ⟨k, -, hk⟩ := exists_max_image univ f univ_nonempty
  replace hk := fun j => hk j (mem_univ j)
  obtain ⟨i, hi, hmax⟩ := exists_max_image (univ.filter fun j => f j = f k) t ⟨k, by simp⟩
  have hik : f i = f k := (mem_filter.mp hi).2
  exact ⟨i, fun j => hik ▸ hk j, fun j hj => hmax j (by simp [hj, hik])⟩

/-- The mover's favourite option. Ties go to the option with the larger total `t`. -/
noncomputable def favourite {n : ℕ} (f t : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  (exists_favourite f t).choose

theorem le_favourite {n : ℕ} (f t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    f j ≤ f (favourite f t) := (exists_favourite f t).choose_spec.1 j

theorem tie_favourite {n : ℕ} (f t : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (h : f j = f (favourite f t)) : t j ≤ t (favourite f t) :=
  (exists_favourite f t).choose_spec.2 j h

/-- If talks failed, the mover would take its favourite option, and the rule would go on from there.
Start from that, and divide what can still be gained in proportion to `w`. -/
noncomputable def fallback (w : α → ℝ) : Rule α ρ
  | done _ u => u
  | act r g m n next =>
      let i := favourite (fun i => held g m (fallback w (next i))) fun i => (next i).best
      fun a => fallback w (next i) a + w a * ((act r g m n next).best - (next i).best)

variable {w : α → ℝ}

theorem fallback_efficient (hw : ∑ a, w a = 1) :
    ∀ W : World α ρ, EfficientAt (fallback w) W
  | done _ _ => rfl
  | act r g m n next => by
      simp only [EfficientAt, fallback]
      rw [sum_add_distrib, ← sum_mul, hw, fallback_efficient hw (next _)]
      ring

theorem fallback_talkFirst (hw : ∀ a, 0 ≤ w a) : ∀ W : World α ρ, TalkFirstAt (fallback w) W
  | done _ _ => trivial
  | act r g m n next => fun i => by
      refine (le_favourite (fun i => held g m (fallback w (next i))) (fun i => (next i).best)
        i).trans ?_
      refine sum_le_sum fun a _ => ?_
      simp only [fallback]
      exact le_add_of_nonneg_right (mul_nonneg (hw a) (sub_nonneg.mpr (best_next_le ..)))

theorem sum_held_congr {g : α → α} {u v : α → ℝ} (h : ∀ a, held g a u ≤ held g a v)
    (hs : ∑ a, u a = ∑ a, v a) (a : α) : held g a u = held g a v := by
  have key : ∀ k, (∑ b with g b = k, u b) ≤ ∑ b with g b = k, v b := fun k => by
    by_cases hk : ∃ b, g b = k
    · obtain ⟨b, rfl⟩ := hk; exact h b
    · push Not at hk
      simp [filter_false_of_mem fun b _ => hk b]
  have hs' : ∑ k, (∑ b with g b = k, u b) = ∑ k, ∑ b with g b = k, v b := by
    rw [sum_fiberwise, sum_fiberwise, hs]
  exact (sum_eq_sum_iff_of_le fun k _ => key k).mp hs' (g a) (mem_univ _)

/-- At a last move with an option that is best for everybody, the mover's favourite is worth the
same to everybody, and nothing further can be gained. -/
theorem favourite_of_agreement {g : α → α} {m : α} {n : ℕ} {u : Fin (n + 1) → α → ℝ}
    {t : Fin (n + 1) → ℝ} (ht : ∀ i, t i = ∑ a, u i a) {i₀ : Fin (n + 1)}
    (h : ∀ i a, held g a (u i) ≤ held g a (u i₀)) :
    (∀ a, held g a (u (favourite (fun i => held g m (u i)) t)) = held g a (u i₀)) ∧
      ∀ i, t i ≤ t (favourite (fun i => held g m (u i)) t) := by
  set k := favourite (fun i => held g m (u i)) t with hk
  have hle : ∀ i, t i ≤ t i₀ := fun i => by
    rw [ht, ht, ← sum_fiberwise univ g (u i), ← sum_fiberwise univ g (u i₀)]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : ∃ b, g b = k
    · obtain ⟨b, rfl⟩ := hk; exact h i b
    · push Not at hk
      simp [filter_false_of_mem fun b _ => hk b]
  have h0 : t i₀ ≤ t k := tie_favourite (fun i => held g m (u i)) t i₀
    (le_antisymm (le_favourite (fun i => held g m (u i)) t i₀) (h k m))
  exact ⟨sum_held_congr (h k) (by rw [← ht, ← ht]; exact le_antisymm (hle k) h0),
    fun i => (hle i).trans h0⟩

theorem fallback_noBlackmail : ∀ W : World α ρ, NoBlackmailAt (fallback w) W
  | done _ _ => trivial
  | act r g m n next => fun u hu i₀ h a => by
      choose s hs using hu
      obtain rfl : next = fun i => done (s i) (u i) := funext hs
      obtain ⟨h1, h2⟩ := favourite_of_agreement (m := m) (t := fun i => ∑ a, u i a)
        (fun _ => rfl) h
      have hb : (act r g m n fun i => done (s i) (u i)).best =
          ∑ a, u (favourite (fun i => held g m (u i)) fun i => ∑ a, u i a) a :=
        le_antisymm (sup'_le _ _ fun i _ => h2 i) (best_next_le r g m n _ _)
      rw [← h1 a]
      refine sum_congr rfl fun b _ => ?_
      simp only [best] at hb
      simp only [fallback, best, hb, sub_self, mul_zero, add_zero]

/-- **The fallback need not be supplied.** For any division `w` of gains there is a rule that keeps
to the facts, wastes nothing, gives nobody a reason to act before talking, and yields to no
blackmail at the last move. It is told only how to divide gains. -/
theorem fallback_rule (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) :
    KeepsFacts (fallback w : Rule α ρ) ∧ ∀ W : World α ρ,
      EfficientAt (fallback w) W ∧ TalkFirstAt (fallback w) W ∧ NoBlackmailAt (fallback w) W :=
  ⟨fun _ _ => rfl, fun W => ⟨fallback_efficient h1 W, fallback_talkFirst h0 W,
    fallback_noBlackmail W⟩⟩

/-! ### A split that leaves no mark -/

theorem held_three (g : Fin 3 → Fin 3) (m : Fin 3) (v : Fin 3 → ℝ) :
    held g m v = (if g 0 = g m then v 0 else 0) + (if g 1 = g m then v 1 else 0) +
      if g 2 = g m then v 2 else 0 := by
  rw [held, sum_filter, Fin.sum_univ_three]

/-- `0` runs a factory. Polluting gains it `1` and costs `1` and `2` a loss of `2` each. The mark
is `r` and those with equal `g` act as one. -/
def air (r : ρ) (g : Fin 3 → Fin 3) : World (Fin 3) ρ :=
  act r g 0 1 ![done r 0, done r ![1, -2, -2]]

/-- The owner may keep the factory and a house together, or split into the world `after`. -/
def owner (r : ρ) (g : Fin 3 → Fin 3) (after : World (Fin 3) ρ) : World (Fin 3) ρ :=
  act r g 0 1 ![air r g, after]

/-- **If a split leaves no mark, some split pays.** Either house may have belonged to the owner. If
both splits lead to the very same world, one of the owners gains at least `1/2` from being able to
split. Without a split it would have nothing. -/
theorem unmarked_split_pays {V : Rule (Fin 3) ρ} (hf : KeepsFacts V)
    (he : ∀ W, EfficientAt V W) (ht : ∀ W, TalkFirstAt V W) (hb : ∀ W, NoBlackmailAt V W) (r : ρ) :
    ∃ g : Fin 3 → Fin 3, (g = ![0, 0, 2] ∨ g = ![0, 1, 0]) ∧
      held g 0 (V (air r g)) = 0 ∧ 1 / 2 ≤ held g 0 (V (owner r g (air r id))) := by
  have stay : ∀ g : Fin 3 → Fin 3, (g = ![0, 0, 2] ∨ g = ![0, 1, 0]) →
      held g 0 (V (air r g)) = 0 := fun g hg => by
    have := hb (air r g) ![0, ![1, -2, -2]]
      (fun i => ⟨r, by fin_cases i <;> rfl⟩) 0 (fun i a => by
        rcases hg with rfl | rfl <;> fin_cases i <;> fin_cases a <;>
          norm_num [held_three]) 0
    exact this.trans (by simp [held])
  have h0 : 1 ≤ V (air r id) 0 := by
    have := ht (air r id) 1
    simpa [air, held_three, hf r _] using this
  have hs : 0 ≤ ∑ a, V (air r id) a := by
    rw [he (air r id)]
    refine le_trans (le_of_eq ?_) (best_next_le r id 0 1 _ 0)
    simp [best]
  have hr : ∀ g, held g 0 (V (air r id)) ≤ held g 0 (V (owner r g (air r id))) := fun g =>
    ht (owner r g (air r id)) 1
  rw [Fin.sum_univ_three] at hs
  by_cases h : 1 / 2 ≤ V (air r id) 0 + V (air r id) 1
  · refine ⟨_, Or.inl rfl, stay _ (Or.inl rfl), le_trans ?_ (hr _)⟩
    simpa [held_three] using h
  · refine ⟨_, Or.inr rfl, stay _ (Or.inr rfl), le_trans ?_ (hr _)⟩
    have : 1 / 2 ≤ V (air r id) 0 + V (air r id) 2 := by linarith
    simpa [held_three] using this

/-! ### Splits that leave a mark -/

/-- What the original party of `m` gets if nobody had ever split. -/
noncomputable def whole (w : α → ℝ) (o : α → α) (W : World α ρ) (m : α) : ℝ :=
  held o m (fallback w (W.undo o))

/-- Let the original parties `o` bargain. Inside each, start from what the present mover's favourite
option would lead to, and divide the difference equally. -/
noncomputable def remember (w : α → ℝ) (o : α → α) : Rule α ρ
  | done _ u => u
  | act r g m n next =>
      let i := favourite (fun i => held g m (remember w o (next i))) fun i => (next i).best
      fun a => remember w o (next i) a +
        (whole w o (act r g m n next) a - whole w o (next i) a) / #{b | o b = o a}

theorem held_eq {o : α → α} {a b : α} (h : o a = o b) (v : α → ℝ) : held o a v = held o b v := by
  simp only [held, h]

/-- Splits do not change what an original party has in total. -/
theorem held_remember (o : α → α) (m : α) :
    ∀ W : World α ρ, held o m (remember w o W) = whole w o W m
  | done _ _ => rfl
  | act r g k n next => by
      set i := favourite (fun i => held g k (remember w o (next i))) fun i => (next i).best with hi
      have ih := held_remember o m (next i)
      have hc : ((#{b | o b = o m} : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (card_ne_zero_of_mem (a := m) (by simp))
      have : held o m (remember w o (act r g k n next)) = held o m (remember w o (next i)) +
          ∑ a with o a = o m, (whole w o (act r g k n next) m - whole w o (next i) m) /
            #{b | o b = o m} := by
        rw [held, held, ← sum_add_distrib]
        refine sum_congr rfl fun a ha => ?_
        have hoa : o a = o m := (mem_filter.mp ha).2
        simp only [remember, ← hi, whole, held_eq hoa, hoa]
      rw [this, ih, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc]
      ring

theorem remember_efficient (h1 : ∑ a, w a = 1) (o : α → α) (W : World α ρ) :
    EfficientAt (remember w o) W := by
  have key : ∀ k, (∑ a with o a = k, remember w o W a) =
      ∑ a with o a = k, fallback w (W.undo o) a := fun k => by
    by_cases hk : ∃ b, o b = k
    · obtain ⟨b, rfl⟩ := hk; exact held_remember o b W
    · push Not at hk
      simp [filter_false_of_mem fun b _ => hk b]
  rw [EfficientAt, ← sum_fiberwise univ o, sum_congr rfl fun k _ => key k, sum_fiberwise,
    fallback_efficient h1, best_undo]

/-- `g` only splits the parties of `o`, and never mixes them. -/
def Splits (o g : α → α) : Prop := ∀ a b, g a = g b → o a = o b

theorem remember_talkFirst (h0 : ∀ a, 0 ≤ w a) {o : α → α} (r : ρ) {g : α → α} (hg : Splits o g)
    (m : α) (n : ℕ) (next : Fin (n + 1) → World α ρ) :
    TalkFirstAt (remember w o) (act r g m n next) := fun j => by
  refine (le_favourite (fun i => held g m (remember w o (next i))) (fun i => (next i).best)
    j).trans ?_
  refine sum_le_sum fun a ha => ?_
  have hoa : o a = o m := hg a m (mem_filter.mp ha).2
  simp only [remember]
  refine le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg _))
  simp only [whole, held_eq hoa]
  exact fallback_talkFirst h0 (act r o m n fun i => (next i).undo o) _

theorem Splits.held_le {o g : α → α} (hg : Splits o g) {u v : α → ℝ}
    (h : ∀ a, held g a u ≤ held g a v) (m : α) : held o m u ≤ held o m v := by
  have split : ∀ x : α → ℝ, held o m x =
      ∑ k, ∑ a with g a = k, if o a = o m then x a else 0 := fun x => by
    rw [sum_fiberwise, held, sum_filter]
  rw [split, split]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : ∃ b, g b = k
  · obtain ⟨b, rfl⟩ := hk
    by_cases hb : o b = o m
    · have : ∀ x : α → ℝ, (∑ a with g a = g b, if o a = o m then x a else 0) = held g b x :=
        fun x => sum_congr rfl fun a ha => by
          rw [ite_eq_left ((hg a b (mem_filter.mp ha).2).trans hb)]
      rw [this, this]
      exact h b
    · have : ∀ x : α → ℝ, (∑ a with g a = g b, if o a = o m then x a else 0) = 0 :=
        fun x => sum_eq_zero fun a ha => by
          rw [ite_eq_right fun e => hb ((hg a b (mem_filter.mp ha).2).symm.trans e)]
      rw [this, this]
  · push Not at hk
    simp [filter_false_of_mem fun b _ => hk b]

theorem remember_noBlackmail {o : α → α} (r : ρ) {g : α → α} (hg : Splits o g)
    (m : α) (n : ℕ) (next : Fin (n + 1) → World α ρ) :
    NoBlackmailAt (remember w o) (act r g m n next) := fun u hu i₀ h a => by
  choose s hs using hu
  obtain rfl : next = fun i => done (s i) (u i) := funext hs
  obtain ⟨h1, -⟩ := favourite_of_agreement (m := m) (t := fun i => ∑ a, u i a) (fun _ => rfl) h
  set k := favourite (fun i => held g m (u i)) fun i => ∑ a, u i a with hk
  have hw : ∀ b, whole w o (act r g m n fun i => done (s i) (u i)) b = held o b (u k) := fun b => by
    have := fallback_noBlackmail (w := w) (act r o m n fun i => done (s i) (u i)) u
      (fun i => ⟨s i, rfl⟩) i₀ (fun i a => hg.held_le (h i) a) b
    exact this.trans (le_antisymm (hg.held_le (fun a => (h1 a).ge) b)
      (hg.held_le (fun a => (h1 a).le) b))
  rw [← h1 a]
  refine sum_congr rfl fun b _ => ?_
  have hd : whole w o (done (s k) (u k)) b = held o b (u k) := rfl
  simp only [remember, best, ← hk, hw, hd, sub_self, zero_div, add_zero]

/-- The marks tell who was one party at the start, and since then parties have only split. -/
def Marked (o : α → α) : World α (α → α) → Prop
  | done r _ => r = o
  | act r g _ _ next => r = o ∧ Splits o g ∧ ∀ i, Marked o (next i)

omit [Fintype α] [DecidableEq α] in
theorem Marked.mark {o : α → α} : ∀ {W : World α (α → α)}, Marked o W → W.mark = o
  | done _ _, h => h
  | act _ _ _ _ _, h => h.1

/-- The rule that reads off the mark who was one party at the start. -/
noncomputable def readMarks (w : α → ℝ) : Rule α (α → α) := fun W => remember w W.mark W

theorem readMarks_eq {o : α → α} {W : World α (α → α)} (h : Marked o W) :
    readMarks w W = remember w o W := by rw [readMarks, h.mark]

theorem TalkFirstAt.congr {V V' : Rule α ρ} {r : ρ} {g : α → α} {m : α} {n : ℕ}
    {next : Fin (n + 1) → World α ρ} (h : V (act r g m n next) = V' (act r g m n next))
    (hn : ∀ i, V (next i) = V' (next i)) (H : TalkFirstAt V' (act r g m n next)) :
    TalkFirstAt V (act r g m n next) := fun i => by rw [h, hn i]; exact H i

theorem NoBlackmailAt.congr {V V' : Rule α ρ} {r : ρ} {g : α → α} {m : α} {n : ℕ}
    {next : Fin (n + 1) → World α ρ} (h : V (act r g m n next) = V' (act r g m n next))
    (H : NoBlackmailAt V' (act r g m n next)) :
    NoBlackmailAt V (act r g m n next) := fun u hu i₀ hi a => by rw [h]; exact H u hu i₀ hi a

theorem readMarks_talkFirst (h0 : ∀ a, 0 ≤ w a) {o : α → α} :
    ∀ {W : World α (α → α)}, Marked o W → TalkFirstAt (readMarks w) W
  | done _ _, _ => trivial
  | act r _ m n next, h => .congr (readMarks_eq h) (fun i => readMarks_eq (h.2.2 i))
      (remember_talkFirst h0 r h.2.1 m n next)

theorem readMarks_noBlackmail {o : α → α} :
    ∀ {W : World α (α → α)}, Marked o W → NoBlackmailAt (readMarks w) W
  | done _ _, _ => trivial
  | act r _ m n next, h => .congr (readMarks_eq h) (remember_noBlackmail r h.2.1 m n next)

/-- A choice between worlds that differ only by splits is worth what each of them is worth. -/
theorem whole_choice {o g : α → α} {r : ρ} {k : α} {n : ℕ} {next : Fin (n + 1) → World α ρ}
    {W : World α ρ} (h : ∀ i, (next i).undo o = W.undo o) (m : α) :
    whole w o (act r g k n next) m = whole w o W m := by
  have hb : (act r o k n fun _ => W.undo o).best = (W.undo o).best := by simp [best]
  have hf : fallback w (act r o k n fun _ => W.undo o) = fallback w (W.undo o) := by
    funext a
    simp only [fallback, hb, sub_self, mul_zero, add_zero]
  simp only [whole, undo, h, hf]

/-- **If splits leave marks, no split pays.** One rule, which sees only the present world with its
marks, keeps to the facts, wastes nothing, gives nobody a reason to act before talking and yields to
no blackmail at the last move. Two worlds that differ only by splits give every original party the
same total. And having the choice between such worlds is worth exactly nothing. -/
theorem marks_suffice (h0 : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) :
    ∃ V : Rule α (α → α), KeepsFacts V ∧ ∀ (o : α → α) (W : World α (α → α)), Marked o W →
      EfficientAt V W ∧ TalkFirstAt V W ∧ NoBlackmailAt V W ∧
      (∀ W', Marked o W' → W'.undo o = W.undo o → ∀ m, held o m (V W') = held o m (V W)) ∧
      ∀ r g k n next, Marked o (act r g k n next) → (∀ i, (next i).undo o = W.undo o) →
        ∀ m, held o m (V (act r g k n next)) = held o m (V W) := by
  refine ⟨readMarks w, fun r u => by simp only [readMarks, remember], fun o W hW => ⟨?_,
    readMarks_talkFirst h0 hW, readMarks_noBlackmail hW, fun W' hW' hu m => ?_,
    fun r g k n next hc hn m => ?_⟩⟩
  · rw [EfficientAt, readMarks_eq hW]
    exact remember_efficient h1 o W
  · rw [readMarks_eq hW, readMarks_eq hW', held_remember, held_remember, whole, whole, hu]
  · rw [readMarks_eq hW, readMarks_eq hc, held_remember, held_remember, whole_choice hn]

/-! ### Taking a memory out of the rule and putting it into the world -/

/-- A rule that is handed the past from outside, as the list of worlds passed through. -/
abbrev HistoryRule (α : Type) := List (World α Unit) → World α Unit → α → ℝ

/-- The same world with full records: each present carries its past as a mark. -/
def record (past : List (World α Unit)) : World α Unit → World α (List (World α Unit))
  | done _ u => done past u
  | act _ g m n next => act past g m n fun i => record (act () g m n next :: past) (next i)

/-- Remove all marks. -/
def erase : World α ρ → World α Unit
  | done _ u => done () u
  | act _ g m n next => act () g m n fun i => erase (next i)

omit [Fintype α] [DecidableEq α] in
theorem erase_record : ∀ (past : List (World α Unit)) (W : World α Unit),
    erase (record past W) = W
  | _, done _ _ => rfl
  | past, act _ g m n next => by
      simp only [record, erase]
      congr 1
      exact funext fun i => erase_record _ (next i)

omit [Fintype α] [DecidableEq α] in
/-- **A memory is the same as marks.** Any rule that is handed the past agrees with a rule that sees
only the present, in the world that keeps full records. -/
theorem memory_is_marks (H : HistoryRule α) :
    ∃ V : Rule α (List (World α Unit)), ∀ past W, V (record past W) = H past W :=
  ⟨fun W => H W.mark (erase W), fun past W => by
    have : (record past W).mark = past := by cases W <;> rfl
    simp only [this, erase_record]⟩

omit [Fintype α] [DecidableEq α] in
/-- Without records, exactly the rules that ignore the past are left. -/
theorem blind_iff (H : HistoryRule α) :
    (∃ V : Rule α Unit, ∀ past W, H past W = V W) ↔ ∀ p q W, H p W = H q W :=
  ⟨fun ⟨V, hV⟩ p q W => by rw [hV, hV], fun h => ⟨H [], fun p W => h p [] W⟩⟩

/-! ### Binding threats -/

/-- `0` has bound itself: if `1` pays `1`, nothing happens; if not, `0` burns something, which costs
`0` one and `1` two. Now `1` must choose. -/
def bound (r : ρ) : World (Fin 2) ρ :=
  act r id 1 1 ![done r ![1, -1], done r ![-1, -2]]

/-- `0` can leave things as they are, or bind itself. -/
def threat (r s : ρ) : World (Fin 2) ρ := act r id 0 1 ![done r 0, bound s]

/-- **Binding threats pay, if present agreement always settles things.** Once `0` is bound, both
prefer that `1` pays. So any rule that yields to no blackmail at the last move, and gives nobody a
reason to act before talking, pays `0` for being able to threaten. No mark `s` helps. -/
theorem binding_threat_pays {V : Rule (Fin 2) ρ} (r s : ρ) (ht : TalkFirstAt V (threat r s))
    (hb : NoBlackmailAt V (bound s)) : 1 ≤ V (threat r s) 0 := by
  have h := hb ![![1, -1], ![-1, -2]] (fun i => ⟨s, by fin_cases i <;> rfl⟩) 0
    (fun i a => by
      fin_cases i <;> fin_cases a <;> norm_num [held, sum_filter, Fin.sum_univ_two]) 0
  have h' := ht 1
  change held id 0 (V (bound s)) = _ at h
  change held id 0 (V (bound s)) ≤ held id 0 (V (threat r s)) at h'
  rw [h] at h'
  simpa [held, sum_filter, Fin.sum_univ_two] using h'

open Classical in
/-- Like `fallback`, except that the world `B` is settled by `v`. -/
noncomputable def settle (w : α → ℝ) (B : World α ρ) (v : α → ℝ) : Rule α ρ
  | done _ u => u
  | act r g m n next =>
      let i := favourite (fun i => held g m (settle w B v (next i))) fun i => (next i).best
      if act r g m n next = B then v else
        fun a => settle w B v (next i) a + w a * ((act r g m n next).best - (next i).best)

theorem settle_efficient (hw : ∑ a, w a = 1) {B : World α ρ} {v : α → ℝ}
    (hv : ∑ a, v a = B.best) : ∀ W : World α ρ, EfficientAt (settle w B v) W
  | done _ _ => rfl
  | act r g m n next => by
      rw [EfficientAt, settle]
      split_ifs with h
      · rw [hv, h]
      · rw [sum_add_distrib, ← sum_mul, hw, settle_efficient hw hv (next _)]
        ring

/-- **A mark that a threat was made is enough.** Some rule wastes nothing, gives nobody a reason to
act before talking, yields to no blackmail at the last move of any world not marked as a threat, and
pays nothing for being able to threaten. In the marked world it gives the payment back. -/
theorem marked_threat_earns_nothing :
    ∃ V : Rule (Fin 2) Bool, KeepsFacts V ∧ (∀ W, EfficientAt V W) ∧ (∀ W, TalkFirstAt V W) ∧
      (∀ W, W.mark = false → NoBlackmailAt V W) ∧ V (threat false true) 0 = 0 := by
  set w : Fin 2 → ℝ := fun _ => 1 / 2 with hw
  have hB : (bound true).best = 0 := by
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) (le_trans (le_of_eq ?_)
      (best_next_le true id 1 1 _ 0))
    · fin_cases i <;> norm_num [best, Fin.sum_univ_two]
    · norm_num [best, Fin.sum_univ_two]
  have hT : (threat false true).best = 0 := by
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) (le_trans (le_of_eq ?_)
      (best_next_le false id 0 1 _ 0))
    · fin_cases i
      · simp [best]
      · exact hB.le
    · simp [best]
  have he : ∀ W, EfficientAt (settle w (bound true) 0) W :=
    settle_efficient (by norm_num [hw]) (by simp [hB])
  have ht : ∀ W, TalkFirstAt (settle w (bound true) 0) W := fun W => by
    cases W with
    | done => trivial
    | act r g m n next =>
      intro i
      rw [settle.eq_2]
      split_ifs with h
      · obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
        fin_cases i <;> norm_num [settle, held, sum_filter, Fin.sum_univ_two]
      · refine (le_favourite (fun i => held g m (settle w (bound true) 0 (next i)))
          (fun i => (next i).best) i).trans (sum_le_sum fun a _ => ?_)
        exact le_add_of_nonneg_right
          (mul_nonneg (by norm_num [hw]) (sub_nonneg.mpr (best_next_le ..)))
  refine ⟨settle w (bound true) 0, fun _ _ => rfl, he, ht, fun W hW => ?_, ?_⟩
  · cases W with
    | done => trivial
    | act r g m n next =>
      intro u hu i₀ h a
      have hne : act r g m n next ≠ bound true := fun e => by
        rw [e] at hW
        exact absurd hW (by simp [bound, World.mark])
      have := fallback_noBlackmail (w := w) (act r g m n next) u hu i₀ h a
      choose s hs using hu
      obtain rfl : next = fun i => done (s i) (u i) := funext hs
      rw [← this, settle, ite_eq_right hne, fallback]
      rfl
  · have hne : threat false true ≠ bound true := fun e => by
      simpa [threat, bound, World.mark] using congrArg World.mark e
    have h0 : ∀ i, settle w (bound true) 0 (![done false 0, bound true] i) = 0 := fun i => by
      fin_cases i
      · rfl
      · change settle w (bound true) 0 (bound true) = 0
        conv_lhs => rw [bound]
        rw [settle, ite_eq_left rfl]
    have hb : ∀ i, (![done false 0, bound true] i : World (Fin 2) Bool).best = 0 := fun i => by
      fin_cases i
      · simp [best]
      · exact hB
    rw [threat] at hne hT ⊢
    rw [settle, ite_eq_right hne]
    simp only [h0, hb, hT]
    simp

/-! ### Teams -/

/-- `0` hands a cake to `1` or to `2` and does not care. Those with equal `g` act as one. -/
def cakeWorld (g : Fin 3 → Fin 3) : World (Fin 3) Unit :=
  act () g 0 1 ![done () ![0, 1, 0], done () ![0, 0, 1]]

/-- **Who teamed up first matters, whatever is remembered.** If the one with the cake has teamed up
with `1`, then `2` gets nothing, and the other way round. This holds for any two pasts and for every
rule with a memory that wastes nothing and gives nobody a reason to act before talking. -/
theorem first_team_matters {H : HistoryRule (Fin 3)} (hf : ∀ p, KeepsFacts (H p))
    (he : ∀ p W, EfficientAt (H p) W) {p : List (World (Fin 3) Unit)}
    (ht : ∀ g i, held g 0 (H (cakeWorld g :: p) (![done () ![0, 1, 0], done () ![0, 0, 1]] i)) ≤
      held g 0 (H p (cakeWorld g))) :
    H p (cakeWorld ![0, 0, 2]) 2 ≤ 0 ∧ H p (cakeWorld ![0, 1, 0]) 1 ≤ 0 ∧
      1 ≤ H p (cakeWorld ![0, 0, 2]) 0 + H p (cakeWorld ![0, 0, 2]) 1 ∧
      1 ≤ H p (cakeWorld ![0, 1, 0]) 0 + H p (cakeWorld ![0, 1, 0]) 2 := by
  have hb : ∀ g, ∑ a, H p (cakeWorld g) a = 1 := fun g => by
    rw [he p (cakeWorld g)]
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) (le_trans (le_of_eq ?_)
      (best_next_le () g 0 1 _ 0))
    · fin_cases i <;> simp [best, Fin.sum_univ_three]
    · simp [best, Fin.sum_univ_three]
  have a := ht ![0, 0, 2] 0
  have b := ht ![0, 1, 0] 1
  have ha := hb ![0, 0, 2]
  have hb := hb ![0, 1, 0]
  simp only [Fin.sum_univ_three] at ha hb
  simp [hf _ _ _, held_three] at a b
  exact ⟨by linarith, by linarith, a, b⟩

end Rati.Bargaining.Worlds
