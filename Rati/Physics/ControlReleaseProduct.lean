/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlReleaseLaws

/-!
# Independent physical systems and a shared release clock

The first joint release is the later of the two local releases. A
component that finishes early keeps evolving. If two registers each
deliver a law from local release, they deliver the product from joint
release exactly when the extra elapsed ticks return each exposed state
to its starting value.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

variable {M K S T Y Z : Type} (F : ClosedSystem M S) (G : ClosedSystem K T)

def pair : ClosedSystem (M × K) (S × T) where
  step z :=
    let l := F.step (z.1.1, z.2.1)
    let r := G.step (z.1.2, z.2.2)
    ((l.1, r.1), (l.2, r.2))

/-- Select the first component of the first input and the second of the second. -/
def mix {A B : Type} (x y : A × B) : A × B := (x.1, y.2)

theorem joint_pair : (F.pair G).JointSplit mix mix :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem history_pair (m : M) (k : K) (x : S) (y : T) (n : ℕ) :
    history (F.pair G).step ((m, k), (x, y)) n =
      ((history F.step (m, x) n |>.1, history G.step (k, y) n |>.1),
       (F.run n m x, G.run n k y)) := by
  induction n generalizing m k x y with
  | zero => rfl
  | succ n ih => exact ih (F.update m x) (G.update k y) (F.act x m) (G.act y k)

theorem run_pair (m : M) (k : K) (x : S) (y : T) (n : ℕ) :
    (F.pair G).run n (m, k) (x, y) = (F.run n m x, G.run n k y) :=
  congrArg Prod.snd (F.history_pair G m k x y n)

theorem after_pair (m : M) (k : K) (w : List (S × T)) :
    (F.pair G).after (m, k) w = (F.after m (w.map Prod.fst), G.after k (w.map Prod.snd)) := by
  induction w generalizing m k with
  | nil => rfl
  | cons p w ih => exact ih (F.update m p.1) (G.update k p.2)

theorem rest_pair [Nonempty S] [Nonempty T] (m : M) (k : K) :
    (F.pair G).Rest (m, k) ↔ F.Rest m ∧ G.Rest k := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨y⟩ := ‹Nonempty T›
  simp only [rest_iff, after_pair]
  constructor
  · intro all
    constructor
    · intro w
      funext s
      have e := congrArg Prod.fst (congrFun (all (w.map (fun i => (i, y)))) (s, y))
      simpa only [List.map_map, Function.comp_def, List.map_id', row, act, pair] using e
    · intro w
      funext s
      have e := congrArg Prod.snd (congrFun (all (w.map (fun i => (x, i)))) (x, s))
      simpa only [List.map_map, Function.comp_def, List.map_id', row, act, pair] using e
  · rintro ⟨l, r⟩ w
    funext s
    exact Prod.ext (congrFun (l _) s.1) (congrFun (r _) s.2)

variable {F G} {m : M} {k : K} {x : S} {y : T} {t u : ℕ}

theorem Release.pair (left : F.Release m x t) (right : G.Release k y u) :
    (F.pair G).Release (m, k) (x, y) (max t u) := by
  let _ : Nonempty S := ⟨x⟩
  let _ : Nonempty T := ⟨y⟩
  simp only [Release, history_pair, rest_pair, left.since, right.since]
  refine ⟨⟨le_max_left _ _, le_max_right _ _⟩, fun v hv smaller => ?_⟩
  exact (not_le.mpr hv) (max_le smaller.1 smaller.2)

theorem Release.factors (h : (F.pair G).Release (m, k) (x, y) t) :
    ∃ l r, F.Release m x l ∧ G.Release k y r ∧ t = max l r := by
  classical
  let _ : Nonempty S := ⟨x⟩
  let _ : Nonempty T := ⟨y⟩
  have both := h.1
  rw [history_pair, rest_pair] at both
  have hl : ∃ n, F.Rest (history F.step (m, x) n).1 := ⟨t, both.1⟩
  have hr : ∃ n, G.Rest (history G.step (k, y) n).1 := ⟨t, both.2⟩
  have l : F.Release m x (Nat.find hl) := ⟨Nat.find_spec hl, fun _ => Nat.find_min hl⟩
  have r : G.Release k y (Nat.find hr) := ⟨Nat.find_spec hr, fun _ => Nat.find_min hr⟩
  exact ⟨_, _, l, r, h.unique (l.pair r)⟩

theorem history_map (f : Y → Y) (g : Z → Z) (i : Y) (j : Z) (n : ℕ) :
    history (Prod.map f g) (i, j) n = (history f i n, history g j n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history_succ, ih, history_succ, history_succ]; rfl

theorem history_more (f : Y → Y) (i : Y) (a n : ℕ) :
    history f i (a + n) = history f (history f i a) n := by
  rw [history, Nat.add_comm, Function.iterate_add_apply]
  rfl

theorem Release.continue_from (h : F.Release m x t) (le : t ≤ u) (n : ℕ) :
    F.run (u + n) m x = history (F.row (history F.step (m, x) t).1) (F.run u m x) n := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_assoc, h.after, h.after, history_more]

/-- Waiting for the other machine is harmless exactly for return times
of the requested dynamics, on each particular input. -/
theorem Delivers.pair_iff {read : S → Y} {see : T → Z} {f : Y → Y} {g : Z → Z}
    (left : F.Delivers read m f) (right : G.Delivers see k g) :
    (F.pair G).Delivers (Prod.map read see) (m, k) (Prod.map f g) ↔
      ∀ x y t u, F.Release m x t → G.Release k y u →
        history f (read x) (u - t) = read x ∧ history g (see y) (t - u) = see y := by
  have run (x y t u) (l : F.Release m x t) (r : G.Release k y u) (n) :
      Prod.map read see ((F.pair G).run (max t u + n) (m, k) (x, y)) =
        (history f (read x) (u - t + n), history g (see y) (t - u + n)) := by
    rw [run_pair]
    apply Prod.ext
    · rw [show max t u + n = t + (u - t + n) by omega]
      exact left.at_release l _
    · rw [show max t u + n = u + (t - u + n) by omega]
      exact right.at_release r _
  constructor
  · intro joint x y t u l r
    have eq := joint.at_release (l.pair r) 0
    rw [run x y t u l r] at eq
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  · rintro ret ⟨x, y⟩
    obtain ⟨t, l, _⟩ := left x
    obtain ⟨u, r, _⟩ := right y
    obtain ⟨a, b⟩ := ret x y t u l r
    refine ⟨_, l.pair r, fun n => ?_⟩
    rw [run x y t u l r, history_more, history_more, a, b]
    exact (history_map _ _ _ _ _).symm

end Rati.Physics.Embedded.ClosedSystem
