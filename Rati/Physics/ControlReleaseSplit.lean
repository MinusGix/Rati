/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlReleaseProduct

/-!
# Which physically independent systems have independent released laws?

For the full readout, every law delivered by an actual product is itself
a product. The relation of available left and right laws need not be
rectangular. Two local preparations can be combined exactly when the two
original inputs are present at their common release.

The intermediate local test uses the mode reached, reapplied to the
original state. It allows a transient alteration that is undone during
the wait for the other system.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

variable {M K S T : Type} (F : ClosedSystem M S) (G : ClosedSystem K T)

/-- The mode reached on each input, if started at that same input,
would run the proposed law. -/
def Chooses (m : M) (f : S → S) : Prop := ∀ x, ∃ t, F.Release m x t ∧
  ∀ n, history (F.row (history F.step (m, x) t).1) x n = history f x n

/-- Each computation can run until joint release without spoiling
the initial data needed by the requested dynamics. -/
def Aligned (m : M) (k : K) : Prop :=
  ∀ x y t u, F.Release m x t → G.Release k y u →
    F.run (max t u) m x = x ∧ G.run (max t u) k y = y

variable {F G} {m : M} {k : K} {f : S → S} {g : T → T}

theorem Delivers.chooses (h : F.Delivers id m f) : F.Chooses m f := by
  intro x
  obtain ⟨t, release, ok⟩ := h x
  refine ⟨t, release, fun n => ?_⟩
  have init : F.run t m x = x := ok 0
  have eq : F.run (t + n) m x = history f x n := ok n
  rwa [release.after, init] at eq

theorem Chooses.delivers_pair (l : F.Chooses m f) (r : G.Chooses k g)
    (ok : F.Aligned G m k) :
    (F.pair G).Delivers id (m, k) (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨t, ht, left⟩ := l x
  obtain ⟨u, hu, right⟩ := r y
  obtain ⟨a, b⟩ := ok x y t u ht hu
  refine ⟨_, ht.pair hu, fun n => ?_⟩
  simp only [id_eq, run_pair, history_map]
  rw [ht.continue_from (le_max_left _ _), hu.continue_from (le_max_right _ _), a, b, left, right]

variable [Nonempty S] [Nonempty T]

/-- A shared release time can restrict which laws coexist. It cannot
induce a dependence of either *output* on the other *input*. -/
theorem delivers_pair_iff (H : S × T → S × T) :
    (F.pair G).Delivers id (m, k) H ↔
      ∃ f g, H = Prod.map f g ∧ F.Chooses m f ∧ G.Chooses k g ∧ F.Aligned G m k := by
  constructor
  case mpr =>
    rintro ⟨f, g, rfl, l, r, both⟩
    exact l.delivers_pair r both
  intro ok
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨b⟩ := ‹Nonempty T›
  have meet : F.Aligned G m k := by
    intro x y t u l r
    have eq := ok.at_release (l.pair r) 0
    rw [run_pair] at eq
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  have lx (x : S) : ∃ t, F.Release m x t := by
    obtain ⟨_, hit, _⟩ := ok (x, b)
    obtain ⟨t, _, l, _, _⟩ := hit.factors
    exact ⟨t, l⟩
  have ry (y : T) : ∃ u, G.Release k y u := by
    obtain ⟨_, hit, _⟩ := ok (a, y)
    obtain ⟨_, u, _, r, _⟩ := hit.factors
    exact ⟨u, r⟩
  choose t l using lx
  choose u r using ry
  have run (x y n) :
      (history (F.row (history F.step (m, x) (t x)).1) x n,
       history (G.row (history G.step (k, y) (u y)).1) y n) = history H (x, y) n := by
    obtain ⟨left, right⟩ := meet x y _ _ (l x) (r y)
    have eq := ok.at_release ((l x).pair (r y)) n
    simpa only [id_eq, run_pair, (l x).continue_from (le_max_left _ (u y)),
      (r y).continue_from (le_max_right (t x) _), left, right] using eq
  let f (x : S) := F.row (history F.step (m, x) (t x)).1 x
  let g (y : T) := G.row (history G.step (k, y) (u y)).1 y
  have factor : H = Prod.map f g := funext fun ⟨x, y⟩ => (run x y 1).symm
  refine ⟨f, g, factor, fun x => ⟨_, l x, fun n => ?_⟩, fun y => ⟨_, r y, fun n => ?_⟩, meet⟩
  · have eq := run x b n
    rw [factor, history_map] at eq
    exact congrArg Prod.fst eq
  · have eq := run a y n
    rw [factor, history_map] at eq
    exact congrArg Prod.snd eq

variable (F G) (left : Set M) (right : Set K)

/-- The relation of pairs that can be delivered from a common release. -/
def together (f : S → S) (g : T → T) : Prop :=
  ∃ m ∈ left, ∃ k ∈ right, F.Chooses m f ∧ G.Chooses k g ∧ F.Aligned G m k

theorem delivered_pair_iff (H : S × T → S × T) :
    H ∈ (F.pair G).delivered (left ×ˢ right) id ↔
      ∃ f g, H = Prod.map f g ∧ F.together G left right f g := by
  constructor
  · rintro ⟨⟨m, k⟩, ⟨hm, hk⟩, ok⟩
    obtain ⟨f, g, eq, h⟩ := (delivers_pair_iff _).mp ok
    exact ⟨f, g, eq, m, hm, k, hk, h⟩
  · rintro ⟨f, g, rfl, m, hm, k, hk, l, r, both⟩
    exact ⟨(m, k), ⟨hm, hk⟩, l.delivers_pair r both⟩

theorem together_iff (f : S → S) (g : T → T) :
    F.together G left right f g ↔
      Prod.map f g ∈ (F.pair G).delivered (left ×ˢ right) id := by
  rw [delivered_pair_iff]
  refine ⟨fun ok => ⟨_, _, rfl, ok⟩, ?_⟩
  rintro ⟨f', g', eq, ok⟩
  obtain ⟨a⟩ := ‹Nonempty S›
  obtain ⟨b⟩ := ‹Nonempty T›
  have l : f = f' := funext fun x => congrArg Prod.fst (congrFun eq (x, b))
  have r : g = g' := funext fun y => congrArg Prod.snd (congrFun eq (a, y))
  rwa [l, r]

/-- Every available pair must admit cross-combination with every other
available pair. It is enough to check this on the two local machines. -/
theorem released_pair_iff :
    ((F.pair G).released id (left ×ˢ right)).Split mix ↔
      ∀ f g h i, F.together G left right f g → F.together G left right h i →
        F.together G left right f i := by
  rw [released_split_iff]
  constructor
  · intro split f g h i fg hi
    obtain ⟨k, eq⟩ := split.merge ⟨_, (F.together_iff G left right f g).mp fg⟩
      ⟨_, (F.together_iff G left right h i).mp hi⟩
    have same : k.val = Prod.map f i := funext (eq ())
    exact (F.together_iff G left right f i).mpr (same ▸ k.property)
  · intro rectangle
    rw [ControlFamily.split_iff_mix]
    refine ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun p q => ?_⟩
    obtain ⟨f, g, l, fg⟩ := (F.delivered_pair_iff G left right _).mp p.property
    obtain ⟨h, i, r, hi⟩ := (F.delivered_pair_iff G left right _).mp q.property
    exact ⟨⟨_, (F.together_iff G left right f i).mp (rectangle _ _ _ _ fg hi)⟩,
      fun _ x y => by change Prod.map f i (mix x y) = mix (p.val x) (q.val y); rw [l, r]; rfl⟩

end Rati.Physics.Embedded.ClosedSystem
