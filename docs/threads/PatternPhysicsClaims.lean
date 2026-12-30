import Rati.Physics.EditFactors
import Rati.Physics.ControlFactors
import Rati.Physics.DecisionMemory
import Rati.Physics.Trace
import Rati.Physics.ControlMarkProduct

/-!
# Checks behind the pattern physics audit

This file is not part of the library. It tests three claims made in
`docs/threads/PATTERN_PHYSICS_AUDIT.md`. Run it from the root with
`lake build Rati.Physics` and then `lake env lean docs/threads/PatternPhysicsClaims.lean`.
-/
namespace Audit

/-! ## 1. One response for all the cases you cannot tell apart -/
theorem pool {E V D : Type*} (view : E → V) (good : E → D → Prop) :
    (∃ read : V → D, ∀ e, good e (read (view e))) ↔
      ∀ v, ∃ d, ∀ e, view e = v → good e d := by
  constructor
  · rintro ⟨r, h⟩ v; exact ⟨r v, fun e he => he ▸ h e⟩
  · intro h; choose r hr using h; exact ⟨r, fun e => hr _ e rfl⟩

open Rati.Physics in
/-- The decision memory criterion is `pool`, for the view (stored message, query, observation). -/
theorem works_iff_cells {Q E O A M : Type} (T : DecisionTask Q E O A) (store : E → M) :
    T.Works store ↔ ∀ m q o, ∃ a, ∀ e, store e = m → T.see.run q e = o → T.accepts q e a := by
  have := pool (fun p : Q × E => (store p.2, p.1, T.see.run p.1 p.2)) (fun p a => T.accepts p.1 p.2 a)
  constructor
  · rintro ⟨r, h⟩ m q o
    obtain ⟨a, ha⟩ := this.mp ⟨fun v => r v.1 v.2.1 v.2.2, fun p => h p.1 p.2⟩ (m, q, o)
    exact ⟨a, fun e hm ho => ha (q, e) (by simp [hm, ho])⟩
  · intro h
    obtain ⟨r, hr⟩ := this.mpr fun v => by
      obtain ⟨a, ha⟩ := h v.1 v.2.1 v.2.2
      exact ⟨a, by rintro p rfl; exact ha _ rfl rfl⟩
    exact ⟨fun m q o => r (m, q, o), fun q e => hr (q, e)⟩

open Rati.Physics in
/-- So is the criterion for reading a noisy trace, for the view (stored message, record). -/
theorem supports_iff {A O E M D : Type} (T : Trace A O) (write : E → A) (store : E → M)
    (good : E → D → Prop) :
    T.Supports write store good ↔
      ∀ m o, ∃ d, ∀ e, store e = m → T.possible (write e) o → good e d := by
  have := pool (fun p : {p : E × O // T.possible (write p.1) p.2} => (store p.1.1, p.1.2))
    (fun p d => good p.1.1 d)
  constructor
  · rintro ⟨r, h⟩ m o
    obtain ⟨d, hd⟩ := this.mp ⟨fun v => r v.1 v.2, fun p => h _ _ p.2⟩ (m, o)
    exact ⟨d, fun e hm ho => hd ⟨(e, o), ho⟩ (by simp [hm])⟩
  · intro h
    obtain ⟨r, hr⟩ := this.mpr fun v => by
      obtain ⟨d, hd⟩ := h v.1 v.2
      exact ⟨d, by rintro p rfl; exact hd _ rfl p.2⟩
    exact ⟨fun m o => r (m, o), fun e o ho => hr ⟨(e, o), ho⟩⟩

/-! ## 2. One classification of cuts, for menus and for words -/
theorem classified {I : Type*} (C : Set (Set I)) (top : Set.univ ∈ C)
    (compl : ∀ A ∈ C, Aᶜ ∈ C) (inter : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C)
    (closed : ∀ A, (∀ s : Finset I, ∃ B ∈ C, ∀ i ∈ s, i ∈ A ↔ i ∈ B) → A ∈ C) (A : Set I) :
    A ∈ C ↔ ∀ i j, (∀ B ∈ C, i ∈ B ↔ j ∈ B) → i ∈ A → j ∈ A := by
  classical
  refine ⟨fun h i j e hi => (e A h).mp hi, fun h => closed A fun s => ?_⟩
  have union : ∀ A ∈ C, ∀ B ∈ C, A ∪ B ∈ C := fun A a B b => by
    simpa using compl _ (inter _ (compl _ a) _ (compl _ b))
  -- separate one member from finitely many outsiders
  have one (i : I) (hi : i ∈ A) (t : Finset I) :
      ∃ B ∈ C, i ∈ B ∧ ∀ j ∈ t, j ∉ A → j ∉ B := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_, top, trivial, by simp⟩
    | @insert j t _ ih =>
      obtain ⟨B, b, ib, rest⟩ := ih
      by_cases hj : j ∈ A
      · exact ⟨B, b, ib, fun k hk ka => (Finset.mem_insert.mp hk).elim
          (fun e => absurd (e ▸ hj) ka) (fun m => rest k m ka)⟩
      · obtain ⟨D, d, id, jd⟩ : ∃ D ∈ C, i ∈ D ∧ j ∉ D := by
          by_contra! no
          exact hj (h i j (fun D d => ⟨no D d, fun jd => by
            by_contra id; exact no _ (compl D d) id jd⟩) hi)
        exact ⟨_, inter B b D d, ⟨ib, id⟩, fun k hk ka => (Finset.mem_insert.mp hk).elim
          (fun e kb => jd (e ▸ kb.2)) (fun m kb => rest k m ka kb.1)⟩
  have all (t : Finset I) : ∃ B ∈ C, (∀ i ∈ t, i ∈ A → i ∈ B) ∧ ∀ j ∈ s, j ∉ A → j ∉ B := by
    induction t using Finset.induction_on with
    | empty => exact ⟨∅, by simpa using compl _ top, by simp, by simp⟩
    | @insert i t _ ih =>
      obtain ⟨B, b, ins, out⟩ := ih
      by_cases hi : i ∈ A
      · obtain ⟨D, d, id, od⟩ := one i hi s
        exact ⟨_, union B b D d, fun k hk ka => (Finset.mem_insert.mp hk).elim
          (fun e => .inr (e ▸ id)) (fun m => .inl (ins k m ka)),
          fun j hj ja => fun m => m.elim (out j hj ja) (od j hj ja)⟩
      · exact ⟨B, b, fun k hk ka => (Finset.mem_insert.mp hk).elim
          (fun e => absurd (e ▸ ka) hi) (fun m => ins k m ka), out⟩
  obtain ⟨B, b, ins, out⟩ := all s
  exact ⟨B, b, fun i hi => ⟨ins i hi, fun ib => by_contra fun ia => out i hi ia ib⟩⟩

open Rati.Physics in
/-- Menus: finite character is exactly what makes cuts closed. -/
theorem menu_cuts {I : Type} {V : I → Type} {R : Set ((i : I) → V i)}
    (fin : ControlFactors.FiniteCharacter R) (A : Set I) :
    ControlFactors.Cut R A ↔
      ∀ i j, (∀ B, ControlFactors.Cut R B → (i ∈ B ↔ j ∈ B)) → i ∈ A → j ∈ A := by
  classical
  refine classified {B | ControlFactors.Cut R B} ?_ (fun _ h => h.compl) ?_ ?_ A
  · intro x hx y _
    have : ControlFactors.splice Set.univ x y = x := by funext i; simp
    rwa [this]
  · intro A a B b x hx y hy
    have : ControlFactors.splice (A ∩ B) x y =
        ControlFactors.splice A (ControlFactors.splice B x y) y := by
      funext i; by_cases p : i ∈ A <;> by_cases q : i ∈ B <;> simp [ControlFactors.splice, p, q]
    rw [this]; exact a _ (b x hx y hy) y hy
  · intro A lim x hx y hy
    by_contra bad
    obtain ⟨U, -, no⟩ := fin _ _ (mt ControlFactors.fits_univ.mp bad)
    obtain ⟨B, b, same⟩ := lim U
    exact no ⟨_, b x hx y hy, fun i hi => by
      simp only [ControlFactors.splice, same i (Finset.mem_coe.mp hi)]⟩

open Rati.Physics in
/-- Words: finiteness of each word makes cuts closed. -/
theorem word_cuts {I X : Type} (run : List I → X) (A : Set I) :
    EditFactors.Cut run A ↔
      ∀ i j, (∀ B, EditFactors.Cut run B → (i ∈ B ↔ j ∈ B)) → i ∈ A → j ∈ A := by
  classical
  refine classified {B | EditFactors.Cut run B} (EditFactors.cut_univ run)
    (fun _ h => h.compl) (fun _ a _ b => a.inter b) ?_ A
  intro A lim u v
  obtain ⟨B, b, same⟩ := lim (u ++ v).toFinset
  have ag (w : List I) (sub : ∀ i ∈ w, i ∈ u ++ v) :
      EditFactors.keep A w = EditFactors.keep B w ∧
      EditFactors.keep Aᶜ w = EditFactors.keep Bᶜ w := by
    have e i (hi : i ∈ w) := same i (List.mem_toFinset.mpr (sub i hi))
    exact ⟨EditFactors.keep_congr e, EditFactors.keep_congr fun i hi => not_congr (e i hi)⟩
  obtain ⟨p, q⟩ := ag u fun i h => List.mem_append_left _ h
  obtain ⟨p', q'⟩ := ag v fun i h => List.mem_append_right _ h
  rw [p, q, p', q']; exact b u v

/-! ## 3. Splits of a state with no named coordinates -/
/-- `d x y` has the first part of `x` and the second of `y`. Every available change acts on the
parts separately, and any two can be combined. -/
structure Split {S : Type*} (M : Set (S → S)) (d : S → S → S) : Prop where
  diag : ∀ x, d x x = x
  rect : ∀ x y z w, d (d x y) (d z w) = d x w
  keeps : ∀ f ∈ M, ∀ x y, f (d x y) = d (f x) (f y)
  mix : ∀ f ∈ M, ∀ g ∈ M, (fun s => d (f s) (g s)) ∈ M

/-- **Being able to erase one part makes the parts canonical.** `e` cuts the state into two parts,
and for any two states some available change merges them and can be done to either part alone.
Then `e` is compatible with every operation `d` that all available changes respect. Nothing is
assumed about combining other changes, and `d` need not be a split. -/
theorem interchange_of_erasing {S : Type*} {M : Set (S → S)} {d e : S → S → S}
    (keeps : ∀ f ∈ M, ∀ x y, f (d x y) = d (f x) (f y))
    (diag : ∀ x, e x x = x) (rect : ∀ x y z w, e (e x y) (e z w) = e x w)
    (erase : ∀ a a' b b', ∃ h : S → S, h a = h a' ∧ h b = h b' ∧
      (fun s => e s (h s)) ∈ M ∧ (fun s => e (h s) s) ∈ M)
    (x y z w : S) : d (e x y) (e z w) = e (d x z) (d y w) := by
  have eL (a b c) : e (e a b) c = e a c := by
    have := rect a b c c; rwa [diag] at this
  have eR (a b c) : e a (e b c) = e a c := by
    have := rect a a b c; rwa [diag] at this
  -- changing only the second parts of the inputs changes only the second part of `d`
  have left (a a' b b' t) (p : ∀ c, e a c = e a' c) (q : ∀ c, e b c = e b' c) :
      e (d a b) t = e (d a' b') t := by
    obtain ⟨h, ha, hb, k, -⟩ := erase a a' b b'
    have k1 := keeps _ k a b; have k2 := keeps _ k a' b'
    rw [← eL (d a b) (h (d a b)) t, k1, ha, hb, p, q, ← k2, eL]
  have right (a a' b b' t) (p : ∀ c, e c a = e c a') (q : ∀ c, e c b = e c b') :
      e t (d a b) = e t (d a' b') := by
    obtain ⟨h, ha, hb, -, k⟩ := erase a a' b b'
    have k1 := keeps _ k a b; have k2 := keeps _ k a' b'
    rw [← eR t (h (d a b)) (d a b), k1, ha, hb, p, q, ← k2, eR]
  rw [← diag (d (e x y) (e z w)),
    left _ x _ z _ (eL x y) (eL z w), right _ y _ w _ (fun c => eR c x y) (fun c => eR c z w)]

/-- The special case for two splits with full independent control. No sensors, plants, clocks or
finiteness. -/
theorem interchange_of_merging {S : Type*} {M : Set (S → S)} {d e : S → S → S}
    (hd : Split M d) (he : Split M e) (one : id ∈ M)
    (comp : ∀ f ∈ M, ∀ g ∈ M, g ∘ f ∈ M) (merge : ∀ x y, ∃ f ∈ M, f x = f y)
    (x y z w : S) : d (e x y) (e z w) = e (d x z) (d y w) := by
  refine interchange_of_erasing hd.keeps he.diag he.rect (fun a a' b b' => ?_) x y z w
  obtain ⟨f, hf, p⟩ := merge a a'
  obtain ⟨g, hg, q⟩ := merge (f b) (f b')
  have m := comp f hf g hg
  exact ⟨g ∘ f, congrArg g p, q, he.mix id one _ m, he.mix _ m id one⟩

open Rati.Physics in
/-- The strongest guarantees always have compatible splits: any one of them can be written over
all the others, so any two can be merged. -/
theorem marks_compatible {X A : Type} [Finite X] (E : EditAction X A) :
    E.onMarks.actions.Compatible := by
  intro d hd e he
  let M := Set.range E.onMarks.execute
  have conv {c} (h : E.onMarks.actions.Split c) : Split M c :=
    ⟨h.diag, h.rect, by rintro _ ⟨w, rfl⟩ x y; exact h.preserve w () x y, by
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      obtain ⟨k, hk⟩ := h.merge u v
      exact ⟨k, funext fun s => hk () s⟩⟩
  refine interchange_of_merging (conv hd) (conv he) ⟨[], rfl⟩ ?_ fun x y => ?_
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨u ++ v, funext fun s => by simp [EditAction.execute]⟩
  · obtain ⟨w, hw⟩ := E.write_mark x
    exact ⟨_, ⟨w, rfl⟩, (hw x).trans (hw y).symm⟩

/-- Reversible worlds can fail: two bits that can only be flipped. -/
theorem flips_fail : ∃ (M : Set (Bool × Bool → Bool × Bool)) (d e : _ → _ → Bool × Bool),
    Split M d ∧ Split M e ∧ id ∈ M ∧ (∀ f ∈ M, ∀ g ∈ M, g ∘ f ∈ M) ∧
      ¬ ∀ x y z w, d (e x y) (e z w) = e (d x z) (d y w) := by
  refine ⟨Set.range fun (t : Bool × Bool) s => (s.1 ^^ t.1, s.2 ^^ t.2),
    fun x y => (x.1, y.2), fun x y => (x.1, x.1 ^^ (y.1 ^^ y.2)), ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨(false, false), by funext s; simp⟩, ?_, by decide⟩
  · decide
  · decide
  · rintro _ ⟨t, rfl⟩ x y; rfl
  · rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩; exact ⟨(t.1, u.2), rfl⟩
  · decide
  · decide
  · rintro _ ⟨t, rfl⟩; revert t; decide
  · rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
    exact ⟨(t.1, t.1 ^^ (u.1 ^^ u.2)), by revert t u; decide⟩
  · rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
    exact ⟨(t.1 ^^ u.1, t.2 ^^ u.2), by revert t u; decide⟩

end Audit
