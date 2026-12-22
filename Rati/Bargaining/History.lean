/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.Splitting

/-!
# Bargaining with a memory

`Splitting.lean` shows that a secure rule which ignores options everybody dislikes must sometimes
pay a party for splitting up. That rule sees only the present. Here it may also see who was
together when the others were met.

* `embedded_factory`: putting the choice to split inside the game does not help a rule without a
  memory. The splitter keeps the gain.
* `add_memory`: every sound rule can be given a memory. All its demands are still met, and splitting
  gains exactly nothing. No baseline is supplied from outside.
* `past_matters`: such a rule must treat identical presents differently.
* `meeting_order_matters`: a memory does not remove the reward for teaming up before the others are
  met.
-/

namespace Rati.Bargaining.Splitting

open Finset

variable {L : Type} {A : L → Type} {W : Type} [AddCommGroup W]

/-! ### Splitting as a move inside the game -/

/-- Party `k` flips a switch between two ways the rest of the bargain may go. -/
def switch {κ : Type} (weight : κ → W) (k : κ) (stay split : κ → ℝ) :
    Problem (fun _ : Unit => Bool) W κ where
  owner _ := k
  weight := weight
  util j x := if x () then split j else stay j

/-- Whoever holds the switch gets the better of the two for itself. -/
theorem switch_ge {C : AddSubmonoid W} {R : Rule (fun _ : Unit => Bool) W} (hsec : Secure C R)
    {κ : Type} [Fintype κ] {weight : κ → W} (hw : ∀ j, weight j ∈ C) (k : κ)
    (stay split : κ → ℝ) :
    max (stay k) (split k) ≤ R κ (switch weight k stay split) k := by
  refine max_le ?_ ?_
  · have := hsec κ (switch weight k stay split) hw k (fun _ => false) (stay k) fun x hx => by
      simp [switch, hx () rfl]
    simpa using this
  · have := hsec κ (switch weight k stay split) hw k (fun _ => true) (split k) fun x hx => by
      simp [switch, hx () rfl]
    simpa using this

/-- **Embedding is not enough.** Let the factory and a neighbour be one party that may first decide
whether to split, after which the rule is applied afresh. For a rule without a memory, one of the
two pairs gets at least `1/2` in this larger game. Without the option it gets `0`. -/
theorem embedded_factory {C : AddSubmonoid W} {R : Rule (fun _ : Unit => Bool) W}
    (w : Fin 3 → W) (hw : ∀ i, w i ∈ C) (hsec : Secure C R) (hharm : Harmony C R)
    (heff : EfficientAt C R (∑ i, w i)) :
    ∃ f : Fin 3 → Bool, (f = ![true, true, false] ∨ f = ![true, false, true]) ∧
      let P : Problem (fun _ : Unit => Bool) W (Fin 3) := factory w () true
      let stay := R _ (P.merge f)
      let split := fun k => ∑ i with f i = k, R _ P i
      stay true = 0 ∧ 1 / 2 ≤ R _ (switch (P.merge f).weight true stay split) true := by
  classical
  let P : Problem (fun _ : Unit => Bool) W (Fin 3) := factory w () true
  have hmv : ∀ f : Fin 3 → Bool, (P.merge f).Valid C := fun f k => by
    change ∑ i with f i = k, w i ∈ C
    exact C.sum_mem fun i _ => hw i
  have h0 : 1 ≤ R _ P 0 := by
    have := hsec _ P hw 0 (fun _ => true) 1 fun x hx => by simp [P, factory, hx () rfl]
    simpa using this
  have htot : 0 ≤ ∑ i, R _ P i :=
    (heff _ P hw rfl).2 ⟨fun _ => false, by simp [P, factory, Fin.sum_univ_three]⟩
  have clean : ∀ f : Fin 3 → Bool, f = ![true, true, false] ∨ f = ![true, false, true] →
      R _ (P.merge f) true = 0 := fun f hf => by
    rw [hharm _ (P.merge f) (hmv f) (fun _ => false) (fun k x => by
      rcases hf with rfl | rfl <;> cases k <;> by_cases h : x () = true <;>
        simp [Problem.merge, P, factory, sum_filter, Fin.sum_univ_three, h]) true]
    rcases hf with rfl | rfl <;>
      simp [Problem.merge, P, factory, sum_filter, Fin.sum_univ_three]
  have key : ∀ f : Fin 3 → Bool, 1 / 2 ≤ ∑ i with f i = true, R _ P i →
      1 / 2 ≤ R _ (switch (P.merge f).weight true (R _ (P.merge f))
        (fun k => ∑ i with f i = k, R _ P i)) true := fun f hf =>
    hf.trans ((le_max_right _ _).trans (switch_ge hsec (hmv f) true _ _))
  rw [Fin.sum_univ_three] at htot
  by_cases h : 1 / 2 ≤ R _ P 0 + R _ P 1
  · refine ⟨_, Or.inl rfl, clean _ (Or.inl rfl), key _ ?_⟩
    simpa [sum_filter, Fin.sum_univ_three] using h
  · refine ⟨_, Or.inr rfl, clean _ (Or.inr rfl), key _ ?_⟩
    have : 1 / 2 ≤ R _ P 0 + R _ P 2 := by linarith
    simpa [sum_filter, Fin.sum_univ_three] using this

/-! ### What the world lets a party secure -/

section Floor

variable [Fintype (∀ l, A l)] [Nonempty (∀ l, A l)]

open Classical in
/-- Outcomes in which party `i` sets its levers as in `a`. -/
noncomputable def agree {ι : Type} (P : Problem A W ι) (i : ι) (a : ∀ l, A l) :
    Finset (∀ l, A l) := univ.filter fun x => ∀ l, P.owner l = i → x l = a l

theorem agree_nonempty {ι : Type} (P : Problem A W ι) (i : ι) (a : ∀ l, A l) :
    (agree P i a).Nonempty := ⟨a, by simp [agree]⟩

/-- The most that party `i` can make sure of with its own levers. -/
noncomputable def floor {ι : Type} (P : Problem A W ι) (i : ι) : ℝ :=
  univ.sup' univ_nonempty fun a => (agree P i a).inf' (agree_nonempty P i a) (P.util i)

/-- The best that could happen to party `i`. -/
noncomputable def top {ι : Type} (P : Problem A W ι) (i : ι) : ℝ :=
  univ.sup' univ_nonempty (P.util i)

theorem le_floor {ι : Type} {P : Problem A W ι} {i : ι} {a : ∀ l, A l} {c : ℝ}
    (h : ∀ x : ∀ l, A l, (∀ l, P.owner l = i → x l = a l) → c ≤ P.util i x) : c ≤ floor P i :=
  (le_inf' _ _ fun x hx => h x (by simpa [agree] using hx)).trans
    (le_sup' (fun a => (agree P i a).inf' (agree_nonempty P i a) (P.util i)) (mem_univ a))

theorem exists_floor {ι : Type} (P : Problem A W ι) (i : ι) :
    ∃ a : ∀ l, A l, ∀ x : ∀ l, A l, (∀ l, P.owner l = i → x l = a l) → floor P i ≤ P.util i x := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := ∀ l, A l))
    fun a => (agree P i a).inf' (agree_nonempty P i a) (P.util i)
  refine ⟨a, fun x hx => ?_⟩
  rw [floor, ha]
  exact inf'_le _ (by simpa [agree] using hx)

theorem util_le_top {ι : Type} (P : Problem A W ι) (i : ι) (x : ∀ l, A l) :
    P.util i x ≤ top P i := le_sup' (P.util i) (mem_univ x)

theorem floor_le_top {ι : Type} (P : Problem A W ι) (i : ι) : floor P i ≤ top P i := by
  obtain ⟨a, ha⟩ := exists_floor P i
  exact (ha a fun _ _ => rfl).trans (util_le_top P i a)

/-- A team can secure at least what its members can secure separately. -/
theorem sum_floor_le_merge {ι κ : Type} [Fintype ι] [DecidableEq κ] (P : Problem A W ι)
    (f : ι → κ) (k : κ) : ∑ i with f i = k, floor P i ≤ floor (P.merge f) k := by
  choose a ha using exists_floor P
  refine le_floor (a := fun l => a (P.owner l) l) fun x hx => ?_
  refine sum_le_sum fun i hi => ha i x fun l hl => ?_
  have hk : f (P.owner l) = k := by rw [hl]; exact (mem_filter.mp hi).2
  rw [hx l hk, hl]

theorem sum_floor_le_best {ι : Type} [Fintype ι] (P : Problem A W ι) :
    ∑ i, floor P i ≤ best fun x => ∑ i, P.util i x := by
  choose a ha using exists_floor P
  refine (sum_le_sum fun i _ => ha i (fun l => a (P.owner l) l) fun l hl => by rw [hl]).trans ?_
  exact le_sup' (fun x => ∑ i, P.util i x) (mem_univ _)

theorem best_le_sum_top {ι : Type} [Fintype ι] (P : Problem A W ι) :
    (best fun x => ∑ i, P.util i x) ≤ ∑ i, top P i :=
  sup'_le _ _ fun x _ => sum_le_sum fun i _ => util_le_top P i x

end Floor

/-! ### Moving from a floor towards an aim -/

/-- Divide `t` in the group `s`: start from the floors `v` and move everybody the same fraction of
the way to their aims `a`. If all aims are met at the floor, divide the rest equally. -/
noncomputable def divide {ι : Type} (s : Finset ι) (v a : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  if ∑ j ∈ s, (a j - v j) = 0 then v i + (t - ∑ j ∈ s, v j) / s.card
  else v i + (a i - v i) * ((t - ∑ j ∈ s, v j) / ∑ j ∈ s, (a j - v j))

section Divide

variable {ι : Type} {s : Finset ι} {v a : ι → ℝ} {t : ℝ}

theorem sum_divide (hs : s.Nonempty) : ∑ i ∈ s, divide s v a t i = t := by
  unfold divide
  split_ifs with h
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.card_ne_zero)]
    ring
  · rw [sum_add_distrib, ← sum_mul, mul_div_cancel₀ _ h]
    ring

theorem le_divide (hva : ∀ i, v i ≤ a i) (ht : ∑ j ∈ s, v j ≤ t) (i : ι) :
    v i ≤ divide s v a t i := by
  have h1 : 0 ≤ t - ∑ j ∈ s, v j := sub_nonneg.mpr ht
  unfold divide
  split_ifs with h
  · exact le_add_of_nonneg_right (by positivity)
  · have h2 : 0 ≤ ∑ j ∈ s, (a j - v j) := sum_nonneg fun j _ => sub_nonneg.mpr (hva j)
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hva i)) (div_nonneg h1 h2))

/-- If all aims can be met together, they are. -/
theorem divide_eq (hva : ∀ i, v i ≤ a i) (ht : t = ∑ j ∈ s, a j) {i : ι} (hi : i ∈ s) :
    divide s v a t i = a i := by
  have h0 : t - ∑ j ∈ s, v j = ∑ j ∈ s, (a j - v j) := by rw [ht, sum_sub_distrib]
  unfold divide
  split_ifs with h
  · have := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hva j)).mp h i hi
    rw [h0, h]
    simp
    linarith
  · rw [h0, div_self h]
    ring

end Divide

/-! ### A rule with a memory -/

section Memory

variable [Fintype (∀ l, A l)] [Nonempty (∀ l, A l)]

open Classical in
/-- Move everybody the same fraction of the way from what they can secure to the best that could
happen to them. For payable utility this is the Kalai–Smorodinsky idea, with security as the point
of disagreement. -/
noncomputable def evenRule : Rule A W := fun ι P i =>
  if h : Nonempty (Fintype ι) then
    letI := h.some
    divide univ (floor P) (top P) (best fun x => ∑ j, P.util j x) i
  else 0

theorem evenRule_apply {ι : Type} [Fintype ι] (P : Problem A W ι) (i : ι) :
    evenRule ι P i = divide univ (floor P) (top P) (best fun x => ∑ j, P.util j x) i := by
  have h : Nonempty (Fintype ι) := ⟨inferInstance⟩
  rw [evenRule, dite_eq_left h]
  congr!

theorem sum_evenRule {ι : Type} [Fintype ι] [Nonempty ι] (P : Problem A W ι) :
    ∑ i, evenRule ι P i = best fun x => ∑ i, P.util i x := by
  simp only [evenRule_apply]
  exact sum_divide univ_nonempty

theorem floor_le_evenRule {ι : Type} [Fintype ι] (P : Problem A W ι) (i : ι) :
    floor P i ≤ evenRule ι P i := by
  rw [evenRule_apply]
  exact le_divide (floor_le_top P) (sum_floor_le_best P) i

theorem evenRule_harmony {ι : Type} [Fintype ι] (P : Problem A W ι) (x₀ : ∀ l, A l)
    (h : ∀ i x, P.util i x ≤ P.util i x₀) (i : ι) : evenRule ι P i = P.util i x₀ := by
  have ht : ∀ j, top P j = P.util j x₀ := fun j =>
    le_antisymm (sup'_le _ _ fun x _ => h j x) (util_le_top P j x₀)
  rw [evenRule_apply, divide_eq (floor_le_top P) ?_ (mem_univ i), ht]
  simp only [ht]
  exact le_antisymm (sup'_le _ _ fun x _ => sum_le_sum fun j _ => h j x)
    (le_sup' (fun x => ∑ j, P.util j x) (mem_univ x₀))

omit [Fintype (∀ l, A l)] [Nonempty (∀ l, A l)] in
theorem merge_id {κ : Type} [Fintype κ] [DecidableEq κ] (P : Problem A W κ) :
    P.merge id = P := by
  ext <;> simp [Problem.merge, filter_eq']

/-- A rule with a memory also sees which present parties were together when the others were met. -/
abbrev MemoryRule (A : L → Type) (W : Type) :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq κ], Problem A W ι → (ι → κ) → ι → ℝ

/-- The demands on a rule without a memory: it wastes nothing, gives everybody what they can secure
alone, and never pays for options everybody dislikes. -/
structure Sound (R : Rule A W) : Prop where
  sum : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (P : Problem A W ι),
    ∑ i, R ι P i = best fun x => ∑ i, P.util i x
  floor : ∀ (ι : Type) [Fintype ι] (P : Problem A W ι) i, floor P i ≤ R ι P i
  harmony : ∀ (ι : Type) [Fintype ι] (P : Problem A W ι) (x₀ : ∀ l, A l),
    (∀ i x, P.util i x ≤ P.util i x₀) → ∀ i, R ι P i = P.util i x₀

/-- Such rules exist. -/
theorem evenRule_sound : Sound (evenRule : Rule A W) where
  sum _ _ _ P := sum_evenRule P
  floor _ _ P i := floor_le_evenRule P i
  harmony _ _ P x₀ h i := evenRule_harmony P x₀ h i

/-- Give the rule `R` a memory. Bargain by `R` between the groups that met, then divide each group's
part inside it. Each person starts from what they can secure and aims for what `R` without a memory
would give them. -/
noncomputable def remember (R : Rule A W) : MemoryRule A W := fun ι κ _ _ P f i =>
  divide (univ.filter fun j => f j = f i) (floor P) (R ι P) (R κ (P.merge f) (f i)) i

/-- What a group gets depends only on the parties that met. -/
theorem sum_remember (R : Rule A W) {ι κ : Type} [Fintype ι] [DecidableEq κ] (P : Problem A W ι)
    (f : ι → κ) (hf : Function.Surjective f) (k : κ) :
    ∑ i with f i = k, remember R ι κ P f i = R κ (P.merge f) k := by
  obtain ⟨i₀, hi₀⟩ := hf k
  rw [← sum_divide (s := univ.filter fun i => f i = k) (v := floor P) (a := R ι P)
    (t := R κ (P.merge f) k) ⟨i₀, by simp [hi₀]⟩]
  refine sum_congr rfl fun i hi => ?_
  have : f i = k := (mem_filter.mp hi).2
  simp only [remember, this]

/-- **A memory can be added to any sound rule.** If nobody has split since the meeting, nothing
changes. Otherwise the new rule still wastes nothing, still gives every present party what it can
secure alone, and still never pays for options everybody dislikes. And a party that has split gets,
all parts together, exactly what it would have got as one. -/
theorem add_memory {R : Rule A W} (hR : Sound R) (ι κ : Type) [Fintype ι] [Fintype κ] [Nonempty ι]
    [DecidableEq κ] (P : Problem A W ι) (f : ι → κ) (hf : Function.Surjective f) :
    (∀ (Q : Problem A W κ) k, remember R κ κ Q id k = R κ Q k) ∧
    (∑ i, remember R ι κ P f i = best fun x => ∑ i, P.util i x) ∧
    (∀ i, floor P i ≤ remember R ι κ P f i) ∧
    (∀ x₀, (∀ i x, P.util i x ≤ P.util i x₀) → ∀ i, remember R ι κ P f i = P.util i x₀) ∧
    (∀ k, ∑ i with f i = k, remember R ι κ P f i = R κ (P.merge f) k) := by
  have hne : Nonempty κ := ‹Nonempty ι›.map f
  have hsum := sum_remember R P f hf
  refine ⟨fun Q k => ?_, ?_, fun i => ?_, fun x₀ h i => ?_, hsum⟩
  · have := sum_remember R Q id Function.surjective_id k
    rw [merge_id] at this
    simpa [filter_eq'] using this
  · rw [← sum_fiberwise univ f, sum_congr rfl fun k _ => hsum k, hR.sum]
    congr 1
    funext x
    exact sum_fiberwise univ f fun i => P.util i x
  · refine le_divide (hR.floor ι P) ?_ i
    exact (sum_floor_le_merge P f (f i)).trans (hR.floor _ _ _)
  · have he := hR.harmony ι P x₀ h
    rw [← he i]
    refine divide_eq (hR.floor ι P) ?_ (by simp)
    rw [hR.harmony κ (P.merge f) x₀ (fun k x => sum_le_sum fun j _ => h j x)]
    exact sum_congr rfl fun j _ => (he j).symm

/-- **The present alone is not enough.** A rule with a memory that meets these demands must treat
one and the same present differently, depending on who was one party before. -/
theorem past_matters [DecidableEq L] {H : MemoryRule A W} (x₀ : ∀ l, A l) (l : L) {a b : A l}
    (hab : a ≠ b) (w : Fin 3 → W)
    (heff : ∀ f : Fin 3 → Bool,
      ∑ i, H _ _ (factory w l a) f i = best fun x => ∑ i, (factory w l a).util i x)
    (hfloor : ∀ (f : Fin 3 → Bool) i, floor (factory w l a) i ≤ H _ _ (factory w l a) f i)
    (hharm : ∀ (P : Problem A W Bool) (y : ∀ l, A l), (∀ k x, P.util k x ≤ P.util k y) →
      ∀ k, H _ _ P id k = P.util k y)
    (hsplit : ∀ (f : Fin 3 → Bool) k,
      ∑ i with f i = k, H _ _ (factory w l a) f i = H _ _ ((factory w l a).merge f) id k) :
    H _ _ (factory w l a) ![true, true, false] ≠ H _ _ (factory w l a) ![true, false, true] := by
  classical
  intro hsame
  have h0 : 1 ≤ H _ _ (factory w l a) ![true, true, false] 0 := by
    refine le_trans (le_floor (a := Function.update x₀ l a) fun x hx => ?_) (hfloor _ 0)
    have : x l = a := by simpa using hx l rfl
    simp [factory, this]
  have htot : 0 ≤ ∑ i, H _ _ (factory w l a) ![true, true, false] i := by
    rw [heff]
    refine le_trans (le_of_eq ?_) (le_sup' (fun x => ∑ i, (factory w l a).util i x)
      (mem_univ (Function.update x₀ l b)))
    simp [factory, Fin.sum_univ_three, hab.symm]
  have clean : ∀ f : Fin 3 → Bool, f = ![true, true, false] ∨ f = ![true, false, true] →
      ∑ i with f i = true, H _ _ (factory w l a) f i = 0 := fun f hf => by
    rw [hsplit, hharm _ (Function.update x₀ l b) (fun k x => by
      rcases hf with rfl | rfl <;> cases k <;> by_cases h : x l = a <;>
        simp [Problem.merge, factory, sum_filter, Fin.sum_univ_three, h, hab.symm])]
    rcases hf with rfl | rfl <;>
      simp [Problem.merge, factory, sum_filter, Fin.sum_univ_three, hab.symm]
  have c1 := clean _ (Or.inl rfl)
  have c2 := clean _ (Or.inr rfl)
  rw [← hsame] at c2
  simp [sum_filter, Fin.sum_univ_three] at c1 c2 htot
  linarith

end Memory

/-! ### What a memory cannot remove -/

section Meeting

variable [DecidableEq L]

/-- **Who met first matters.** Three people, one cake. Suppose a rule with a memory wastes nothing
and gives each group that was together before the meeting what it can secure as a group. Then it
cannot give everybody the same whoever was together first. -/
theorem meeting_order_matters {H : MemoryRule A W} (x₀ : ∀ l, A l) (l : L) {a b : A l}
    (hab : a ≠ b) (w : Fin 3 → W)
    (heff : ∀ f : Fin 3 → Bool, ∑ i, H _ _ (cake w l a) f i ≤ 1)
    (hsec : ∀ (f : Fin 3 → Bool) (k : Bool) (c : ℝ) (y : ∀ l, A l),
      (∀ x : ∀ l, A l, (∀ l', ((cake w l a).merge f).owner l' = k → x l' = y l') →
        c ≤ ((cake w l a).merge f).util k x) → c ≤ ∑ i with f i = k, H _ _ (cake w l a) f i) :
    ∃ f g : Fin 3 → Bool, H _ _ (cake w l a) f ≠ H _ _ (cake w l a) g := by
  classical
  by_contra hcon
  push Not at hcon
  have h01 := hsec ![true, true, false] true 1 (Function.update x₀ l a) fun x hx => by
    have : x l = a := by simpa using hx l (by simp [Problem.merge, cake])
    simp [Problem.merge, cake, sum_filter, Fin.sum_univ_three, this]
  have h02 := hsec ![true, false, true] true 1 (Function.update x₀ l b) fun x hx => by
    have : x l = b := by simpa using hx l (by simp [Problem.merge, cake])
    simp [Problem.merge, cake, sum_filter, Fin.sum_univ_three, this, hab.symm]
  have h12 := hsec ![false, true, true] true 1 x₀ fun x _ => by
    by_cases h : x l = a <;> simp [Problem.merge, cake, sum_filter, Fin.sum_univ_three, h]
  have ht := heff ![true, true, false]
  rw [hcon ![true, false, true] ![true, true, false]] at h02
  rw [hcon ![false, true, true] ![true, true, false]] at h12
  simp [sum_filter, Fin.sum_univ_three] at h01 h02 h12 ht
  linarith

end Meeting

end Rati.Bargaining.Splitting
