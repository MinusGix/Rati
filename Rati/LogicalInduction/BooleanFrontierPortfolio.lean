/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Market

/-!
# Separating payoff profiles with finite portfolios

A profile is the vector of all claim payoffs in one world. The shares of a
portfolio give a linear function on profiles. A cash offset makes it affine.
Suppose the product of any two claim payoffs can be replicated this way.
Then finite portfolios can replicate arbitrary polynomials in finitely many
coordinates. For Boolean claims it suffices to have conjunction.

Even for graded claims, if each coordinate is bounded, every finite sample
of distinct profiles admits nonnegative affine payoffs with one unit peak
per sample point, sharing a single unit cap *everywhere*. The cap outside
the sample is essential. All the payoffs below are on the original claims.
-/

namespace Rati.LogicalInduction.BooleanFrontier

variable {Φ R : Type*} [Field R]

/-- Cash and finitely supported shares. -/
abbrev Gamble (Φ R : Type*) [Field R] := R × Portfolio Φ R

/-- The same expression values a gamble under a profile or under a quote. -/
def value (g : Gamble Φ R) (v : Φ → R) : R :=
  g.1 + g.2.sum (fun φ q => q * v φ)

theorem value_sub_value {World : Type*} (eval : World → Φ → R) (g : Gamble Φ R)
    (p : Φ → R) (w : World) :
    value g (eval w) - value g p =
      portfolioProfit (fun _ => p) eval g.2 w 0 := by
  rw [portfolioProfit_eq_sub]
  simp [value]

@[simp] theorem value_cash (c : R) (v : Φ → R) : value (c, 0) v = c := by
  simp [value]

theorem value_add (a b : Gamble Φ R) (v : Φ → R) :
    value (a + b) v = value a v + value b v := by
  simp only [value, Prod.fst_add, Prod.snd_add]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  ring

theorem value_scale (c : R) (a : Gamble Φ R) (v : Φ → R) :
    value (c • a) v = c * value a v := by
  change c * a.1 + (c • a.2).sum (fun φ q => q * v φ) = _
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp only [value, Finsupp.sum, mul_add, Finset.mul_sum, smul_eq_mul, mul_assoc]

theorem value_sum {ι : Type*} (t : Finset ι) (a : ι → Gamble Φ R) (v : Φ → R) :
    value (∑ i ∈ t, a i) v = ∑ i ∈ t, value (a i) v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [value]
  | @insert i t hi ih => rw [Finset.sum_insert hi, value_add, ih, Finset.sum_insert hi]

/-- On a set of profiles, a function is replicable by a single gamble. -/
def Replicates (s : Set (Φ → R)) (f : (Φ → R) → R) : Prop :=
  ∃ g : Gamble Φ R, ∀ x ∈ s, value g x = f x

/-- Closure is required only on pairs of original claims. -/
def Products (s : Set (Φ → R)) : Prop :=
  ∀ a b : Φ, Replicates s (fun x => x a * x b)

variable {s : Set (Φ → R)} {f g : (Φ → R) → R}

namespace Replicates

theorem const (c : R) : Replicates s (fun _ => c) :=
  ⟨(c, 0), fun v _ => value_cash _ v⟩

theorem coord (φ : Φ) : Replicates s (fun x => x φ) :=
  ⟨(0, Finsupp.single φ 1), fun _ _ => by simp [value]⟩

theorem congr (hf : Replicates s f) (e : ∀ x ∈ s, f x = g x) : Replicates s g := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x hx => (ha x hx).trans (e x hx)⟩

theorem add (hf : Replicates s f) (hg : Replicates s g) :
    Replicates s (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun v hv => by rw [value_add, ha v hv, hb v hv]⟩

theorem scale (c : R) (hf : Replicates s f) : Replicates s (fun x => c * f x) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨c • a, fun v hv => by rw [value_scale, ha v hv]⟩

theorem sub (hf : Replicates s f) (hg : Replicates s g) :
    Replicates s (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type*} (t : Finset ι) {F : ι → (Φ → R) → R}
    (h : ∀ i, Replicates s (F i)) :
    Replicates s (fun v => ∑ i ∈ t, F i v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (const (s := s) 0)
  | insert i t hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private theorem affine_mul (hf : Replicates s f)
    (hx : ∀ a, Replicates s (fun x => x a * f x)) (b : Gamble Φ R) :
    Replicates s (fun x => value b x * f x) := by
  have h := (hf.scale b.1).add (sum b.2.support fun a => (hx a).scale (b.2 a))
  simpa only [value, Finsupp.sum, add_mul, Finset.sum_mul, mul_assoc] using h

theorem mul (hf : Replicates s f) (hg : Replicates s g) (hp : Products s) :
    Replicates s (fun x => f x * g x) := by
  have hx (a : Φ) : Replicates s (fun x => x a * g x) := by
    obtain ⟨b, hb⟩ := hg
    exact ((coord a).affine_mul (fun i => hp i a) b).congr fun x h =>
      (congrArg (· * x a) (hb x h)).trans (mul_comm _ _)
  obtain ⟨a, ha⟩ := hf
  exact (hg.affine_mul hx a).congr fun x h => congrArg (· * g x) (ha x h)

theorem pow (hf : Replicates s f) (hp : Products s) (n : ℕ) :
    Replicates s (fun x => (f x) ^ n) := by
  induction n with
  | zero => simpa using (const (s := s) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf hp

end Replicates

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- A separate bound per coordinate is enough. -/
def Bounded (s : Set (Φ → R)) : Prop := ∀ a, ∃ B : R, ∀ v ∈ s, |v a| ≤ B

/-- Every sampled profile obtains its own unit peak while the whole
family remains jointly bounded by one on every possible profile. -/
def Packs (s : Set (Φ → R)) : Prop :=
  ∀ t : Finset (Φ → R), ↑t ⊆ s → ∃ a : (Φ → R) → Gamble Φ R,
    (∀ v ∈ t, value (a v) v = 1) ∧
    (∀ v ∈ t, ∀ u ∈ s, 0 ≤ value (a v) u) ∧
    ∀ u ∈ s, ∑ v ∈ t, value (a v) u ≤ 1

variable [Archimedean R]

/-- One polynomial separates two profiles while staying in the unit
interval on all profiles. Start with a squared, scaled distance h from
the first point. Amplify it to u = 1 − (1 − h)ⁿ until the second value
is at least 1/2. Then (1 − u / u₂)² has the desired exact endpoints. -/
theorem Products.pair (hp : Products s) (hb : Bounded s)
    {x y : Φ → R} (hx : x ∈ s) (hne : x ≠ y) :
    ∃ f : (Φ → R) → R, Replicates s f ∧ (∀ z ∈ s, 0 ≤ f z ∧ f z ≤ 1) ∧
      f x = 1 ∧ f y = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ y a := by
    by_contra! eq
    exact hne (funext eq)
  obtain ⟨B, hB⟩ := hb a
  let C := B + B + 1
  have hc : 0 < C := by linarith [(abs_nonneg _).trans (hB x hx)]
  let h := fun z : Φ → R => (C⁻¹ * (z a - x a)) ^ 2
  have hrep : Replicates s h :=
    (((Replicates.coord a).sub (.const (x a))).scale C⁻¹).pow hp _
  have hhigh (z) (hz : z ∈ s) : h z ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mpr
    rw [abs_mul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc, mul_one]
    exact (abs_sub _ _).trans (by linarith [hB z hz, hB x hx])
  have hpos : 0 < h y := sq_pos_of_ne_zero
    (mul_ne_zero (inv_ne_zero hc.ne') (sub_ne_zero.mpr ha.symm))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : R) < 1 / 2 by norm_num)
    (show 1 - h y < 1 by linarith)
  let u := fun z => 1 - (1 - h z) ^ n
  have uy : 1 / 2 < u y := by dsimp [u]; linarith
  have uy0 : 0 < u y := by linarith
  have urep : Replicates s u :=
    (Replicates.const 1).sub (((Replicates.const 1).sub hrep).pow hp _)
  refine ⟨fun z => (1 - (u y)⁻¹ * u z)^2,
    ((Replicates.const 1).sub (urep.scale (u y)⁻¹)).pow hp _, ?_, ?_, ?_⟩
  · intro z hz
    have nn := sub_nonneg.mpr (hhigh z hz)
    have hi : u z ≤ 1 := sub_le_self _ (pow_nonneg nn n)
    have lo : 0 ≤ u z := sub_nonneg.mpr
      (pow_le_one₀ nn (sub_le_self _ (sq_nonneg _)))
    have qlo := mul_nonneg (inv_pos.mpr uy0).le lo
    have qhi : (u y)⁻¹ * u z ≤ 2 := (inv_mul_le_iff₀ uy0).mpr (by linarith)
    exact ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr
      (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
  · have ux : u x = 0 := by simp [u, h]
    simp [ux]
  · simp [inv_mul_cancel₀ uy0.ne']

/-- A product of pairwise separators isolates a point. -/
theorem Products.separate (hp : Products s) (hb : Bounded s)
    {x : Φ → R} (hx : x ∈ s) (t : Finset (Φ → R)) (fresh : x ∉ t) :
    ∃ f : (Φ → R) → R, Replicates s f ∧ (∀ z ∈ s, 0 ≤ f z ∧ f z ≤ 1) ∧
      f x = 1 ∧ ∀ y ∈ t, f y = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, .const _, by simp⟩
  | @insert y t _ ih =>
    rw [Finset.mem_insert] at fresh
    obtain ⟨hne, hxt⟩ := not_or.mp fresh
    obtain ⟨f, hf, hfu, hfx, hfy⟩ := hp.pair hb hx hne
    obtain ⟨g, hg, hgu, hgx, hgt⟩ := ih hxt
    refine ⟨_, hf.mul hg hp, fun z hz => ?_, by simp [hfx, hgx], fun a ha => ?_⟩
    · exact ⟨mul_nonneg (hfu z hz).1 (hgu z hz).1,
        (mul_le_of_le_one_left (hgu z hz).1 (hfu z hz).2).trans (hgu z hz).2⟩
    · rcases Finset.mem_insert.mp ha with rfl | hat
      · simp [hfy]
      · simp [hgt a hat]

/-- Pay a new separator first. Scale the older payoffs by what remains.
Their values at earlier sample points are unchanged. -/
theorem Products.packs (hp : Products s) (hb : Bounded s) : Packs s := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, by simp⟩
  | @insert x t fresh ih =>
    intro sub
    have hx : x ∈ s := sub (Finset.mem_insert_self _ _)
    have st : ↑t ⊆ s := fun _ hy => sub (Finset.mem_insert_of_mem hy)
    obtain ⟨a, peak, lo, cap⟩ := ih st
    obtain ⟨f, rep, unit, hit, zero⟩ := hp.separate hb hx t fresh
    have res (v) : Replicates s (fun z => (1 - f z) * value (a v) z) :=
      ((Replicates.const 1).sub rep).mul ⟨a v, fun _ _ => rfl⟩ hp
    choose b val using res
    obtain ⟨c, hc⟩ := rep
    let next := fun v => if v = x then c else b v
    have new (z) (hz : z ∈ s) : value (next x) z = f z := by simp [next, hc z hz]
    have old (v) (hv : v ∈ t) (z) (hz : z ∈ s) :
        value (next v) z = (1 - f z) * value (a v) z := by
      simpa [next, ne_of_mem_of_not_mem hv fresh] using val v z hz
    refine ⟨next, fun v hv => ?_, fun v hv z hz => ?_, fun z hz => ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | ht
      · exact (new _ hx).trans hit
      · rw [old v ht v (st ht), zero v ht, peak v ht, sub_zero, mul_one]
    · rcases Finset.mem_insert.mp hv with rfl | ht
      · rw [new z hz]
        exact (unit z hz).1
      · rw [old v ht z hz]
        exact mul_nonneg (sub_nonneg.mpr (unit z hz).2) (lo v ht z hz)
    · have es : (∑ v ∈ t, value (next v) z) = (1 - f z) * ∑ v ∈ t, value (a v) z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v hv => old v hv z hz
      rw [Finset.sum_insert fresh, new z hz, es]
      linarith [mul_le_mul_of_nonneg_left (cap z hz) (sub_nonneg.mpr (unit z hz).2)]

end Rati.LogicalInduction.BooleanFrontier
