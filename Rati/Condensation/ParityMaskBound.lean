/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityProjection
import Rati.Condensation.ParityExpansion

/-!
# A converse with a correction for private mask information

Giving each reader its private mask saves at most the information the
two masks jointly give about the shared slot, conditional on the parities.
The square inequality also gives a lower bound depending only on noise.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real TwoReader

variable {E S X Y U V : Type} [Fintype E]

/-- Coarsen X and Y to B and C without losing any mutual information.
The two individual reductions in uncertainty about S fit within the joint
reduction. Conditional on the two coarse records, X and Y are independent. -/
private theorem refinements (ρ : Law E) (s : E → S) (x : E → X) (y : E → Y)
    (b c : E → Bool) (hx : Function.FactorsThrough b x) (hy : Function.FactorsThrough c y)
    (eq : ρ.H x + ρ.H y - ρ.H (fun w => (x w, y w)) =
      ρ.H b + ρ.H c - ρ.H (fun w => (b w, c w))) :
    (ρ.given s b - ρ.given s x) + (ρ.given s c - ρ.given s y) ≤
      ρ.given s (fun w => (b w, c w)) - ρ.given s (fun w => (x w, y w)) ∧
    ρ.given s (fun w => (b w, c w)) + ρ.given s (fun w => (x w, y w)) ≤
      ρ.given s x + ρ.given s y := by
  let xy := fun w => (x w, y w)
  let bc := fun w => (b w, c w)
  let xc := fun w => (x w, c w)
  let bY := fun w => (b w, y w)
  let withS := fun {A : Type} (f : E → A) w => (s w, f w)
  constructor
  · have l := (ρ.submodular_iff (f := withS x) (g := withS bc) (z := withS b)
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (hx (congrArg Prod.snd h)))
      (fun _ _ h => congrArg (fun a => (a.1, a.2.1)) h)).1
    have r := (ρ.submodular_iff (f := withS xc) (g := withS y) (z := withS c)
      (fun _ _ h => congrArg (fun a => (a.1, a.2.2)) h)
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (hy (congrArg Prod.snd h)))).1
    have l' := ρ.H_mono (f := withS xc) (g := fun w => (withS x w, withS bc w))
      (fun _ _ h => congrArg (fun a => (a.1.1, a.1.2, a.2.2.2)) h)
    have r' := ρ.H_mono (f := withS xy) (g := fun w => (withS xc w, withS y w))
      (fun _ _ h => congrArg (fun a => (a.1.1, a.1.2.1, a.2.2)) h)
    unfold Law.given
    linarith only [eq, l, r, l', r']
  · have cross : ρ.H xc + ρ.H bY ≤ ρ.H xy + ρ.H bc := by
      have l := (ρ.submodular_iff (f := x) (g := bc) (z := b)
        hx (fun _ _ h => congrArg Prod.fst h)).1
      have r := (ρ.submodular_iff (f := bc) (g := y) (z := c)
        (fun _ _ h => congrArg Prod.snd h) hy).1
      have l' := ρ.H_mono (f := xc) (g := fun w => (x w, bc w))
        (fun _ _ h => congrArg (fun a => (a.1, a.2.2)) h)
      have r' := ρ.H_mono (f := bY) (g := fun w => (bc w, y w))
        (fun _ _ h => congrArg (fun a => (a.1.1, a.2)) h)
      linarith only [eq, l, r, l', r']
    have sub := (ρ.submodular_iff (f := withS xc) (g := withS bY) (z := withS bc)
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.ext
        (hx (congrArg (fun a => a.2.1) h)) (congrArg (fun a => a.2.2) h)))
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.ext
        (congrArg (fun a => a.2.1) h) (hy (congrArg (fun a => a.2.2) h))))).1
    have both := ρ.H_mono (f := withS xy) (g := fun w => (withS xc w, withS bY w))
      (fun _ _ h => congrArg (fun a => (a.1.1, a.1.2.1, a.2.2.2)) h)
    have left := ρ.given_le s (f := x) (g := xc) (fun _ _ h => congrArg Prod.fst h)
    have right := ρ.given_le s (f := y) (g := bY) (fun _ _ h => congrArg Prod.snd h)
    unfold Law.given at left right ⊢
    linarith only [cross, sub, both, left, right]

variable {ρ : Law E} {proj : E → World U V} {s : E → S}

/-- Information that reader i's private mask gives about S beyond its parity. -/
def maskInfo (ρ : Law E) (proj : E → World U V) (s : E → S) (i : Bool) :=
  ρ.given s (parity i ∘ proj) - ρ.given s (obs i ∘ proj)

theorem maskInfo_nonneg (i : Bool) : 0 ≤ maskInfo ρ proj s i :=
  sub_nonneg.mpr (ρ.given_le s (fun _ _ he => reads i he))

variable [Fintype U] [Fintype V] {n : Noise} {μ : Law U} {ν : Law V}

/-- The individual mask information terms cannot double-count a saving.
The joint information plus twice the encoder's residual randomness fits
within the two conditional entropy costs. -/
theorem mask_bounds (push : ρ.Push (law n μ ν) proj) (s : E → S) :
    maskInfo ρ proj s false + maskInfo ρ proj s true ≤
      ρ.given s (bits ∘ proj) - ρ.given s proj ∧
    ρ.given s (bits ∘ proj) + ρ.given s proj ≤
      ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) := by
  have eq := (info_reports push).trans (info_bits push).symm
  rw [info_pair, info_pair] at eq
  have h := refinements ρ s (obs false ∘ proj) (obs true ∘ proj)
    (parity false ∘ proj) (parity true ∘ proj)
    (fun _ _ e => reads false e) (fun _ _ e => reads true e) eq
  let pair := fun w => (obs false (proj w), obs true (proj w))
  have xy : ρ.given s pair = ρ.given s proj := by
    have same (u v : E) : pair u = pair v ↔ proj u = proj v := by
      simp [pair, obs, Prod.ext_iff]
    unfold Law.given
    rw [ρ.H_congr same]
    apply congrArg (· - ρ.H proj)
    apply ρ.H_congr
    simp only [Prod.mk.injEq, same, implies_true]
  rw [show ρ.given s proj = ρ.given s pair from xy.symm]
  exact h

private theorem compare_objective (push : ρ.Push (law n μ ν) proj) (s : E → S) :
    objective ρ (fun i => parity i ∘ proj) s ≤
      objective ρ (fun i => obs i ∘ proj) s +
        (maskInfo ρ proj s false + maskInfo ρ proj s true) := by
  have left : 0 ≤ maskInfo ρ proj s false := maskInfo_nonneg _
  have right : 0 ≤ maskInfo ρ proj s true := maskInfo_nonneg _
  rw [objective, objective, info_bits push, info_reports push, ← max_add_add_right,
    ← max_add_add_right]
  unfold maskInfo at *
  exact max_le_max (max_le_max (by linarith) (by linarith)) (by linarith)

variable {Y' : Finset Bool → Type} {a : (B : Finset Bool) → E → Y' B}

/-- The two masks can only lower the optimum by information they supply
about the shared label. Private records and the extension are arbitrary. -/
theorem corrected_lower (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) :
    n.target ≤ worst ρ (fun i => obs i ∘ proj) a +
      (maskInfo ρ proj (a Finset.univ) false + maskInfo ρ proj (a Finset.univ) true) :=
  ((parity_bound push _).1.trans (compare_objective push _)).trans
    (add_le_add (lower ρ dec) le_rfl)

/-- The correction is tight only at a parity-only optimizer. In
particular, a randomized shared label cannot achieve equality. -/
theorem corrected_eq_iff (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) :
    worst ρ (fun i => obs i ∘ proj) a +
        (maskInfo ρ proj (a Finset.univ) false + maskInfo ρ proj (a Finset.univ) true) = n.target ↔
      worst ρ (fun i => obs i ∘ proj) a = n.target ∧
        Function.FactorsThrough (a Finset.univ) (bits ∘ proj) := by
  set s := a Finset.univ
  have vanish (read : Function.FactorsThrough s (bits ∘ proj)) :
      maskInfo ρ proj s false + maskInfo ρ proj s true = 0 := by
    have cap := (mask_bounds push s).1
    rw [(ρ.given_zero_iff _ _).mpr read, (ρ.given_zero_iff _ _).mpr
      (show Function.FactorsThrough s proj from fun _ _ h => read (congrArg bits h))] at cap
    exact le_antisymm (cap.trans (sub_self _).le)
      (add_nonneg (maskInfo_nonneg _) (maskInfo_nonneg _))
  constructor
  · intro h
    have read := (parity_bound push s).2 ((compare_objective push s).trans
      ((add_le_add (lower ρ dec) le_rfl).trans_eq h))
    rw [vanish read, add_zero] at h
    exact ⟨h, read⟩
  · rintro ⟨h, read⟩
    rw [h, vanish read, add_zero]

/-- The old bound survives whenever the two masks together give no
extra information about S conditional on the two parities. -/
theorem lower_of_no_information (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (blind : ρ.given (a Finset.univ) (bits ∘ proj) = ρ.given (a Finset.univ) proj) :
    n.target ≤ worst ρ (fun i => obs i ∘ proj) a := by
  linarith only [corrected_lower push dec, (mask_bounds push (a Finset.univ)).1, blind]

/-- In particular the shared record may be any function of the two bits. -/
theorem lower_of_bits (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (read : Function.FactorsThrough (a Finset.univ) (bits ∘ proj)) :
    n.target ≤ worst ρ (fun i => obs i ∘ proj) a := by
  apply lower_of_no_information push dec
  rw [(ρ.given_zero_iff _ _).mpr read,
    (ρ.given_zero_iff _ _).mpr (show Function.FactorsThrough (a Finset.univ) proj from
      fun _ _ e => read (congrArg bits e))]

/-- Half the harmonic mean of the two competing costs in the fair binary
experiment. It is positive and independent of the two private mask laws. -/
def harmonicBound (n : Noise) :=
  binEntropy n.p * (log 2 - binEntropy n.p) / (binEntropy n.p + 2 * (log 2 - binEntropy n.p))

theorem harmonic_bounds (n : Noise) :
    n.target / 2 ≤ harmonicBound n ∧ harmonicBound n < n.target := by
  have h := binEntropy_pos n.pos (by linarith [n.small])
  have i : 0 < log 2 - binEntropy n.p :=
    sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith [n.small]))
  have pos := add_pos h (mul_pos (by norm_num : (0 : ℝ) < 2) i)
  unfold harmonicBound
  refine ⟨(le_div_iff₀ pos).mpr ?_, lt_min ((div_lt_iff₀ pos).mpr ?_) ((div_lt_iff₀ pos).mpr ?_)⟩
  · have l := mul_le_mul_of_nonneg_right (min_le_right (binEntropy n.p / 2)
      (log 2 - binEntropy n.p)) h.le
    have r := mul_le_mul_of_nonneg_right (min_le_left (binEntropy n.p / 2)
      (log 2 - binEntropy n.p)) i.le
    unfold Noise.target
    linarith only [l, r]
  · linarith only [mul_pos h h]
  · linarith only [mul_pos i i]

/-- A uniform converse for every independent pair of finite masks and
every finite extension. The strict inequality is per model. -/
theorem harmonic_lt (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) :
    harmonicBound n < worst ρ (fun i => obs i ∘ proj) a := by
  let s := a Finset.univ
  have h := binEntropy_pos n.pos (by linarith [n.small])
  have i : 0 < log 2 - binEntropy n.p :=
    sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith [n.small]))
  have L := log_pos (by norm_num : (1 : ℝ) < 2)
  have raw := lower ρ dec
  rw [objective, info_reports push, max_le_iff, max_le_iff] at raw
  have sides := add_le_add raw.1.1 raw.1.2
  have bound := entropy_bound push s
  by_contra! low
  have cheap := low.trans_lt (harmonic_bounds n).2
  rw [Noise.target, lt_min_iff] at cheap
  rw [harmonicBound, le_div_iff₀ (add_pos h (mul_pos (by norm_num : (0 : ℝ) < 2) i))] at low
  have tight := bound.2 (by
    unfold s
    linarith only [low, mul_le_mul_of_nonneg_left sides i.le,
      mul_le_mul_of_nonneg_left raw.2 h.le])
  have sum := bound.1
  unfold s at tight sum
  rcases tight with zero | big
  · rw [zero, mul_zero] at sum
    have pos := nonneg_of_mul_nonneg_right sum L
    linarith only [zero, pos, cheap.2, raw.2]
  · linarith only [mul_le_mul_of_nonneg_left big h.le, sum,
      mul_le_mul_of_nonneg_left sides L.le, mul_lt_mul_of_pos_left cheap.1 L]

/-- Every model pays strictly more than half the old optimum. -/
theorem half_lt (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) :
    n.target / 2 < worst ρ (fun i => obs i ∘ proj) a :=
  (harmonic_bounds n).1.trans_lt (harmonic_lt push dec)

variable (n μ ν)

private theorem and_le :
    objective (law n μ ν) obs (fun w => w.1.1 && w.2.1) ≤ binEntropy n.p / 2 := by
  let ρ := law n μ ν
  let s := fun w : World U V => w.1.1 && w.2.1
  have mass : ρ.mass s true = (1 - n.p) / 2 := by
    have h := bits_mass ρ.push_id true true
    simpa [Law.mass, bits, s, cell] using h
  have side (i : Bool) : ρ.given s (obs i) ≤ binEntropy n.p / 2 := by
    refine (ρ.given_le s (reads i)).trans_eq ?_
    have half (v : Bool) : ρ.mass (parity i) v = 1 / 2 := parity_mass ρ.push_id i v
    have joint (v : Bool) : ρ.mass (fun w => (s w, parity i w)) (true, v) =
        ρ.mass (parity i) v * (if v then 1 - n.p else 0) := by
      rw [half, show (1 : ℝ) / 2 * (if v then 1 - n.p else 0) =
        (if v then ρ.mass s true else 0) by rw [mass]; cases v <;> simp; ring]
      rw [Law.mass, show (if v then ρ.mass s true else 0) =
        ∑ w, if v then (if s w then ρ.p w else 0) else 0 by cases v <;> simp [Law.mass, s]]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : s w = true
      · have e : parity i w = true := by
          obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp h
          cases i
          · exact l
          · exact r
        cases v <;> simp [h, e]
      · simp [h]
    rw [ρ.given_binary _ _ _ joint]
    simp [half]
    ring
  have joint := (le_max_right _ _).trans_eq n.and_cost
  simp only [sideCost, mul_zero, binEntropy_zero, sub_zero, mul_one, zero_add, add_zero] at joint
  change objective ρ obs s ≤ _
  rw [objective, info_eq, ρ.H_binary, mass]
  exact max_le (max_le (side false) (side true))
    (by linarith only [side false, side true, joint])

/-- For every choice of independent masks the old value is attained by a
parity-only label. Combined with `lower_of_bits` this gives its exact scope. -/
theorem attainable :
    ∃ s : World U V → Bool, Function.FactorsThrough s bits ∧
      Decodes obs (raw obs s) ∧ worst (law n μ ν) obs (raw obs s) = n.target := by
  suffices ∃ s : World U V → Bool, Function.FactorsThrough s bits ∧
      objective (law n μ ν) obs s ≤ n.target by
    obtain ⟨s, read, le⟩ := this
    refine ⟨s, read, raw_decodes _ _, le_antisymm (by rwa [raw_worst]) ?_⟩
    apply lower_of_bits (law n μ ν).push_id (raw_decodes obs s)
    intro u v e
    simpa [raw] using (show s u = s v from read e)
  rcases le_total (binEntropy n.p / 2) (log 2 - binEntropy n.p) with lo | hi
  · refine ⟨fun w => w.1.1 && w.2.1, fun _ _ e => congrArg (fun x => x.1 && x.2) e, ?_⟩
    rw [Noise.target, min_eq_left lo]
    exact and_le n μ ν
  · refine ⟨fun _ => false, fun _ _ _ => rfl, ?_⟩
    have zero (i : Bool) : (law n μ ν).given (fun _ => false) (obs i) = 0 :=
      (Law.given_zero_iff _ _ _).mpr fun _ _ _ => rfl
    rw [Noise.target, min_eq_right hi, objective, info_eq, zero, zero, Law.H_const, max_self,
      add_zero, add_zero, sub_zero]
    exact max_le (sub_nonneg.mpr binEntropy_le_log_two) le_rfl

end Rati.Condensation.NoisyParity.Masks
