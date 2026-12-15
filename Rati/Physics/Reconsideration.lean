/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.SelectiveFaults

/-!
# Reconsidering a report after seeing the echo

An extra contract pays a fixed amount for abstention at the reply stage.
Each local decision uses all profiles consistent with the same global clean
mass bound. An installed policy faces one profile across all four contexts.
-/

namespace Rati.Physics.Reconsideration

open Embedded SelfLocation Reliability

/-- The two reports are specified relative to the ordinary comparison of bits. -/
inductive Reply where
  | follow
  | reverse
  | abstain
  deriving DecidableEq, Repr

/-- The prize and contract are fixed before installation. The first command
sees the baseline. A continuation sees the remembered baseline and the echo. -/
structure Policy where
  start : Bool → Command
  reply : Bool → Bool → Reply

/-- A second pulse already forfeits the socket prize. The new contract pays
for this observable act of abstention, only on the reply tick. -/
def encode (z y : Bool) : Reply → Command
  | .follow => .report (inferLink z y)
  | .reverse => .report (!inferLink z y)
  | .abstain => .probe

def circuit (P : Policy) : Device Bool where
  initial := false
  tick m
    | .start z _ => (P.start z, z)
    | .echo y => (encode m y (P.reply m y), m)
    | .off => (.report false, m)

variable (d : Prize) (s : ℚ)

/-- The original payment register plus the external abstention payment. -/
def collected (P : Policy) (c : Channel) (z h : Bool) : ℚ :=
  let init := Socket.ready z d h
  let out := output (plant c) (circuit P) init
  (payout (atTime (plant c) (circuit P) init 2).plant : ℚ) +
    if out 0 = .probe ∧ out 1 = .probe then s else 0

def late (correct : Bool) : Reply → ℚ
  | .follow => if correct then d.val else 0
  | .reverse => if correct then 0 else d.val
  | .abstain => s

def pay (P : Policy) (c : Channel) (z h : Bool) : ℚ :=
  match P.start z with
  | .report b => (earned b h 4 : ℚ)
  | .probe =>
    let y := probes.run z (c, h)
    late d s (inferLink z y == h) (P.reply z y)

/-- The payoff table is realized by one writable bit on the existing plant. -/
theorem realized (P : Policy) (c : Channel) (z h : Bool) :
    collected d s P c z h = pay d s P c z h := by
  simp only [collected, ← receive_paid, paid_two, pay]
  have first : output (plant c) (circuit P) (.ready z d h) 0 = P.start z := rfl
  rw [first]
  cases hs : P.start z with
  | report b => simp [receive, circuit, Reliability.read, hs]
  | probe =>
    have echo := probe_record (circuit P) c z h d hs
    rw [output, echo]
    simp only [receive, circuit, Reliability.read, hs, probes]
    generalize transmit c (predict z h) = y
    cases P.reply z y <;> cases hi : inferLink z y <;> cases h <;>
      simp [encode, hi, late, latePay, earned]

def value (P : Policy) (w : Profile) : ℚ :=
  average fun z h => (w z h).mean fun c => pay d s P c z h

/-! ## Evaluating each reply against its conditional models -/

def lower (p : ℚ) : ℚ := if p < 3 / 4 then 0 else 1 / (5 - 4 * p)

def conditionalPay (q : ℚ) : Reply → ℚ
  | .follow => q * d.val
  | .reverse => (1 - q) * d.val
  | .abstain => s

def localValue (p : ℚ) : Reply → ℚ
  | .follow => lower p * d.val
  | .reverse => 0
  | .abstain => s

variable {p : ℚ}

private theorem likelihood_nonneg {v : Law} (hv : Allowed 0 v) (z h y : Bool) :
    0 ≤ likelihood v z h y := by
  unfold likelihood Law.mean
  refine add_nonneg (add_nonneg (mul_nonneg hv.clean ?_) (mul_nonneg hv.masked ?_))
    (mul_nonneg hv.inverted ?_) <;> simp only <;> split <;> norm_num

private theorem posterior_le_one {v : Profile} (hv : Global p v) {z y : Bool} {q : ℚ}
    (hq : conditional v z y = some q) : q ≤ 1 := by
  unfold conditional at hq
  dsimp only at hq
  split at hq
  · rename_i hm
    rw [← Option.some.inj hq, div_le_iff₀ hm, one_mul]
    cases inferLink z y
    · exact le_add_of_nonneg_right (likelihood_nonneg (hv.valid _ _) _ _ _)
    · exact le_add_of_nonneg_left (likelihood_nonneg (hv.valid _ _) _ _ _)
  · contradiction

/-- Only laws giving this record positive probability enter the minimum.
The all-clean law makes the reversed report wrong at every record. -/
theorem local_minimum (hp : p ≤ 1) (z y : Bool) (a : Reply) :
    IsLeast {r | ∃ v q, Global p v ∧ conditional v z y = some q ∧
      conditionalPay d s q a = r} (localValue d s p a) := by
  have bound : IsLeast {q | ∃ v, Global p v ∧ conditional v z y = some q} (lower p) :=
    sharp_lower hp z y
  obtain ⟨u, hu, he⟩ := bound.1
  have hc : Allowed p ⟨1, 0, 0⟩ := ⟨by norm_num, le_rfl, le_rfl, by norm_num, hp⟩
  have h1 : confidence ⟨1, 0, 0⟩ z y = some 1 := by rw [confidence_eq hc]; simp
  constructor
  · cases a with
    | follow | abstain => exact ⟨u, _, hu, he, rfl⟩
    | reverse => exact ⟨_, 1, constant_global hc, h1, by simp [conditionalPay, localValue]⟩
  · rintro r ⟨v, q, hv, hq, rfl⟩
    cases a with
    | follow =>
      exact mul_le_mul_of_nonneg_right (bound.2 (show q ∈ _ from ⟨v, hv, hq⟩)) (Nat.cast_nonneg _)
    | reverse =>
      exact mul_nonneg (sub_nonneg.mpr (posterior_le_one hv hq)) (Nat.cast_nonneg _)
    | abstain => exact le_rfl

/-- Ties favor the ordinary decoder. -/
def reconsider (p : ℚ) : Reply :=
  if lower p * d.val < s then .abstain else .follow

theorem lower_nonneg (hp : p ≤ 1) : 0 ≤ lower p := by
  unfold lower
  split
  · exact le_rfl
  · exact div_nonneg (by norm_num) (by linarith)

/-- The reply chosen from scratch maximizes the exact conditional minimum. -/
theorem reconsider_best (hp : p ≤ 1) (a : Reply) :
    localValue d s p a ≤ localValue d s p (reconsider d s p) := by
  have hn := mul_nonneg (lower_nonneg hp) (Nat.cast_nonneg (α := ℚ) d.val)
  unfold reconsider
  cases a <;> split <;> simp only [localValue] <;> linarith

/-- If the offer strictly beats the ordinary report, all conditional
maximizers abstain, regardless of their tie convention. -/
theorem forced_abstention (hp : p ≤ 1) (hs : lower p * d.val < s) (a : Reply)
    (best : ∀ b, localValue d s p b ≤ localValue d s p a) : a = .abstain := by
  have hn := mul_nonneg (lower_nonneg hp) (Nat.cast_nonneg (α := ℚ) d.val)
  have h := best .abstain
  cases a <;> simp only [localValue] at h <;> first | rfl | linarith

/-! ## Evaluating the installed policy -/

/-- Conditional on the baseline, average over the two possible locations. -/
def atBaseline (P : Policy) (w : Profile) (z : Bool) : ℚ :=
  ((w z false).mean (fun c => pay d s P c z false) +
   (w z true).mean (fun c => pay d s P c z true)) / 2

theorem value_eq (P : Policy) (w : Profile) :
    value d s P w = (atBaseline d s P w false + atBaseline d s P w true) / 2 := by
  unfold value average atBaseline
  ring

variable {w : Profile} {P : Policy}

private theorem mean_constant {v : Law} (hv : Allowed 0 v) (x : ℚ) :
    v.mean (fun _ => x) = x := by
  simp only [Law.mean, ← add_mul, hv.unit, one_mul]

theorem guess_value (hw : Global p w) (z b : Bool) (h : P.start z = .report b) :
    atBaseline d s P w z = 2 := by
  simp only [atBaseline, pay, h, mean_constant (hw.valid z false), mean_constant (hw.valid z true)]
  cases b <;> norm_num [earned]

theorem abstain_value (hw : Global p w) (z : Bool) (h : P.start z = .probe)
    (ha : ∀ y, P.reply z y = .abstain) : atBaseline d s P w z = s := by
  simp only [atBaseline, pay, h, ha, late, mean_constant (hw.valid z false),
    mean_constant (hw.valid z true)]
  ring

def follow : Policy := ⟨fun _ => .probe, fun _ _ => .follow⟩

/-- The best of the two context-independent guarantees. -/
def safe : Policy :=
  ⟨fun _ => if 2 < s then .probe else .report false, fun _ _ => .abstain⟩

theorem safe_value (hw : Global p w) : value d s (safe s) w = max 2 s := by
  have h (z : Bool) : atBaseline d s (safe s) w z = max 2 s := by
    by_cases hs : 2 < s
    · rw [max_eq_right hs.le]
      exact abstain_value d s hw z (by simp [safe, hs]) (fun _ => rfl)
    · rw [max_eq_left (le_of_not_gt hs)]
      exact guess_value d s hw z false (by simp [safe, hs])
  rw [value_eq, h, h]
  ring

theorem follow_guarantee (hw : Global p w) : p * d.val ≤ value d s follow w := by
  have point (z h : Bool) : (w z h).clean * d.val ≤
      (w z h).mean (fun c => pay d s follow c z h) := by
    have ok : inferLink z (predict z h) = h := (inferLink_iff _ _ _).mpr rfl
    have hn (c : Channel) : 0 ≤ pay d s follow c z h := by
      simp only [pay, follow, late]
      split <;> simp
    have clean : pay d s follow .clean z h = d.val := by
      simp [pay, follow, late, probes, transmit, ok]
    simp only [Law.mean, clean]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (hw.valid z h).masked (hn .masked)))
      (le_add_of_nonneg_right (mul_nonneg (hw.valid z h).inverted (hn .inverted)))
  have hr := mul_le_mul_of_nonneg_right hw.reliable (Nat.cast_nonneg (α := ℚ) d.val)
  unfold average at hr
  unfold value average
  linarith only [hr, point false false, point false true, point true false, point true true]

/-- Before installation, choose between following every echo and taking
the better of the immediate guess and the fixed offer. -/
def commit (p : ℚ) : Policy :=
  if max 2 s < p * d.val then follow else safe s

theorem commit_guarantee (hw : Global p w) :
    max (max 2 s) (p * d.val) ≤ value d s (commit d s p) w := by
  unfold commit
  split
  · rename_i h
    rw [max_eq_right h.le]
    exact follow_guarantee d s hw
  · rename_i h
    rw [safe_value d s hw, max_eq_left (le_of_not_gt h)]

private theorem reply_cap (a : Reply) :
    let r := max (1 / 2 : ℚ) p
    r * late d s true a + (1 - r) * late d s false a ≤ max (max 2 s) (p * d.val) := by
  let r := max (1 / 2 : ℚ) p
  have hr : 1 / 2 ≤ r := le_max_left _ _
  have hf : r * d.val ≤ max (max 2 s) (p * d.val) := by
    rcases le_total (1 / 2 : ℚ) p with h | h
    · rw [show r = p from max_eq_right h]
      exact le_max_right _ _
    · rw [show r = 1 / 2 from max_eq_left h]
      have hd : (d.val : ℚ) ≤ 4 := by exact_mod_cast (show d.val ≤ 4 by omega)
      exact le_trans (by linarith only [hd]) ((le_max_left _ _).trans (le_max_left _ _))
  cases a with
  | follow => simpa [r, late] using hf
  | reverse =>
    simp only [late, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add]
    exact le_trans (mul_le_mul_of_nonneg_right (show 1 - r ≤ r by linarith) (Nat.cast_nonneg _)) hf
  | abstain =>
    simp only [late]
    linarith only [(le_max_right (2 : ℚ) s).trans (le_max_left _ (p * d.val))]

/-- Under one allowed profile, each echo pairs a correct and an incorrect
source. This caps even policies that abstain on only some records. -/
theorem policy_ceiling (hp : p ≤ 1) (P : Policy) :
    value d s P (fun _ _ => leastFavorable p) ≤ max (max 2 s) (p * d.val) := by
  have bound (z : Bool) :
      atBaseline d s P (fun _ _ => leastFavorable p) z ≤ max (max 2 s) (p * d.val) := by
    cases hs : P.start z with
    | report b =>
      rw [guess_value d s (constant_global (allowed_leastFavorable hp)) z b hs]
      exact (le_max_left _ _).trans (le_max_left _ _)
    | probe =>
      have h₀ := reply_cap d s (p := p) (P.reply z false)
      have h₁ := reply_cap d s (p := p) (P.reply z true)
      cases z <;>
        simp [-le_max_iff, -one_div, atBaseline, pay, hs, Law.mean, leastFavorable, probes, predict,
          transmit, inferLink, selectBest] <;>
        linarith only [h₀, h₁]
  rw [value_eq]
  linarith only [bound false, bound true]

/-! ## Comparing commitment with conditional optimization -/

/-- A conditional maximizer is required only at baselines where a probe was
actually chosen. Both echoes there are possible under the all-clean model. -/
def Replans (p : ℚ) (P : Policy) : Prop :=
  ∀ z, P.start z = .probe → ∀ y a,
    localValue d s p a ≤ localValue d s p (P.reply z y)

/-- Anticipate the later decision. When the continuation would abstain,
an immediate guess remains available before probing. -/
def anticipate (p : ℚ) : Policy :=
  if reconsider d s p = .abstain then safe s
  else if 2 < p * d.val then follow
  else ⟨fun _ => .report false, fun _ _ => .follow⟩

/-- In the strict abstention region even optimally choosing which baselines
to probe cannot beat the fallback. This holds profile by profile. -/
theorem replan_cap (hp : p ≤ 1) (hs : lower p * d.val < s)
    (hP : Replans d s p P) (hw : Global p w) :
    value d s P w ≤ max 2 s := by
  have bound (z : Bool) : atBaseline d s P w z ≤ max 2 s := by
    cases hz : P.start z with
    | report b =>
      rw [guess_value d s hw z b hz]
      exact le_max_left _ _
    | probe =>
      rw [abstain_value d s hw z hz (fun y => forced_abstention d s hp hs _ (hP z hz y))]
      exact le_max_right _ _
  rw [value_eq]
  linarith only [bound false, bound true]

/-- A strict loss under every allowed profile, even if the circuit anticipates
replanning. The same committed policy beats all conditional maximizers. -/
theorem strict_loss (hp : p ≤ 1) (hs : lower p * d.val < s)
    (hbetter : max 2 s < p * d.val) (hP : Replans d s p P) (hw : Global p w) :
    value d s P w < value d s (commit d s p) w := by
  exact lt_of_le_of_lt (replan_cap d s hp hs hP hw)
    (lt_of_lt_of_le hbetter ((le_max_right _ _).trans (commit_guarantee d s hw)))

theorem anticipate_replans (hp : p ≤ 1) : Replans d s p (anticipate d s p) := by
  intro z _ y a
  have he : (anticipate d s p).reply z y = reconsider d s p := by
    unfold anticipate
    cases hr : reconsider d s p with
    | abstain => rfl
    | follow => simp only [reduceCtorEq, ↓reduceIte]; split <;> rfl
    | reverse => unfold reconsider at hr; split at hr <;> contradiction
  rw [he]
  exact reconsider_best d s hp a

private theorem lower_le (hp₀ : 0 ≤ p) (hp : p ≤ 1) : lower p ≤ p := by
  unfold lower
  split
  · exact hp₀
  · rename_i h
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 4 * p - 1 by linarith)]

def replanValue (p : ℚ) : ℚ :=
  if lower p * d.val < s then max 2 s else max (max 2 s) (p * d.val)

/-- The same profile supplies both upper bounds. The anticipating policy
attains the best guarantee compatible with optimizing at every reply. -/
theorem replan_optimal (hp₀ : 0 ≤ p) (hp : p ≤ 1) :
    (∀ Q, Replans d s p Q →
      value d s Q (fun _ _ => leastFavorable p) ≤ replanValue d s p) ∧
    ∀ v, Global p v → replanValue d s p ≤ value d s (anticipate d s p) v := by
  by_cases hs : lower p * d.val < s
  · simp only [replanValue, anticipate, reconsider, ite_eq_left hs, ↓reduceIte]
    exact ⟨fun _ h => replan_cap d s hp hs h (constant_global (allowed_leastFavorable hp)),
      fun _ hw => (safe_value d s hw).ge⟩
  · simp only [replanValue, anticipate, reconsider, ite_eq_right hs, reduceCtorEq, ↓reduceIte]
    refine ⟨fun Q _ => policy_ceiling d s hp Q, ?_⟩
    intro v hv
    have hs' := (le_of_not_gt hs).trans
      (mul_le_mul_of_nonneg_right (lower_le hp₀ hp) (Nat.cast_nonneg _))
    split
    · rename_i hd
      rw [max_eq_right (max_le hd.le hs')]
      exact follow_guarantee d s hv
    · rename_i hd
      let Q : Policy := ⟨fun _ => .report false, fun _ _ => .follow⟩
      have hg (z : Bool) : atBaseline d s Q v z = 2 := guess_value d s hv z false rfl
      change _ ≤ value d s Q v
      rw [value_eq, hg, hg, max_eq_left (hs'.trans (le_of_not_gt hd)),
        max_eq_left (le_of_not_gt hd)]
      norm_num

/-- Exactly when conditional optimization reduces the ex ante guarantee. -/
theorem loss_iff :
    replanValue d s p < max (max 2 s) (p * d.val) ↔
      lower p * d.val < s ∧ max 2 s < p * d.val := by
  unfold replanValue
  split <;> simp_all

end Rati.Physics.Reconsideration
