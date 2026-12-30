/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionQuery

/-!
# Pricing the formation of a reusable concept

A concept is a restricted source of candidates. Its prior and posterior
mass determine the exact savings per use. A preparation cost can be paid
once across repeated uses. Restricting a prior by rejection incurs an
additional price on each draw.
-/

noncomputable section
namespace Rati.SLT.Disclosure

namespace Search

variable {z : Pay}

/-- The unnormalized evidence contributed by a region, including its
initial mass. The whole model remains a possible choice. -/
structure Concept (z : Pay) where
  mass : Pay
  law : Evidence mass
  part : ∀ n, mass n ≤ z n

def full (h : Evidence z) : Concept z := ⟨z, h, fun _ => le_rfl⟩

namespace Concept

variable (u : Concept z)

def share (n : ℕ) := u.mass n / z n

def prior := u.share 0

include u in
theorem whole_pos (n : ℕ) : 0 < z n := (u.law.pos n).trans_le (u.part _)

theorem share_pos (n : ℕ) : 0 < u.share n := div_pos (u.law.pos n) (u.whole_pos n)

theorem share_le (n : ℕ) : u.share n ≤ 1 := (div_le_one (u.whole_pos n)).mpr (u.part n)

theorem prior_pos : 0 < u.prior := u.share_pos 0

theorem ratio (n : ℕ) : effort u.mass n * u.share n = effort z n * u.prior := by
  have := (u.law.pos n).ne'
  have := (u.whole_pos 0).ne'
  unfold effort prior share
  field_simp

theorem floor (n : ℕ) : u.prior * effort z n ≤ effort u.mass n := by
  rw [mul_comm, ← u.ratio]
  exact mul_le_of_le_one_right (u.law.effort_pos _).le (u.share_le _)

/-- Exactly when a cost paid once improves the total expected work for
k uses at this horizon, assuming subsequent local draws cost one. -/
theorem reuse_iff (n k : ℕ) (setup : ℝ) :
    setup + k * effort u.mass n < k * effort z n ↔
      setup * u.share n < k * effort z n * (u.share n - u.prior) := by
  rw [← mul_lt_mul_iff_left₀ (u.share_pos n), add_mul, mul_assoc (k:ℝ), u.ratio]
  ring_nf
  constructor <;> intro a <;> linarith

theorem helpful (n : ℕ) : effort u.mass n < effort z n ↔ u.prior < u.share n := by
  have hp : 0 < effort z n := div_pos (u.whole_pos _) (u.whole_pos _)
  rw [← mul_lt_mul_iff_left₀ (u.share_pos n), u.ratio, mul_lt_mul_iff_right₀ hp]

/-- The true cost of one local query when it has to be obtained from
independent global draws by discarding nonmembers. -/
theorem rejection (n : ℕ) :
    effort u.mass n / u.prior = effort z n / u.share n := by
  rw [div_eq_div_iff u.prior_pos.ne' (u.share_pos n).ne', u.ratio]

end Concept

variable {I : Type*}

/-- New draws may be chosen from different concepts after any failures.
The Boolean determines whether membership is obtained by rejection. -/
def library (A : I → Concept z) (n : ℕ) (reject : Bool) : Source I where
  prob i := ((A i).law.oracle n).prob ()
  price i := if reject then (A i).prior⁻¹ else 1
  unit i := ((A i).law.oracle n).unit ()
  nonneg i := by
    split
    · exact (inv_pos.mpr (A i).prior_pos).le
    · exact zero_le_one

theorem library_bound (A : I → Concept z) {n : ℕ} {reject : Bool} {C B : ℝ}
    (hc : 0 < C) (low : ∀ i, C ≤ (library A n reject).price i * effort (A i).mass n)
    (plan : (library A n reject).Can B) : C ≤ B := by
  refine (library A n reject).necessary (fun i => ?_) hc plan
  have a := (A i).law.pos n
  have b := (A i).law.pos 0
  change C * ((A i).mass n / (A i).mass 0) ≤ _
  have h := low i
  rw [effort, ← mul_div_assoc, le_div_iff₀ a] at h
  rwa [← mul_div_assoc, div_le_iff₀ b]

theorem paid_bound (h : Evidence z) (A : I → Concept z) (n : ℕ) {B : ℝ}
    (plan : (library A n true).Can B) : effort z n ≤ B := by
  refine library_bound A (h.effort_pos _) (fun i => ?_) plan
  change effort z n ≤ (A i).prior⁻¹ * effort (A i).mass n
  rw [mul_comm, ← div_eq_mul_inv, (A i).rejection]
  exact le_div_self (h.effort_pos n).le ((A i).share_pos n) ((A i).share_le n)

theorem native_bound (h : Evidence z) {A : I → Concept z} {δ B : ℝ} {n : ℕ}
    (hd : 0 < δ) (mass : ∀ i, δ ≤ (A i).prior)
    (plan : (library A n false).Can B) : δ * effort z n ≤ B := by
  refine library_bound A (mul_pos hd (h.effort_pos _)) (fun i => ?_) plan
  change _ ≤ 1 * effort (A i).mass n
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right (mass i) (h.effort_pos _).le).trans ((A i).floor _)

theorem finite_library [Finite I] [Nonempty I] (h : Evidence z) (A : I → Concept z) :
    ∃ δ > (0:ℝ), ∀ n B, (library A n false).Can B → δ * effort z n ≤ B := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j => (A j).prior) Finset.univ_nonempty
  exact ⟨_, (A i).prior_pos, fun _ _ => native_bound h (A i).prior_pos
    (fun j => hi j (Finset.mem_univ _))⟩

end Search

end Rati.SLT.Disclosure
