/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDiagonal
import Rati.Condensation.ParityLocalRule

/-!
# The best ordered pair of tests on a common binary mask

Each flag may be any Boolean function of its own complete report.
Among these rules and the baseline, using the same probability on
the same bit twice suffices.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set Local TwoReader

variable {a b c d z : ℝ} (n : Noise)

/-- If the reply flag has the same probability on both parities,
it makes no difference to the joint cost. -/
theorem neutral (p a b c : ℝ) :
    Local.residual p a b c c = Local.residual p a b 0 0 := by
  have scale (s t u : ℝ) : rect p s t u u = u * rect p s t 1 1 := by
    simp only [rect,mul_one,one_mul,scale_pair,mul_comm (1-p) u,mul_comm p u]
    ring
  rw [Local.residual,Local.residual,scale _ _ c,scale _ _ (1-c),scale _ _ 0,sub_zero]
  ring

/-- Below half, a nonempty event can only have one probability.
We will use this simultaneously for all four conditional tests. -/
def Atom (z x : ℝ) : Prop :=
  x ∈ Icc (0 : ℝ) 1 ∧ (x ≤ 1/2 → x = 0 ∨ x = z) ∧ (1-x ≤ 1/2 → 1-x = 0 ∨ 1-x = z)

theorem Atom.compl (hx : Atom z a) : Atom z (1-a) := by
  refine ⟨⟨sub_nonneg.mpr hx.1.2,sub_le_self _ hx.1.1⟩,hx.2.2,?_⟩
  rw [sub_sub_cancel]
  exact hx.2.1

theorem atom (μ : Law Bool) (u : Bool → Bool) :
    Atom (min (μ.p true) (μ.p false)) (μ.mass u true) := by
  have sum : μ.p true + μ.p false = 1 := by simpa using μ.p.sum_eq_one
  have pos := μ.pos true
  have neg := μ.pos false
  have at_t : Atom (min (μ.p true) (μ.p false)) (μ.p true) := by
    refine ⟨⟨pos.le,by linarith⟩,fun h => Or.inr (min_eq_left (by linarith)).symm,
      fun h => Or.inr ?_⟩
    rw [min_eq_right (by linarith)]
    linarith
  have at_f := at_t.compl
  rw [show 1 - μ.p true = μ.p false by linarith] at at_f
  cases h : u true <;> cases k : u false
  · norm_num [Atom,Law.mass,h,k]
  · simpa [Law.mass,h,k] using at_f
  · simpa [Law.mass,h,k] using at_t
  · norm_num [Atom,Law.mass,h,k,sum]

private theorem one_side (ha : a ∈ Icc (0 : ℝ) 1)
    (b : side n.p a ≤ value n) : value n ≤ joint n.p a 0 := by
  have x := (first_spec n (mem n)).1.1
  exact ((le_value n (mem n)).mp le_rfl).trans
    (joint_lower n (mem n) (le_first n (mem n) ha b) x)

private theorem small (ha : Atom z a) (hb : Atom z b) (hc : Atom z c) (hd : Atom z d)
    (hs : a + b ≤ 1) (ht : c + d ≤ 1) : value n ≤ score n.p a b c d := by
  by_contra! cheap
  have x := ha.1.1
  have y := hb.1.1
  have u := hc.1.1
  have v := hd.1.1
  have k := small_first n x y hs u v ht
  have h := k.le.trans_lt cheap
  rw [Priority.cost,max_lt_iff,max_lt_iff] at h
  have ab : a+b ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg x y,hs⟩
  have cd : c+d ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg u v,ht⟩
  by_cases zero : a+b = 0
  · rw [zero,left_zero,joint_swap] at h
    exact h.2.not_ge (one_side n cd h.1.1.le)
  obtain ⟨l,r⟩ := marks_le n (mem n) ab cd h.1.2.le h.1.1.le
  have p := l.trans (first_cap n (mem n))
  have q := r.trans (second_cap n (mem n))
  have az : z ≤ a + b := by
    have pos := ab.1.lt_of_ne (Ne.symm zero)
    rcases ha.2.1 (by linarith) with ac|ac <;> rcases hb.2.1 (by linarith) with bc|bc <;>
      linarith
  have cases : c+d ≤ a+b ∨ c=d := by
    rcases hc.2.1 (by linarith) with cu|cu <;> rcases hd.2.1 (by linarith) with dv|dv
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (cu.trans dv.symm)
  rcases cases with le|eq
  · exact h.2.not_ge (((le_value n (mem n)).mp le_rfl).trans
      (joint_lower n (mem n) l (le.trans l)))
  have base := (small_first n x y hs (le_refl (0 : ℝ)) (le_refl 0) (by norm_num)).2.2
  rw [add_zero] at base
  rw [score,eq,neutral] at cheap
  exact (max_lt_iff.mp cheap).2.not_ge ((one_side n ab h.1.2.le).trans base)

theorem score_lower (ha : Atom z a) (hb : Atom z b) (hc : Atom z c) (hd : Atom z d) :
    value n ≤ score n.p a b c d := by
  rcases le_total (a+b) 1 with hs|hs
  · rcases le_total (c+d) 1 with ht|ht
    · exact small n ha hb hc hd hs ht
    rw [← score_compl]
    exact small n ha hb hc.compl hd.compl hs (by linarith)
  have k := large_first n ha.1 hb.1 hs hc.1 hd.1
  have e : 1-a+(1-b) ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg ha.compl.1.1 hb.compl.1.1,by linarith⟩
  by_contra! cheap
  have h := k.le.trans_lt cheap
  rw [Priority.cost,max_lt_iff,max_lt_iff] at h
  exact h.2.not_ge (one_side n e h.1.2.le)

/-- The converse only prescribes the shared partition. It allows
any private records, output alphabet, and hidden extension. -/
theorem test_lower {E : Type} [Fintype E] {μ : Law Bool} {ρ : Law E}
    {proj : E → World Bool Bool} {Y : Finset Bool → Type} {A : (B : Finset Bool) → E → Y B}
    (u v : Bool × Bool → Bool) (push : ρ.Push (law n μ μ) proj)
    (dec : Decodes (fun i => obs i ∘ proj) A)
    (same : ∀ i j, A Finset.univ i = A Finset.univ j ↔ flags u v (proj i) = flags u v (proj j)) :
    value n ≤ worst ρ (fun i => obs i ∘ proj) A := by
  apply le_trans _ (TwoReader.lower ρ dec)
  rw [objective_eq push same,axis_eq]
  simp only [rate_ofMask,onBit]
  exact score_lower n (atom μ _) (atom μ _) (atom μ _) (atom μ _)

/-- One common positive bias realizes any strict improvement. -/
theorem realize (lt : value n < n.target) :
    ∃ μ : Law Bool, worst (law n μ μ) obs (raw obs (priority id id)) = value n := by
  have positive := (first_zero n).symm.trans_lt (first_strict n (start_mem n) (mem n) (pos n))
  let μ := coin _ positive (first_spec n (mem n)).1.2
  refine ⟨μ,?_⟩
  rw [Priority.worst_eq,μ.push_id]
  exact at_value n (lt.trans_le (min_le_left _ _))

/-- All scores with a common binary law and arbitrary Boolean tests.
The first test has priority. Swapping the readers just swaps the tests. -/
def testScores : Set ℝ :=
  {t | ∃ (μ : Law Bool) (u v : Bool × Bool → Bool),
    worst (law n μ μ) obs (raw obs (flags u v)) = t}

/-- With the old solution also available, the equal-mark pin is exact
for all tests on two independent copies of any one binary law. -/
theorem minimum : IsLeast (insert n.target (testScores n)) (value n) := by
  constructor
  · rcases (le_target n).eq_or_lt with eq|lt
    · exact Or.inl eq
    obtain ⟨μ,e⟩ := realize n lt
    let u := fun i : Bool × Bool => i.1 && i.2
    have same : flags u u = priority id id := by
      funext w
      simp [priority,flag,Masks.reply,flags,Local.reply,u,Bool.and_assoc]
    exact Or.inr ⟨μ,u,u,by rw [same]; exact e⟩
  rintro t (rfl|⟨μ,u,v,rfl⟩)
  · exact le_target n
  rw [Local.worst_eq]
  exact score_lower n (atom μ _) (atom μ _) (atom μ _) (atom μ _)

theorem improves_iff :
    (∃ t ∈ testScores n, t < n.target) ↔ value n < n.target := by
  constructor
  · rintro ⟨_,m,lt⟩
    exact ((minimum n).2 (Or.inr m)).trans_lt lt
  intro lt
  exact ⟨_,(show value n = n.target ∨ value n ∈ testScores n from (minimum n).1).resolve_left lt.ne,
    lt⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
