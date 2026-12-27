/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelSpectrum
import Rati.Condensation.ParityParallelLaws

/-!
# Which private events affect the budget region at one noise?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}

theorem entry_mark (p q : ℝ) : entry p (1-q) 1 + entry p q 0 = side p q := by
  rw [entry,entry,side,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [mix,mul_one,mul_zero,add_zero,zero_add]
  rw [show (1-p)*(1-q)+p = 1-(1-p)*q by ring,show 1-p+p*(1-q) = 1-p*q by ring]
  ring

theorem entry_merge (n : Noise) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    entry n.p (q+s) (r+t) ≤ entry n.p q r + entry n.p s t := by
  have p := n.pos
  have small : 0 < 1-n.p := by linarith only [n.small]
  have e (a b c d : ℝ) : mix n.p (a+c) (b+d) = mix n.p a b + mix n.p c d := by
    unfold mix
    ring
  have u : 0 ≤ mix n.p q r := by unfold mix; positivity
  have v : 0 ≤ mix n.p r q := by unfold mix; positivity
  have w : 0 ≤ mix n.p s t := by unfold mix; positivity
  have z : 0 ≤ mix n.p t s := by unfold mix; positivity
  rw [entry,e,e,entry,entry]
  linarith only [negMulLog_merge u w,negMulLog_merge v z]

theorem side_le_reveal (n : Noise) (a : CanReveal μ q r) :
    side n.p q ≤ revealPrice n.p q r ∧ side n.p r ≤ revealPrice n.p q r := by
  obtain ⟨x,k⟩ := event_bounds a.1
  obtain ⟨y,h⟩ := event_bounds a.2.1
  have u := entry_merge n (sub_nonneg.mpr k) (sub_nonneg.mpr h) le_rfl y
  have v := entry_merge n (sub_nonneg.mpr k) (sub_nonneg.mpr h) x le_rfl
  rw [add_zero,sub_add_cancel,entry_comm _ 0 r] at u
  rw [sub_add_cancel,add_zero,entry_comm _ 1 (1-r)] at v
  rw [← entry_mark,← entry_mark,revealPrice]
  constructor <;> linarith only [u,v]

/-- The part of the event spectrum that is visible at a given noise. -/
def Visible (n : Noise) (μ : Law U) (q : ℝ) :=
  Weak.HasEvent μ q ∧ side n.p q < binEntropy n.p

theorem Visible.unit (a : Visible n μ q) : q ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨b,c⟩ := event_bounds a.1
  exact ⟨b,c.lt_of_ne fun e => a.2.ne (e.symm ▸ side_one _)⟩

/-- One side of a low-price message can use only visible events. -/
theorem visible_reveal {W : Type} [Fintype W] {σ : Law W}
    (h : ∀ q, Visible n μ q → Weak.HasEvent σ q)
    (a : CanReveal μ q r) (cheap : revealPrice n.p q r < binEntropy n.p) : CanReveal σ q r :=
  ⟨h q ⟨a.1,(side_le_reveal n a).1.trans_lt cheap⟩,
    h r ⟨a.2.1,(side_le_reveal n a).2.trans_lt cheap⟩,a.2.2⟩

variable {W Z : Type} [Fintype W] [Fintype Z]
  {σ : Law W} {τ : Law Z}

/-- A finite, exact comparison at one noise. Only events strictly
cheaper than the entire bit have to be supplied. -/
theorem visible_iff : Reproduces n μ ν σ τ ↔
    (∀ q, Visible n μ q → Weak.HasEvent σ q) ∧
    (∀ q, Visible n ν q → Weak.HasEvent τ q) := by
  have zero : side n.p 0 = 0 := by simp [side]
  have pos := zero.trans_lt (Diagonal.entropy_pos n)
  constructor
  · intro h
    have unit : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
    exact ⟨fun q a => ((fixed_region a.unit unit a.2 pos).mp
        (h _ (marks n a.1 (Weak.HasEvent.empty ν)))).1,
      fun r b => ((fixed_region unit b.unit pos b.2).mp
        (h _ (marks n (Weak.HasEvent.empty μ) b.1))).2⟩
  rintro ⟨l,k⟩ z ok
  obtain ⟨a,b,c,d,u,v,le⟩ := reveal_iff.mp ⟨z,ok,le_rfl⟩
  have low : 0 ≤ z.2.2 := (rect_nonneg n (sub_nonneg.mpr (event_bounds u.1).2)
    (sub_nonneg.mpr (event_bounds u.2.1).2) (sub_nonneg.mpr (event_bounds v.1).2)
    (sub_nonneg.mpr (event_bounds v.2.1).2)).trans le.2.2
  rcases lt_or_ge (revealPrice n.p a b) (binEntropy n.p) with x|high
  · rcases lt_or_ge (revealPrice n.p c d) (binEntropy n.p) with y|high
    · exact ⟨_,reveals n (visible_reveal l u x) (visible_reveal k v y),le⟩
    have nn := (side_nn n (event_bounds u.1)).trans ((side_le_reveal n u).1.trans le.2.1)
    refine ⟨_,marks n (Weak.HasEvent.empty σ) (Weak.HasEvent.full τ),?_⟩
    rw [markCosts,zero,side_one,joint_swap,joint_one]
    exact ⟨high.trans le.1,nn,low⟩
  have nn := (side_nn n (event_bounds v.1)).trans ((side_le_reveal n v).1.trans le.1)
  refine ⟨_,marks n (Weak.HasEvent.full σ) (Weak.HasEvent.empty τ),?_⟩
  rw [markCosts,zero,side_one,joint_one]
  exact ⟨nn,high.trans le.2.1,low⟩

private theorem small_events
    (test : ∀ q, q ∈ Icc (0 : ℝ) (1 / 2) → Weak.HasEvent μ q → Weak.HasEvent σ q) :
    Supplies μ σ := by
  intro q h
  have b := event_bounds h
  rcases le_total q (1 / 2) with a|a
  · exact test q ⟨b.1,a⟩ h
  simpa using (test (1-q) ⟨sub_nonneg.mpr b.2,by linarith only [a]⟩ h.compl).compl

/-- When every mark up to one half costs less than a whole bit, the
boundary of just this region determines both event spectra. -/
theorem Reproduces.supplies (h : Reproduces n μ ν σ τ)
    (high : side n.p (1 / 2) < binEntropy n.p) : Supplies μ σ ∧ Supplies ν τ := by
  have le {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (1 / 2)) : side n.p q < binEntropy n.p :=
    ((side_rises n).monotoneOn hq ⟨by norm_num,le_rfl⟩ hq.2).trans_lt high
  obtain ⟨a,b⟩ := visible_iff.mp h
  exact ⟨small_events (fun q k e => a q ⟨e,le k⟩),small_events (fun q k e => b q ⟨e,le k⟩)⟩

theorem reproduce_iff (high : side n.p (1 / 2) < binEntropy n.p) :
    Reproduces n μ ν σ τ ↔ Supplies μ σ ∧ Supplies ν τ :=
  ⟨fun h => h.supplies high,fun h => reproduce h.1 h.2 n⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
