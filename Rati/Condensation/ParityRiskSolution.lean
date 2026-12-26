/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiskPin
import Rati.Condensation.ParityOnset

/-!
# Every optimal shared record has one of two Bayes error profiles

These risks use the original bit as target and the shared label alone
as evidence. The same decoder works for both targets.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Risk
open Real Set Priority Weak Rati.Learning

open TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {u : Bool × U → Bool} {v : Bool × V → Bool} {n : Noise} {q r : ℝ}
variable {S E : Type} [Fintype E] {ρ : Law E} {proj : E → World U V} {s : E → S}

private theorem ordered {f : World U V → S} (hi : star.p ≤ n.p)
    (ord : InOrder n (Axis.ofMask μ) (Axis.ofMask ν) f) :
    (law n μ ν).Predicts parity f (pinned n) := by
  obtain ⟨a,b,rates,same⟩ := ord
  obtain ⟨p,e,_⟩ := (pinScore_pinned n hi).biases
  simp only [Local.rate_ofMask] at rates
  have aligned : ∃ z, Marks μ a z (first n) ∧ Marks ν b z (second n) := by
    rcases rates with ⟨l,r,h,k⟩|⟨l,r,h,k⟩
    · exact ⟨true,by rintro (_|_) <;> [exact l; exact r], by rintro (_|_) <;> [exact h; exact k]⟩
    exact ⟨false,by rintro (_|_) <;> [exact r; exact l], by rintro (_|_) <;> [exact k; exact h]⟩
  obtain ⟨z,l,h⟩ := aligned
  exact (both n l h p.le (p.trans e).le (readable hi)).same (fun w t => (same w t).symm)

variable (push : ρ.Push (law n μ ν) proj)
include push

/-- Output positions follow priority order. The two original readers
may be interchanged. -/
theorem from_flags (hi : star.p ≤ n.p) (g : PinnedShared n μ ν proj s) :
    ρ.Predicts (fun i => parity i ∘ proj) s (pinned n) ∨
    ρ.Predicts (fun i => parity i ∘ proj) s (fun i => pinned n (!i)) := by
  obtain ⟨f,l|r,rfl⟩ := g
  · exact Or.inl ((ordered hi l).pull push)
  obtain ⟨d,h⟩ := (ordered hi r).pull (push.comp (swap_push n μ ν))
  right
  refine ⟨d,fun i => ?_⟩
  cases i
  · exact h true
  exact h false

/-- The solution across the whole noise interval, with all private
masks, all exactly decodable records and all finite extensions. -/
theorem optimal {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (opt : worst ρ (fun i => obs i ∘ proj) a = optimum n) :
    let P := ρ.Predicts (fun i => parity i ∘ proj) (a Finset.univ)
    (n.p ≤ star.p ∧ P (fun _ => n.p / 2)) ∨
      (star.p ≤ n.p ∧ (P (pinned n) ∨ P (fun i => pinned n (!i)))) := by
  rcases (((fullSolution n).2 push dec).mp opt).1 with ⟨lo,g⟩|⟨hi,f⟩
  · exact Or.inl ⟨lo,g.predict push⟩
  exact Or.inr ⟨hi,from_flags push hi f⟩

omit push in
/-- Both optimal prediction errors at the start of the flag branch. -/
theorem at_crossing :
    pinned crossingNoise false ∈ Ioo (0.394278941685 : ℝ) 0.394278941686 ∧
    pinned crossingNoise true ∈ Ioo (0.391028458078 : ℝ) 0.391028458079 := by
  have p := Trial.peak_precise.2
  obtain ⟨q,r⟩ := Trial.peak_marks_precise
  have c : 1 - 2*star.p ∈ Icc (0.68208863425176768 : ℝ) 0.68208863425176769 := by
    constructor <;> linarith only [p.1,p.2]
  have a : 1 - star.p ∈ Icc (0.84104431712588384 : ℝ) 0.84104431712588385 := by
    constructor <;> linarith only [p.1,p.2]
  have prod {x y l h u v : ℝ} (i : x ∈ Icc l h) (j : y ∈ Icc u v) (m : 0 ≤ l) (t : 0 ≤ u) :
      x*y ∈ Icc (l*u) (h*v) :=
    ⟨mul_le_mul i.1 j.1 t (m.trans i.1),mul_le_mul i.2 j.2 (t.trans j.1) ((m.trans i.1).trans i.2)⟩
  have qr := prod (prod a q (by norm_num) (by norm_num)) r (by norm_num) (by norm_num)
  have cq := prod c q (by norm_num) (by norm_num)
  have cr := prod c r (by norm_num) (by norm_num)
  rw [pinned,first,second,crossing_marks.1,crossing_marks.2,
    (formula _ _ _).1,(formula _ _ _).2,show crossingNoise.p = star.p from rfl]
  constructor <;> constructor <;>
    linarith only [q.1,q.2,r.1,r.2,qr.1,qr.2,cq.1,cq.2,cr.1,cr.2]

omit push in
theorem above_floor (hi : star.p ≤ n.p) (i : Bool) : 0.391 < pinned n i := by
  have m : 0.391 < pinned crossingNoise i := by
    cases i <;> linarith only [at_crossing.1.1,at_crossing.2.1]
  rcases hi.eq_or_lt with h|h
  · have e : n = crossingNoise := by
      cases n
      unfold crossingNoise
      congr 1
      exact h.symm
    rwa [e]
  exact m.trans (rises (n := crossingNoise) le_rfl h i)

/-- A lower bound that only needs the flip probability and optimality.
The private slots play no role in the prediction. -/
theorem error_jump {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (high : star.p < n.p) (dec : Decodes (fun i => obs i ∘ proj) a)
    (opt : worst ρ (fun i => obs i ∘ proj) a = optimum n) (i : Bool) (d : Y Finset.univ → Bool) :
    0.391 < ρ.error (parity i ∘ proj) (a Finset.univ) d := by
  rcases optimal push dec opt with ⟨lo,_⟩|⟨hi,⟨_,u⟩|⟨_,u⟩⟩
  · exact False.elim (high.not_ge lo)
  · exact (above_floor hi i).trans_le ((u i).2 d)
  exact (above_floor hi (!i)).trans_le ((u i).2 d)

omit push in
/-- Two optimal encodings on the same experiment, with a gap of
over 31 percentage points in prediction error for each target. -/
theorem same_source :
    ∃ (α : Law (Option Bool)) (g : World (Option Bool) (Option Bool) → Bool)
      (s : World (Option Bool) (Option Bool) → Bool × Bool),
      let ρ₀ := law crossingNoise α α
      worst ρ₀ obs (raw obs g) = optimum crossingNoise ∧
      worst ρ₀ obs (raw obs s) = optimum crossingNoise ∧
      ∃ d, ∀ i, ρ₀.error (parity i) g d < 0.08 ∧ ∀ f, 0.391 < ρ₀.error (parity i) s f := by
  obtain ⟨α,g,t,x,y,G,F⟩ := crossing_pair
  have push := (law crossingNoise α α).push_id
  obtain ⟨d,b⟩ := G.predict push
  refine ⟨α,g,t,x,y,d,fun i => ⟨?_,fun f => ?_⟩⟩
  · exact (b i).1.trans_lt (by unfold crossingNoise; dsimp; linarith only [Trial.peak_short.2.2])
  rcases from_flags push le_rfl F with ⟨_,a⟩|⟨_,a⟩
  · exact (above_floor (n := crossingNoise) le_rfl i).trans_le ((a i).2 f)
  exact (above_floor (n := crossingNoise) le_rfl (!i)).trans_le ((a i).2 f)

end Rati.Condensation.NoisyParity.Masks.Risk
