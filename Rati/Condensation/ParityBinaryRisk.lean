/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryForecast
import Rati.Condensation.ParitySymmetric

/-!
# Exactly which prediction errors are possible at the minimum?

All finite extensions, label types and decodable systems are allowed.
The targets are the two parities and the evidence is the shared
record alone. Each reader may optimize its own prediction.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority Priority.Diagonal TwoReader

namespace Binary

variable {n : Noise} {r : Bool → ℝ}

/-- Realized by some system of records at the common binary minimum. -/
def Attainable (n : Noise) (r : Bool → ℝ) : Prop :=
  ∃ (μ : Law Bool) (E : Type) (_ : Fintype E) (ρ : Law E) (proj : E → World Bool Bool)
      (Y : Finset Bool → Type) (a : (B : Finset Bool) → E → Y B),
    ρ.Push (law n μ μ) proj ∧ Decodes (fun i => obs i ∘ proj) a ∧
    worst ρ (fun i => obs i ∘ proj) a = commonValue Bool n.p ∧
    ρ.BayesErrors (fun j => parity j ∘ proj) (a Finset.univ) r

/-- All four profiles occur at the crossing. The marked branch
permits one extra gain on either side, but never on both. -/
def Profile (n : Noise) (r : Bool → ℝ) :=
  let e := baseError n.p (bias n)
  let t := bonus n.p (bias n)
  (n.p ≤ crossing.p ∧ ∀ j, r j = n.p / 2) ∨
  (crossing.p ≤ n.p ∧ ((∀ j, r j = e) ∨ ∃ j, r j = e ∧ r (!j) = e - t))

theorem Optimal.profile {μ : Law Bool} {E S : Type} [Fintype E] {ρ : Law E}
    {proj : E → World Bool Bool} {s : E → S} (push : ρ.Push (law n μ μ) proj)
    (opt : Optimal n μ proj s) (a : ρ.BayesErrors (fun j => parity j ∘ proj) s r) :
    Profile n r := by
  rcases opt with ⟨low,g⟩|⟨high,i,h,m,b,e⟩
  · exact Or.inl ⟨low,fun j => congrFun (a.unique (g.predict push).errors) j⟩
  refine Or.inr ⟨high,?_⟩
  rw [a.unique (errors high push h e)]
  by_cases d : m = .opposite
  · right
    exact ⟨b,by cases b <;> simp [forecast,d]⟩
  left
  simp [forecast,d]

private theorem realize {μ : Law Bool} {S : Type} {s : World Bool Bool → S}
    (opt : Optimal n μ id s) (a : (law n μ μ).BayesErrors parity s r) : Attainable n r := by
  have h := (binary_shared_iff (law n μ μ).push_id (s := s)).mpr opt
  refine ⟨μ,_,inferInstance,law n μ μ,id,_,raw obs s,(law n μ μ).push_id,
    raw_decodes _ _,(raw_worst _ _ _).trans h,?_⟩
  exact a.same (fun w z => by simp [raw])

/-- Every entry is already realized without extending the report table. -/
theorem Profile.realize (p : Profile n r) : Attainable n r := by
  let μ := coin _ (bias_mem n).1 (bias_mem n).2
  let i : Report := (true,true)
  have face : μ.p i.2 = bias n := rfl
  have marks (high : crossing.p ≤ n.p) (m : Mode) (b : Bool)
      (a : ∀ j, r j = forecast n m (j ^^ b)) : Attainable n r := by
    let s := announce i m ∘ turn b
    have same (w z) : s w = s z ↔
        announce i m (turn b (id w)) = announce i m (turn b (id z)) := Iff.rfl
    have k : Optimal n μ id s := Or.inr ⟨high,i,face,m,b,same⟩
    rw [funext a]
    exact Binary.realize k (errors high (law n μ μ).push_id face same)
  rcases p with ⟨low,h⟩|⟨high,h|⟨b,l,u⟩⟩
  · have g : GateShared (U := Bool) (V := Bool) id (gate true ∘ bits) :=
      ⟨true,fun _ _ => Iff.rfl⟩
    rw [funext h]
    exact Binary.realize (Or.inl ⟨low,g⟩) (g.predict (law n μ μ).push_id).errors
  · exact marks high .both false (fun j => by simp [h,forecast])
  apply marks high .opposite b
  intro j
  by_cases e : j = b
  · simpa [e,forecast] using l
  have d := Bool.eq_not_of_ne e
  cases b <;> simpa [d,forecast] using u

/-- A cost-optimal marked record with a single user predicts strictly
worse than the midpoint of copying the other bit and tossing a fair coin. -/
theorem Profile.above_midpoint (h : Profile n r) (high : crossing.p < n.p) (j : Bool) :
    (n.p + 1 / 2) / 2 < r j := by
  have a := worse_than_midpoint high.le
  have b := bonus_pos n
  rcases h with ⟨lo,_⟩|⟨_,k|⟨i,k,l⟩⟩
  · exact (high.not_ge lo).elim
  · rw [k]
    linarith only [a,b]
  cases i <;> cases j <;> simp only [Bool.not_false,Bool.not_true] at l <;>
    linarith only [a,b,k,l]

end Binary

/-- Exact image of the set of minimizing systems under optimal
individual decoding, including both orientations and the tie. -/
theorem binary_forecasts (n : Noise) (r : Bool → ℝ) :
    Binary.Attainable n r ↔ Binary.Profile n r := by
  refine ⟨?_,Binary.Profile.realize⟩
  rintro ⟨_,_,_,_,_,_,_,push,dec,opt,e⟩
  exact ((binary_records_iff push dec).mp opt).1.profile push e

end Rati.Condensation.NoisyParity.Masks
