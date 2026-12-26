/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryEdge

/-!
# Sharp onset of savings with identical binary masks

The improving set is a single open interval, even with arbitrary hidden
randomness and shared records. The ordered-test root bounds the onset
from above.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

variable {n m : Noise}

/-- If a law offers an admissible record with a frequent label,
the noise is at least the common binary boundary. -/
theorem binary_lower (h : Rise.Window n)
    {μ : Law Bool} {E S : Type} [Fintype E] {ρ : Law E} {proj : E → World Bool Bool}
    {s : E → S} (push : ρ.Push (law n μ μ) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ n.target)
    (heavy : Rise.Heavy n ρ s) : binaryOnset ≤ n.p := by
  by_contra! low
  have up : n.p < binaryEdge.p := low
  have g := near_crossing binaryOnset_bounds.1.le binaryEdge_lt.le
  have k := Rise.transfer h g up.le push cheap heavy
  have a := common_le Bool le_rfl (Rise.move_push push binaryEdge)
    (raw_decodes (fun i => obs i ∘ proj) s)
  rw [raw_worst,binary_no_saving (n := binaryEdge) le_rfl] at a
  linarith only [a,k,cheap,near_strict up binaryEdge_lt.le]

private theorem read_binary {μ : Law Bool}
    (h : Rise.Window n) (matchAt : Table.contender n.p μ.p μ.p) :
    ∃ (E : Type) (_ : Fintype E) (ρ : Law E) (proj : E → World Bool Bool)
      (S : Type) (s : E → S), ρ.Push (law n μ μ) proj ∧
      objective ρ (fun i => obs i ∘ proj) s ≤ n.target ∧ Rise.Heavy n ρ s := by
  rw [← show μ.mass id = μ.p from funext μ.push_id] at matchAt
  exact Table.heavy_of_contender (μ := μ) (ν := μ)
    (Function.Embedding.refl Bool) (Function.Embedding.refl Bool) matchAt h

/-- One positive common bias, one extension conditional on the
reports and a single shared record work from the tie through 0.16011. -/
theorem binary_witness :
    ∃ (μ : Law Bool) (E : Type) (_ : Fintype E) (ρ : Law E)
      (proj : E → World Bool Bool) (S : Type) (s : E → S)
      (push : ρ.Push (law binaryEdge μ μ) proj),
      Rise.Heavy binaryEdge ρ s ∧
      objective ρ (fun i => obs i ∘ proj) s = binaryEdge.target ∧
      ∀ m : Noise, m.p ∈ Icc binaryOnset 0.16011 →
        objective (Rise.move push m) (fun i => obs i ∘ proj) s +
          (m.target - binaryEdge.target) / 20 ≤ m.target := by
  obtain ⟨μ,matchAt⟩ := binary_contender
  have h := near_crossing binaryOnset_bounds.1.le binaryEdge_lt.le
  obtain ⟨E,inst,ρ,proj,S,s,push,c,f⟩ :=
    read_binary h matchAt
  have a := common_le Bool le_rfl push (raw_decodes (fun i => obs i ∘ proj) s)
  rw [raw_worst,binary_no_saving (n := binaryEdge) le_rfl] at a
  refine ⟨μ,E,inst,ρ,proj,S,s,push,f,le_antisymm c a,?_⟩
  intro m hm
  have g := near_crossing (binaryOnset_bounds.1.le.trans hm.1) hm.2
  linarith only [Rise.transfer h g hm.1 push c f,c]

theorem binary_saving {m : Noise} (h : m.p ∈ Icc binaryOnset 0.16011) :
    (m.target - binaryEdge.target) / 20 ≤ m.target - commonValue Bool m.p := by
  obtain ⟨_,_,_,_,proj,_,s,push,_,_,all⟩ := binary_witness
  have a := common_le Bool le_rfl (Rise.move_push push m)
    (raw_decodes (fun i => obs i ∘ proj) s)
  rw [raw_worst] at a
  linarith only [a,all m h]

/-- The sharp threshold allows arbitrary finite records and
extensions, with only the common binary distribution prescribed
up to its bias. It includes the possibility of changing that bias. -/
theorem binary_helps_iff (n : Noise) :
    commonValue Bool n.p < n.target ↔ binaryOnset < n.p := by
  refine ⟨fun h => binaryOnset_lt (mem_binaryWins.mpr h),fun high => ?_⟩
  rcases le_or_gt n.p 0.16011 with hi|large
  · have strict := near_strict (n := binaryEdge) high hi
    linarith only [strict,binary_saving ⟨high.le,hi⟩]
  apply common_lt_of_diagonal
  exact (Diagonal.bracket.2.trans (by norm_num [Diagonal.hi] : (Diagonal.hi : ℝ) < 0.16011)).trans
    large

theorem binary_interval : binaryWins = Ioo binaryOnset (1/2) := by
  ext p
  constructor
  · exact fun hp => ⟨binaryOnset_lt hp,hp.1.2⟩
  intro hp
  let n : Noise := ⟨p,binaryEdge.pos.trans hp.1,hp.2⟩
  exact mem_binaryWins.mpr ((binary_helps_iff n).mpr hp.1)

theorem binary_equal_iff (n : Noise) :
    commonValue Bool n.p = n.target ↔ n.p ≤ binaryOnset :=
  ⟨fun e => le_of_not_gt fun h => ((binary_helps_iff n).mpr h).ne e,binary_no_saving⟩

/-- The same open interval, stated directly in terms of the existence
of a pair of independent masks with a common binary law. -/
theorem binary_canSave_iff (n : Noise) :
    (∃ μ : Law Bool, Weak.CanSave n μ μ) ↔ binaryOnset < n.p := by
  obtain ⟨μ,eq,low⟩ := common_minimum n Bool
  rw [← binary_helps_iff]
  constructor
  · rintro ⟨ν,k⟩
    exact (low _ ν le_rfl).trans_lt (fixed_lt_iff.mpr k)
  exact fun win => ⟨μ,fixed_lt_iff.mp (eq.trans_lt win)⟩

private theorem eq_edge (h : n.p = binaryOnset) : n = binaryEdge := by
  change n.p = binaryEdge.p at h
  generalize binaryEdge = k at *
  cases n
  cases k
  cases h
  rfl

/-- The optimal saving rises by at least one twentieth of the
increase in the gate budget, starting at the boundary itself. -/
theorem binary_growth (start : binaryOnset ≤ n.p) (up : n.p ≤ m.p) (cap : m.p ≤ 0.16011) :
    n.target - commonValue Bool n.p + (m.target - n.target) / 20 ≤
      m.target - commonValue Bool m.p := by
  rcases start.eq_or_lt with e|lt
  · rw [binary_no_saving e.ge,sub_self,zero_add,eq_edge e.symm]
    exact binary_saving ⟨start.trans up,cap⟩
  obtain ⟨μ,eq,_⟩ := common_minimum n Bool
  obtain ⟨_,_,low⟩ := common_minimum m Bool
  rw [← eq]
  exact (fixed_saving_growth (eq.trans_lt ((binary_helps_iff n).mpr lt)) up cap).trans
    (sub_le_sub_left (low _ μ le_rfl) _)

/-- Inside the bracket there is just one noise at which all binary
biases fail to save yet some bias has a frequent optimal label. -/
theorem binary_cutoff_iff (h : Rise.Window n) :
    n.p = binaryOnset ↔ commonValue Bool n.p = n.target ∧
      ∃ (μ : Law Bool) (E : Type) (_ : Fintype E) (ρ : Law E)
        (proj : E → World Bool Bool) (S : Type) (s : E → S),
        ρ.Push (law n μ μ) proj ∧ Rise.Heavy n ρ s ∧
          objective ρ (fun i => obs i ∘ proj) s = n.target := by
  constructor
  · intro e
    refine ⟨binary_no_saving e.le,?_⟩
    rw [eq_edge e]
    obtain ⟨μ,E,inst,ρ,proj,S,s,push,heavy,eq,_⟩ := binary_witness
    exact ⟨μ,E,inst,ρ,proj,S,s,push,heavy,eq⟩
  rintro ⟨eq,_,_,_,_,_,_,_,push,heavy,k⟩
  exact le_antisymm ((binary_equal_iff n).mp eq) (binary_lower h push k.le heavy)

end Rati.Condensation.NoisyParity.Masks
