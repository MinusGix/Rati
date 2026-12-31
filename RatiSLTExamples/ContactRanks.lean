/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.GroupLearning
import RatiSLT.Analytic.ReferenceDesign
import RatiSLTExamples.NormalCrossing

/-!
# Fixed cutoff and opposite endpoint behavior

Keep all local singularities and population losses, the width of each
comparison with the outside rival, and the distance to the whole group.
Vary only the dependence of the comparisons. A replicated regular
simplex in a hyperplane at distance `d` has prescribed radius from
the origin `s > d`. Its number of distinct vertices decides whether
permanence includes the endpoint.

All models are strictly misspecified normalized experiments with
normal-crossing minima. The two histories in `twins` use the very
same iid observations. With repeated noisy reports, the same pair
of models realizes two arbitrary nested questions. Their recovery
regions differ precisely at the two endpoints.
-/

noncomputable section
namespace Rati.SLT.NormalCrossing.ContactRanks

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Phase Signal Phase.Stream.LIL Penalty
open scoped ENNReal

variable {I J K : Type*}

section

variable {A : Type*} [Fintype A] [DecidableEq K] (e : A ↪ K)

private def pad (x : A → ℝ) (i : K) := ∑ j, if e j = i then x j else 0

private theorem at_pad (x : A → ℝ) (j : A) : pad e x (e j) = x j := by
  classical
  simp [pad,e.injective.eq_iff]

variable [Fintype K]

private theorem pad_dot (x y : A → ℝ) :
    ∑ i, pad e x i * pad e y i = ∑ j, x j * y j := by
  unfold pad
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  exact Finset.sum_congr rfl fun j _ => congrArg (x j * ·) (at_pad e y j)

private theorem pad_sum (x : A → ℝ) (F : ℝ → ℝ) :
    ∑ i, F (pad e x i) = Fintype.card K * F 0 + ∑ j, (F (x j) - F 0) := by
  have he : ∑ j, (F (x j) - F 0) = ∑ i, (F (pad e x i) - F 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (f :=
      fun i => F (pad e x i) - F 0),Finset.sum_map]
    · simp [at_pad]
    intro i _ hi
    have h0 : pad e x i = 0 :=
      Finset.sum_eq_zero fun j hj => ite_eq_right fun h => hi (Finset.mem_map.mpr ⟨j,hj,h⟩)
    rw [h0,sub_self]
  simp [he,Finset.sum_sub_distrib]

end

/-- The `none` coordinate is radial. Each ordered pair of vertices
indexes a tangential coordinate, repeated `t` times. -/
abbrev Slots (J : Type*) (t : ℕ) := Option (Fin t × J × J)

structure Spec (I J K : Type*) [Fintype J] where
  p : I → J
  onto : Surjective p
  count : 2 ≤ Fintype.card J
  d : ℝ
  s : ℝ
  pos : 0 < d
  gap : d < s
  t : ℕ
  copies : 0 < t
  slot : Slots J t ↪ K

def leaders [Fintype I] : Finset (Option I) :=
  Finset.univ.map ⟨some,Option.some_injective _⟩

@[simp] theorem some_mem [Fintype I] (i : I) : some i ∈ leaders := by simp [leaders]

@[simp] theorem none_out [Fintype I] : (none : Option I) ∉ leaders := by simp [leaders]

theorem representative [Fintype I] (a : ↥(leaders (I := I))) : ∃ i, a.val = some i := by
  obtain ⟨a,ha⟩ := a
  cases a with
  | none => exact (none_out ha).elim
  | some i => exact ⟨i,rfl⟩

def vertex [Fintype I] (a : ↥(leaders (I := I))) := (representative a).choose

theorem vertex_spec [Fintype I] (a : ↥(leaders (I := I))) :
    a.val = some (vertex a) := (representative a).choose_spec

theorem vertex_onto [Fintype I] : Surjective (vertex (I := I)) := by
  intro i
  exact ⟨⟨some i,some_mem i⟩, Option.some_injective _ (vertex_spec ⟨some i,some_mem i⟩).symm⟩

def shape (k : Penalty) (e : ℕ) : Option I → Shape
  | some _ => ⟨e+1,1,0⟩
  | none => match k with
    | .rlct => ⟨e,0,0⟩
    | .multiplicity => ⟨e,1,0⟩

def base (k : Penalty) (e : ℕ) (i : Option I) := (shape k e i).model.basin 0

theorem common (k : Penalty) (e : ℕ) (i j : Option I) :
    (base k e i).reference =ᵐ[q] (base k e j).reference := by
  filter_upwards [ae_first] with ⟨b,a⟩ hb
  change b = true at hb
  subst b
  exact congrArg log ((Signal.reference (shape k e i).model.geometry.zero 0 a).trans
    (Signal.reference (shape k e j).model.geometry.zero 0 a).symm)

def cutoff (k : Penalty) (d : ℝ) := (match k with
  | .rlct => (1/8 : ℝ)
  | .multiplicity => 1) / d

theorem cutoff_pos (k : Penalty) {d : ℝ} (hd : 0 < d) : 0 < cutoff k d := by
  cases k <;> exact div_pos (by norm_num) hd

namespace Spec

variable [Fintype J] (D : Spec I J K)

include D in
private theorem size : 1 < (Fintype.card J : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) D.count

/-- Number of copies of each of the two nonzero tangential entries
in a row. -/
def freq : ℝ := (Fintype.card J - 1 : ℝ) * D.t

def b := √((D.s ^ 2 - D.d ^ 2) / (2 * D.freq))

def r := 2 * Fintype.card J * D.t * D.b ^ 2

def τ := D.d ^ 2 - 2 * D.t * D.b ^ 2

theorem freq_pos : 0 < D.freq := mul_pos (sub_pos.mpr D.size) (by exact_mod_cast D.copies)

private theorem ratio_pos : 0 < (D.s ^ 2 - D.d ^ 2) / (2 * D.freq) :=
  div_pos (sub_pos.mpr (sq_lt_sq' (by linarith [D.pos,D.gap]) D.gap))
    (mul_pos two_pos D.freq_pos)

theorem r_pos : 0 < D.r :=
  mul_pos (mul_pos (mul_pos two_pos (zero_lt_one.trans D.size)) (by exact_mod_cast D.copies))
    (sq_pos_of_pos (sqrt_pos.mpr D.ratio_pos))

theorem diagonal : D.τ + D.r = D.s ^ 2 := by
  have h : 2 * D.freq * D.b ^ 2 = D.s ^ 2 - D.d ^ 2 := by
    rw [b,sq_sqrt D.ratio_pos.le,mul_div_cancel₀ _ (mul_pos two_pos D.freq_pos).ne']
  unfold freq at h
  unfold τ r
  linarith only [h]

theorem plane : D.τ + D.r / Fintype.card J = D.d ^ 2 := by
  have hn := (zero_lt_one.trans D.size).ne'
  unfold τ r
  field_simp
  ring

variable [DecidableEq J]

def edge (j k l : J) := (if j = k then D.b else 0) - if j = l then D.b else 0

def row (j : J) : Slots J D.t → ℝ
  | none => D.d
  | some (_,k,l) => D.edge j k l

private theorem edge_dot (j k : J) :
    ∑ a, ∑ b, D.edge j a b * D.edge k a b =
      2 * Fintype.card J * (if j = k then D.b ^ 2 else 0) - 2 * D.b ^ 2 := by
  simp only [edge,sub_mul,mul_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  split_ifs <;> ring

theorem dot (j k : J) :
    ∑ l, D.row j l * D.row k l = D.τ + if j = k then D.r else 0 := by
  simp only [Fintype.sum_option,Fintype.sum_prod_type,row,edge_dot,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,τ,r]
  split_ifs <;> ring

variable [DecidableEq K]

def code : Option I → K → ℝ
  | none => 0
  | some i => -pad D.slot (D.row (D.p i))

theorem contrast (i : I) : D.code none - D.code (some i) = pad D.slot (D.row (D.p i)) := by
  simp [code]

omit [DecidableEq K] in
private theorem edge_test (j : J) (F : ℝ → ℝ) :
    ∑ k, ∑ l, (F (D.edge j k l) - F 0) =
      (Fintype.card J - 1 : ℝ) * (F D.b + F (-D.b) - 2 * F 0) := by
  have h (k l : J) : F (D.edge j k l) - F 0 =
      (if j = k then F D.b - F 0 else 0) + (if j = l then F (-D.b) - F 0 else 0) -
      (if j = k then if j = l then F D.b + F (-D.b) - 2 * F 0 else 0 else 0) := by
    unfold edge
    split_ifs <;> simp
    ring
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.mem_univ,
    ↓reduceIte, mul_ite,mul_zero]
  ring

variable [Fintype K]

/-- The whole histogram of the row is independent of the number of
vertices as soon as the number of copies is matched. -/
theorem test (i : I) (F : ℝ → ℝ) :
    ∑ a, F (D.code (some i) a) = Fintype.card K * F 0 + (F (-D.d) - F 0) +
      D.freq * (F (-D.b) + F D.b - 2 * F 0) := by
  change ∑ a, (fun x => F (-x)) (pad D.slot (D.row (D.p i)) a) = _
  rw [pad_sum D.slot _ (fun x => F (-x)),Fintype.sum_option]
  simp only [Fintype.sum_prod_type,row]
  have he := D.edge_test (D.p i) (fun x => F (-x))
  simp only [neg_zero,neg_neg] at he ⊢
  rw [show ∑ _ : Fin D.t, (∑ k, ∑ l, (F (-D.edge (D.p i) k l) - F 0)) =
    D.t * ((Fintype.card J - 1 : ℝ) * (F (-D.b) + F D.b - 2 * F 0)) by
      rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]]
  unfold freq
  ring

abbrev Valid (c : ℝ) := ∀ i, Basin.Design.Admissible (D.code i) c

theorem valid [Finite I] : ∀ᶠ c : ℝ in atTop, D.Valid c := by
  simpa [Valid] using Basin.Design.available D.code (fun _ => 0)

variable [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
  (k : Penalty) (e : ℕ) {c : ℝ} (h : D.Valid c)

def family (i : Option I) : Basin (Basin.Design.law q K) :=
  Basin.Design.model (base k e i) (h i)

theorem normalized (i : Option I) (z) (hz : z ∈ (D.family k e h i).W) :
    (∀ x, 0 ≤ (D.family k e h i).p z x) ∧ (∑ x, (D.family k e h i).p z x) = 1 ∧
      ¬ ∀ x, ENNReal.ofReal ((D.family k e h i).p z x) = Basin.Design.law q K {x} := by
  have hp := Signal.nonneg (le_refl (0 : ℝ)) ((shape k e i).model.geometry.bounded z hz)
  have ht := Basin.Design.pmf (base k e i) (h i) hp (Signal.normalized _ _ _)
  exact ⟨ht.1,ht.2,Basin.Design.misspecified _ (h i) hz⟩

@[simp] theorem loss (i : Option I) :
    (D.family k e h i).loss = log 2 + (c + log (2 * Fintype.card K)) := by
  rw [family,Basin.Design.loss _ _ Integrable.of_finite,base,Model.loss,add_zero]

theorem lam (i : Option I) : (D.family k e h i).lam = (shape k e i).lam := rfl

theorem mult (i : Option I) : (D.family k e h i).m = (shape k e i).d + 2 := rfl

@[simp] theorem mean (i j : Option I) :
    (D.family k e h i).meanContrast (D.family k e h j) = 0 := by
  have hz : (base k e i).contrast (base k e j) =ᵐ[q] 0 :=
    (common k e i j).mono fun _ a => sub_eq_zero.mpr a
  rw [family,family,Basin.Design.mean_contrast _ _ _ _ Integrable.of_finite,
    Basin.meanContrast,integral_congr_ae hz]
  simp

theorem gram (i j : I) :
    let B := D.family k e h
    cross (Basin.Design.law q K) ((B none).refScore (B (some i)))
      ((B none).refScore (B (some j))) = D.τ + if D.p i = D.p j then D.r else 0 := by
  have hc (l : I) :=
    Basin.Design.difference _ _ (h none) (h (some l)) (common k e none (some l))
  exact (Basin.Design.paired (hc i) (hc j)).trans
    (by rw [D.contrast,D.contrast,pad_dot,D.dot])

theorem width (i : I) :
    (D.family k e h none).width (D.family k e h (some i)) = D.s := by
  rw [Basin.width_eq _ _ (Basin.Design.finite_moment _ _), D.gram k e h i i,
    ite_eq_left rfl,D.diagonal,sqrt_sq (D.pos.trans D.gap).le]

variable [Fintype I]

theorem geometry :
    Basin.groupWidth (D.family k e h) leaders none = D.d ∧
    Basin.groupRank (D.family k e h) leaders none = Fintype.card J := by
  let G := Basin.groupScores (D.family k e h) leaders none
  let ν := Basin.Design.law q K
  have hg (a b : ↥(leaders (I := I))) :
      cross ν (G a) (G b) = D.τ + if (D.p ∘ vertex) a = (D.p ∘ vertex) b then D.r else 0 := by
    unfold G Basin.groupScores
    rw [vertex_spec a,vertex_spec b]
    exact D.gram k e h _ _
  have hG (a) : Score ν (G a) :=
    (D.family k e h none).refScore_score (D.family k e h a) (Basin.Design.finite_moment _ _)
  have : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) D.count)
  obtain ⟨hw,hr⟩ := Hull.Blocks.distance_rank hG (D.onto.comp vertex_onto) D.r_pos hg
    (fun _ => Basin.Design.finite_moment _ _) (D.plane.symm ▸ sq_pos_of_pos D.pos)
  rw [D.plane] at hw
  exact ⟨(sq_eq_sq₀ (Hull.nonneg ν G) D.pos.le).mp hw,hr⟩

theorem leads (i : I) : k.Leads (D.family k e h) (some i) leaders := by
  refine ⟨some_mem i,fun a ha => ?_,fun j hj => ?_⟩
  · cases a with
    | none => exact (none_out ha).elim
    | some a => cases k <;> simp [peer,advantage,lam,mult,shape]
  cases j with
  | some j => exact (hj (some_mem j)).elim
  | none =>
    cases k <;> norm_num [favors_rlct,favors_multiplicity,lam,mult,shape,Shape.lam]

theorem critical (i : I) :
    k.groupCritical (D.family k e h) (some i) leaders none = cutoff k D.d := by
  rw [groupCritical,(D.geometry k e h).1]
  cases k <;> norm_num [cutoff,advantage,lam,mult,shape,Shape.lam]

theorem stable (i : I) (a : ℝ) :
    k.GroupStable (D.family k e h) (some i) leaders a ↔
      a < cutoff k D.d ∨ a = cutoff k D.d ∧ 5 ≤ Fintype.card J := by
  have he : k.groupChallengers (D.family k e h) (some i) leaders = {none} := by
    ext j
    cases j with
    | some j => simp [groupChallengers]
    | none =>
      cases k <;> simp [groupChallengers,(D.geometry _ e h).1,D.pos,peer,lam,shape,Shape.lam]
  simp [GroupStable,he,D.critical,(D.geometry k e h).2]

variable {Ω : Type*} (Xs : ℕ → Ω → Observation × Basin.Design.Mark K)
  {ω : Ω} {w : ℕ → Option I → ℝ} {w₀ : Option I → ℝ} {a : ℝ}

def weight (a : ℝ) (w : ℕ → Option I → ℝ) (ω : Ω) (n : ℕ) :=
  Phase.mass (Basin.chargedEnergy (D.family k e h) Xs ω (k.temperature a) w n) leaders

omit [Fintype I] in
theorem typical [Finite I] [MeasurableSpace Ω] {P : Measure Ω}
    (hiid : IsIIDSample (Basin.Design.law q K) Xs P) :
    ∀ᵐ ω ∂P, Basin.GroupPath (D.family k e h) Xs ω :=
  Basin.group_path _ hiid fun _ _ => Basin.Design.finite_moment _ _

/-- The threshold is the same at every rank. Its endpoint changes
from recurrent to permanent exactly at rank five. -/
theorem boundary (H : Basin.GroupPath (D.family k e h) Xs ω)
    (ha : 0 < a) (hw : Tendsto w atTop (𝓝 w₀)) :
    let p := D.weight k e h Xs a w ω
    (Tendsto p atTop (𝓝 1) ↔ a < cutoff k D.d ∨
      a = cutoff k D.d ∧ 5 ≤ Fintype.card J) ∧
    ((cutoff k D.d < a ∨ a = cutoff k D.d ∧ Fintype.card J ≤ 4) →
      CompactTrace p (Icc (0 : ℝ) 1)) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) D.count)
  obtain ⟨l,_⟩ := D.onto i
  have ht := (D.leads k e h l).ranked ha H hw
  refine ⟨ht.1.trans (D.stable k e h l a), fun hh => ht.2 ?_⟩
  rw [D.stable k e h]
  rcases hh with hh|⟨rfl,hc⟩
  · exact fun h => hh.not_ge (h.elim le_of_lt fun e => e.1.le)
  simp only [lt_self_iff_false, true_and, false_or]
  omega

end Spec

/-- Any two-basin comparison against the rival is isomorphic by a
permutation of the observations. The permutation may depend on the
leader. It must work at all dates and temperatures simultaneously. -/
def PairMatch {X : Type*} [MeasurableSpace X] {μ : Measure X} (B C : Option I → Basin μ) :=
  ∀ i : I, ∃ σ : Equiv.Perm X, MeasurePreserving σ μ μ ∧
    ∀ β : ℝ, ∀ x : ℕ × (ℕ → X),
      (C none).energy β (fun n => σ ∘ eval n) x = (B none).energy β eval x ∧
      (C (some i)).energy β (fun n => σ ∘ eval n) x = (B (some i)).energy β eval x

variable {L : Type*} [Fintype J] [Fintype L] [Fintype K]
  [DecidableEq J] [DecidableEq L] [DecidableEq K]
  [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
  {D : Spec I J K} {E : Spec I L K} {c : ℝ}

theorem match_pairs (k : Penalty) (e : ℕ) (h : D.Valid c) (g : E.Valid c)
    (hd : D.d = E.d) (hs : D.s = E.s) (hf : D.freq = E.freq) :
    PairMatch (D.family k e h) (E.family k e g) := by
  have hb : D.b = E.b := by rw [Spec.b,Spec.b,hd,hs,hf]
  intro i
  have ht : ∀ F : ℝ → ℝ, ∑ a, F (D.code (some i) a) = ∑ a, F (E.code (some i) a) :=
    fun F => by rw [D.test i F,E.test i F,hd,hf,hb]
  obtain ⟨σ,hσ⟩ := Basin.Design.permute ht
  refine ⟨Basin.Design.relabel Observation σ,Basin.Design.preserves _ σ,fun β x => ⟨?_,?_⟩⟩
  · exact Basin.Design.permuted_energy (base k e none) (h none) (g none) σ
      (fun _ => rfl) eval β x
  exact Basin.Design.permuted_energy (base k e _) (h _) (g _) σ hσ eval β x

variable [Fintype I]

/-- Equal population losses, local geometric coefficients, all pairwise
widths against the rival, and group distance. -/
def Same {X : Type*} [MeasurableSpace X] {μ : Measure X} (B C : Option I → Basin μ)
    (d s : ℝ) :=
  (∀ i, (B i).loss = (C i).loss ∧ (B i).lam = (C i).lam ∧ (B i).m = (C i).m) ∧
    (∀ i : I, (B none).width (B (some i)) = s ∧ (C none).width (C (some i)) = s) ∧
    Basin.groupWidth B leaders none = d ∧ Basin.groupWidth C leaders none = d

/-- On the same stream and with the same prior charges, exactly one
posterior undergoes complete reversals at their common endpoint. -/
theorem twins (k : Penalty) (e : ℕ) (h : D.Valid c) (g : E.Valid c)
    (hd : D.d = E.d) (hs : D.s = E.s) (hf : D.freq = E.freq)
    (h₄ : Fintype.card J ≤ 4) (h₅ : 5 ≤ Fintype.card L)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xs : ℕ → Ω → Observation × Basin.Design.Mark K}
    (hiid : IsIIDSample (Basin.Design.law q K) Xs P) :
    Same (D.family k e h) (E.family k e g) D.d D.s ∧
    PairMatch (D.family k e h) (E.family k e g) ∧
    ∀ᵐ ω ∂P, ∀ w : ℕ → Option I → ℝ, ∀ w₀, Tendsto w atTop (𝓝 w₀) →
      CompactTrace (D.weight k e h Xs (cutoff k D.d) w ω) (Icc (0 : ℝ) 1) ∧
      Tendsto (E.weight k e g Xs (cutoff k D.d) w ω) atTop (𝓝 1) := by
  refine ⟨⟨fun i => ⟨(D.loss k e h i).trans (E.loss k e g i).symm,
    (D.lam k e h i).trans (E.lam k e g i).symm,(D.mult k e h i).trans (E.mult k e g i).symm⟩,
    fun i => ⟨D.width k e h i,
    (E.width k e g i).trans hs.symm⟩,(D.geometry k e h).1,(E.geometry k e g).1.trans hd.symm⟩,
    match_pairs k e h g hd hs hf,?_⟩
  filter_upwards [D.typical k e h Xs hiid,E.typical k e g Xs hiid] with ω hD hE
  intro w w₀ hw
  have hc := cutoff_pos k D.pos
  exact ⟨(D.boundary k e h Xs hD hc hw).2 (.inr ⟨rfl,h₄⟩),
    (E.boundary k e g Xs hE hc hw).1.mpr (.inr ⟨congrArg (cutoff k) hd,h₅⟩)⟩

omit [DecidableEq K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem realize (hi : 5 ≤ Fintype.card I) (hk : 76 ≤ Fintype.card K)
    {d s : ℝ} (hd : 0 < d) (hs : d < s) :
    ∃ U : Spec I (Fin 4) K, ∃ V : Spec I (Fin 5) K,
      U.d = d ∧ V.d = d ∧ U.s = s ∧ V.s = s ∧ U.freq = V.freq := by
  obtain ⟨p⟩ := Embedding.nonempty_of_card_le (α := Fin 4) (β := I)
    (by rw [Fintype.card_fin]; omega)
  obtain ⟨p'⟩ := Embedding.nonempty_of_card_le (α := Fin 5) (β := I)
    (by rw [Fintype.card_fin]; exact hi)
  obtain ⟨u⟩ := Embedding.nonempty_of_card_le (α := Slots (Fin 4) 4) (β := K)
    ((show Fintype.card (Slots (Fin 4) 4) ≤ 76 by norm_num [Slots]).trans hk)
  obtain ⟨v⟩ := Embedding.nonempty_of_card_le (α := Slots (Fin 5) 3) (β := K)
    ((show Fintype.card (Slots (Fin 5) 3) ≤ 76 by norm_num [Slots]).trans hk)
  exact ⟨⟨invFun p,invFun_surjective p.injective,by simp,d,s,hd,hs,4,by decide,u⟩,
    ⟨invFun p',invFun_surjective p'.injective,by simp,d,s,hd,hs,3,by decide,v⟩,
    rfl,rfl,rfl,rfl,by norm_num [Spec.freq]⟩

abbrev X := Observation × Basin.Design.Mark (Fin 76)

def truth := Basin.Design.law q (Fin 76)

instance : IsProbabilityMeasure truth := by unfold truth; infer_instance

def histories := Measure.infinitePi (fun _ : ℕ => truth)

instance : IsProbabilityMeasure histories := by unfold histories; infer_instance

theorem canonical : IsIIDSample truth eval histories where
  measurePreserving := measurePreserving_eval_infinitePi (fun _ => truth)
  indep := iIndepFun_infinitePi (P := fun _ => truth) (X := fun _ => id) fun _ => measurable_id

def Proper (B : Option I → Basin truth) :=
  ∀ i, ∀ z ∈ (B i).W, (∀ x, 0 ≤ (B i).p z x) ∧ (∑ x, (B i).p z x) = 1 ∧
    ¬ ∀ x, ENNReal.ofReal ((B i).p z x) = truth {x}

def endpoint (k : Penalty) (d : ℝ) (B : Option I → Basin truth)
    (w : ℕ → Option I → ℝ) (ω : ℕ → X) (n : ℕ) :=
  Phase.mass (Basin.chargedEnergy B eval ω (k.temperature (cutoff k d)) w n) leaders

/-- No pairwise comparison with the outsider, even as a complete
empirical process, suffices to decide permanence at equality.
Both widths can be prescribed and the number of leaders is fixed. -/
theorem sharp (hi : 5 ≤ Fintype.card I) (k : Penalty) (e : ℕ)
    {d s : ℝ} (hd : 0 < d) (hs : d < s) :
    ∃ B C : Option I → Basin truth, Proper B ∧ Proper C ∧
      (∀ i, (B i).lam = (shape k e i).lam ∧ (B i).m = (shape k e i).d + 2) ∧
      Same B C d s ∧ PairMatch B C ∧
      Basin.groupRank B leaders none = 4 ∧ Basin.groupRank C leaders none = 5 ∧
      ∀ᵐ ω ∂histories, ∀ w : ℕ → Option I → ℝ, ∀ w₀, Tendsto w atTop (𝓝 w₀) →
        CompactTrace (endpoint k d B w ω) (Icc (0 : ℝ) 1) ∧
        Tendsto (endpoint k d C w ω) atTop (𝓝 1) := by
  obtain ⟨U,V,hU,hV,hU',hV',hf⟩ := realize hi (K := Fin 76) (by simp) hd hs
  obtain ⟨c,h,g⟩ := (U.valid.and V.valid).exists
  obtain ⟨h₁,h₂,h₃⟩ := twins k e h g (hU.trans hV.symm) (hU'.trans hV'.symm)
    hf (by simp) (by simp) canonical
  rw [hU,hU'] at h₁
  rw [hU] at h₃
  exact ⟨U.family k e h,V.family k e g,U.normalized k e h,V.normalized k e g,
    fun i => ⟨U.lam k e h i,U.mult k e h i⟩,h₁,h₂,
    (U.geometry k e h).2.trans (Fintype.card_fin 4),
    (V.geometry k e g).2.trans (Fintype.card_fin 5),h₃⟩

section Reports

open Rati.Learning Rati.Condensation.CommonRecovery Phase.Panel.Conditional

variable {Θ Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y]
  [DecidableEq Y] [DecidableEq Z] (f : Θ → Y) (g : Θ → Z)

/-- Choose the temperature above the posterior cutoff so that the
outsider can win by ρ times the penalty clock. -/
def speed (k : Penalty) (d ρ : ℝ) := cutoff k d + ρ / d

/-- The width exponent a varies. Every other component of the
experiment, including the two output alphabets, stays fixed. -/
def learned (k : Penalty) (d ρ a u : ℝ) (B : Option I → Basin truth)
    (w : ℕ → Option I → ℝ) (ω : ℕ → X) :=
  learnablePart Finset.univ (fun (_ : Unit) (n : ℕ) =>
    let E := Basin.chargedEnergy B eval ω (k.temperature (speed k d ρ)) w n
    (⟨fun x => (row (Scheme.background Y Z) (Scheme.signal f g x)
      (mass_bounds E leaders)).iid (k.panelSize a u n)⟩ :
        Channel Θ (Fin (k.panelSize a u n) → Y ⊕ Z) ℝ))

namespace Spec

variable (U : Spec I J (Fin 76)) (k : Penalty) (e : ℕ) (h : U.Valid c)

private theorem cost (i : I) (ρ : ℝ) :
    k.shortfall (U.family k e h) (some i) leaders (speed k U.d ρ) none = ρ := by
  have hc := U.critical k e h i
  rw [groupCritical,(U.geometry k e h).1,div_eq_iff U.pos.ne'] at hc
  rw [shortfall,(U.geometry k e h).1,speed,add_mul,div_mul_cancel₀ _ U.pos.ne',hc]
  ring

theorem coverage (i : I) (ρ a : ℝ) (r : ℕ) :
    k.adequate (U.family k e h) (some i) leaders (speed k U.d ρ) a r ↔
      r * ρ < a ∨ r * ρ = a ∧ 5 ≤ Fintype.card J := by
  have hp : k.peer (U.family k e h none) (U.family k e h (some i)) := by
    cases k <;> simp [peer,lam,shape,Shape.lam]
  constructor
  · intro hh
    have he := hh none hp none_out
    rwa [U.cost,(U.geometry k e h).2] at he
  intro hh j _ hj
  cases j with
  | some j => exact (hj (some_mem j)).elim
  | none => rwa [U.cost,(U.geometry k e h).2]

/-- An exact partition at every width, including both equalities. -/
theorem decoding (i : I) {ω : ℕ → X} (H : Basin.GroupPath (U.family k e h) eval ω)
    {ρ a u : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hu : 0 < u)
    {w : ℕ → Option I → ℝ} {w₀ : Option I → ℝ} (hw : Tendsto w atTop (𝓝 w₀))
    (hg : FactorsThrough g f) :
    learned f g k U.d ρ a u (U.family k e h) w ω =
      if 2 * ρ < a ∨ 2 * ρ = a ∧ 5 ≤ Fintype.card J then fun x => {y | f x = f y}
      else if ρ < a ∨ ρ = a ∧ 5 ≤ Fintype.card J then fun x => {y | g x = g y}
      else fun _ => univ := by
  classical
  let M := Erasure.Reader.mk X truth (Option I) (U.family k e h) (some i) eval
  have h₂ : M.Moment 2 := fun _ _ => Basin.Design.finite_moment _ _
  have hs : 0 < speed k U.d ρ := add_pos (cutoff_pos k U.pos) (div_pos hρ U.pos)
  let B := k.panel_budget hs ha hu
  let T := Scheme.fixed M h₂ (U.leads k e h i) hs hw B
  have hd (r) (hr : 0 < r) : T.canRead r ↔
      r * ρ < a ∨ r * ρ = a ∧ 5 ≤ Fintype.card J :=
    (Scheme.fixed_iff M h₂ (U.leads k e h i) hs hw B hr).trans (U.coverage k e h i ρ a r)
  refine (T.levels f g H hg).trans ?_
  simp only [hd 1 one_pos,hd 2 (by decide),Nat.cast_one,Nat.cast_ofNat,one_mul]

end Spec

/-- Prescribe the two nested labels. Matching all individual empirical
comparisons still permits opposite endpoint behavior for their common
recovery. The first disputed exponent gives silence versus the coarse
label. The second gives the coarse label versus the fine one. -/
theorem panels (hi : 5 ≤ Fintype.card I) (k : Penalty) (e : ℕ)
    {d s : ℝ} (hd : 0 < d) (hs : d < s) :
    ∃ B C : Option I → Basin truth, Proper B ∧ Proper C ∧ Same B C d s ∧ PairMatch B C ∧
    ∀ᵐ ω ∂histories, ∀ ρ : ℝ, 0 < ρ → ∀ a : ℝ, 0 < a → ∀ u : ℝ, 0 < u →
    ∀ w : ℕ → Option I → ℝ, ∀ w₀, Tendsto w atTop (𝓝 w₀) →
    ∀ f : Θ → Y, ∀ g : Θ → Z, FactorsThrough g f →
      (learned f g k d ρ a u B w ω =
        if 2*ρ < a then fun x => {y | f x = f y}
        else if ρ < a then fun x => {y | g x = g y} else fun _ => univ) ∧
      (learned f g k d ρ a u C w ω =
        if 2*ρ ≤ a then fun x => {y | f x = f y}
        else if ρ ≤ a then fun x => {y | g x = g y} else fun _ => univ) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) hi)
  let i := Classical.arbitrary I
  obtain ⟨U,V,hU,hV,hU',hV',hf⟩ := realize hi (K := Fin 76) (by simp) hd hs
  obtain ⟨c,h,g⟩ := (U.valid.and V.valid).exists
  obtain ⟨h₁,h₂,_⟩ := twins k e h g (hU.trans hV.symm) (hU'.trans hV'.symm)
    hf (by simp) (by simp) canonical
  rw [hU,hU'] at h₁
  refine ⟨U.family k e h,V.family k e g,U.normalized k e h,V.normalized k e g,h₁,h₂,?_⟩
  filter_upwards [U.typical k e h eval canonical,V.typical k e g eval canonical]
    with ω hu hv ρ hρ a ha u hpos w w₀ hw f l hl
  constructor
  · simpa [hU] using U.decoding f l k e h i hu hρ ha hpos hw hl
  simpa [hV,← le_iff_lt_or_eq] using V.decoding f l k e g i hv hρ ha hpos hw hl

end Reports

end Rati.SLT.NormalCrossing.ContactRanks
