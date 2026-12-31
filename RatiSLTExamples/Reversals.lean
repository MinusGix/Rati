/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.GroupThreshold
import RatiSLT.Analytic.TiltWindows
import RatiSLTExamples.NormalCrossing

/-!
# Two independent reversal thresholds in a single singular posterior

The two leading basins have the same RLCT and different multiplicities.
A third basin is outside the interval of their reference slopes. Any
finite number of further challengers can have arbitrary multiplicities
and slopes inside that interval. The outside distance controls the
group reversal and the length of the interval controls the multiplicity
reversal. Both thresholds can be prescribed in advance.

Every local experiment has a normalized likelihood, strictly misspecified
at every parameter, and a normal crossing with at least two factors.
The posterior uses the same sample and models on both schedules.
-/

noncomputable section

namespace Rati.SLT.NormalCrossing.Reversals

open Phase Signal Filter MeasureTheory Real Set SingularLearningTheory ProbabilityTheory Topology
open Phase.Stream.LIL

inductive Label (J : Type*) where
  | home
  | kin
  | inside (j : J)
  | outer
  deriving Fintype, DecidableEq

open Label

variable {J : Type*}

instance : Nonempty (Label J) := ⟨home⟩

open scoped Classical in
def leaders : Finset (Label J) := {home, kin}

@[simp]
theorem mem_leaders (i : Label J) : i ∈ leaders ↔ i = home ∨ i = kin := by
  classical
  simp [leaders]

def shock (x : Observation) : ℝ := if x.2 then 1 else -1

theorem shock_score : Score q shock :=
  ⟨measurable_of_countable _, Signal.memLp _ _, by rw [integral_q]; norm_num [shock]⟩

theorem shock_unit : cross q shock shock = 1 := by
  rw [cross, integral_q]
  norm_num [shock]

@[simp]
theorem shock_variance : Var[shock; q] = 1 :=
  shock_score.variance.trans shock_unit

structure Design (J : Type*) where
  d : ℕ
  e : J → ℕ
  p : J → ℝ
  unit : ∀ j, p j ∈ Icc (0 : ℝ) 1
  u : ℝ
  v : ℝ
  left : 0 < u
  right : 0 < v

namespace Design

variable (D : Design J)

def slope : Label J → ℝ
  | home => 0
  | kin => D.u
  | inside j => D.p j * D.u
  | outer => D.u + D.v

def shape : Label J → Shape
  | home => ⟨D.d + 1, 1, 0⟩
  | kin => ⟨D.d, 1, 0⟩
  | inside j => ⟨D.e j, 0, 0⟩
  | outer => ⟨D.d, 0, 0⟩

theorem bounds (j : J) : D.p j * D.u ∈ Icc (0 : ℝ) D.u :=
  ⟨mul_nonneg (D.unit j).1 D.left.le, mul_le_of_le_one_left D.left.le (D.unit j).2⟩

def charge (i : Label J) (b : Bool) := 1 + D.u + D.v - D.slope i * shock (true,b)

theorem charge_pos (i : Label J) (b : Bool) : 0 < D.charge i b := by
  have h : D.slope i ∈ Icc (0 : ℝ) (D.u+D.v) := by
    cases i with
    | inside j => exact ⟨(D.bounds j).1, (D.bounds j).2.trans (le_add_of_nonneg_right D.right.le)⟩
    | _ => simp [slope, D.left.le, D.right.le, add_nonneg D.left.le D.right.le]
  cases b <;> simp [charge, shock] <;> linarith [h.1,h.2,D.left,D.right]

def family (i : Label J) : Basin q := (D.shape i).model.biased (D.charge_pos i)

/-- Every likelihood is normalized on the same observation space. -/
theorem normalized (i : Label J) (z) (hz : z ∈ (D.family i).W) :
    (∀ x, 0 ≤ (D.family i).p z x) ∧ (∑ x, (D.family i).p z x) = 1 ∧
      ¬ ∀ x, ENNReal.ofReal ((D.family i).p z x) = q {x} := by
  have hb := (D.shape i).model.geometry.bounded z hz
  exact ⟨conditional_nonneg (D.charge_pos i) hb, conditional_normalized _ _ _,
    conditional_misspecified (D.charge_pos i) hb⟩

@[simp]
theorem loss (i : Label J) : (D.family i).loss = log 2 + (1 + D.u + D.v) := by
  rw [family, Model.biased_loss]
  simp [charge, shock]

theorem lam (i : Label J) : (D.family i).lam = (D.shape i).lam := rfl

theorem mult (i : Label J) : (D.family i).m = (D.shape i).d + 2 := rfl

theorem contrast (i j : Label J) :
    (D.family i).contrast (D.family j) =ᵐ[q] fun x => (D.slope i - D.slope j) * shock x := by
  filter_upwards [ae_first] with ⟨b,a⟩ hb
  change b = true at hb
  subst b
  rw [Basin.contrast, Pi.sub_apply, family, family, Model.biased_reference,
    Model.biased_reference, charge, charge]
  ring

@[simp]
theorem mean (i j : Label J) : (D.family i).meanContrast (D.family j) = 0 := by
  rw [Basin.meanContrast, integral_congr_ae (D.contrast i j), integral_q]
  simp [shock]
  ring

theorem centered (i j : Label J) :
    (D.family i).refScore (D.family j) =ᵐ[q] fun x => (D.slope i - D.slope j) * shock x := by
  filter_upwards [D.contrast i j] with x hx
  rwa [Basin.refScore, mean, sub_zero]

theorem aligned : Basin.OnLine D.family D.slope shock :=
  ⟨shock_score.zero, by rw [shock_variance]; exact one_pos, fun i j _ _ => D.contrast j i⟩

theorem width (i j : Label J) :
    (D.family i).width (D.family j) = |D.slope i - D.slope j| := by
  have h := D.centered i j
  rw [Basin.width_eq _ _ (Signal.memLp _ _), Hull.cross_congr h, cross_comm,
    Hull.cross_congr h, Hull.cross_mul, cross_comm, Hull.cross_mul, shock_unit,
    mul_one, ← sq, sqrt_sq_eq_abs]

open Penalty

theorem leads : rlct.Leads D.family home leaders := by
  refine ⟨by simp, fun i hi => ?_, fun j hj => ?_⟩
  · rcases (mem_leaders i).mp hi with rfl|rfl <;>
      simp [peer, advantage, lam, shape, Shape.lam]
  · rw [favors_rlct]
    cases j <;> solve | simp at hj | norm_num [lam, shape, Shape.lam]

theorem first : ∀ i, i ≠ home → multiplicity.favors (D.family i) (D.family home) := by
  intro i hi
  rw [favors_multiplicity]
  cases i <;> solve | simp at hi | norm_num [lam, shape, Shape.lam, mult]

theorem distance (j : Label J) :
    Basin.groupWidth D.family leaders j = max 0 (max (D.slope j - D.u) (-D.slope j)) := by
  let a : ↥(leaders (J := J)) := ⟨kin, by simp⟩
  let b : ↥(leaders (J := J)) := ⟨home, by simp⟩
  let s := fun i : ↥(leaders (J := J)) => D.slope j - D.slope i
  have hg (i : ↥(leaders (J := J))) : Score q (Basin.groupScores D.family leaders j i) :=
    (D.family j).refScore_score (D.family i) (Signal.memLp _ _)
  have hl (i : ↥(leaders (J := J))) : s a ≤ s i ∧ s i ≤ s b := by
    obtain ⟨i, hi⟩ := i
    rcases (mem_leaders i).mp hi with rfl|rfl <;> simp [s, a, b, slope, D.left.le]
  rw [Basin.groupWidth, Hull.width_on_line hg (s := s) shock_score shock_unit
    (fun i => D.centered j i) a b (fun i => (hl i).1) (fun i => (hl i).2)]
  simp [s, a, b, slope]

/-- All inside rivals are protected against, including ones of
arbitrarily high multiplicity and ones coincident with either endpoint. -/
theorem shield (j : J) : Basin.groupWidth D.family leaders (inside j) = 0 := by
  rw [D.distance, slope, max_eq_left]
  exact max_le (sub_nonpos.mpr (D.bounds j).2) (neg_nonpos.mpr (D.bounds j).1)

@[simp]
theorem exposed : Basin.groupWidth D.family leaders outer = D.v := by
  rw [D.distance, slope, add_sub_cancel_left,
    max_eq_left (show -(D.u + D.v) ≤ D.v by linarith [D.left, D.right]),
    max_eq_right D.right.le]

/-- Prescribable RLCT and multiplicity cutoffs. -/
def groupCut := (1/8) / D.v
def homeCut := 1 / D.u

theorem thresholds (c : ℝ) :
    (rlct.GroupLasting D.family home leaders c ↔ c < D.groupCut) ∧
    (multiplicity.Lasting D.family home c ↔ c < D.homeCut) := by
  have ho : rlct.groupCritical D.family home leaders outer = D.groupCut := by
    norm_num [groupCritical, advantage, lam, shape, Shape.lam, groupCut]
  have hk : multiplicity.critical D.family home kin = D.homeCut := by
    rw [critical, D.width, slope, slope, sub_zero, abs_of_pos D.left]
    simp [advantage, mult, shape, homeCut]
  constructor
  · constructor
    · intro h
      rw [← ho]
      exact h outer (by simp) (by simp [peer]) (by rw [D.exposed]; exact D.right)
    intro h j hj _ hw
    cases j with
    | inside j => simp [D.shield] at hw
    | outer => rwa [ho]
    | _ => simp at hj
  · constructor
    · intro h
      rw [← hk]
      apply h kin
      simp [challengers, peer, lam, shape, Shape.lam, width, slope, D.left.ne']
    rintro h j ⟨hj,hp,_⟩
    cases j with
    | kin => rwa [hk]
    | home => exact (hj rfl).elim
    | _ => norm_num [peer, lam, shape, Shape.lam] at hp

/-- Set either threshold without moving the other, keeping the
specified shapes and relative positions of the inside rivals. -/
theorem prescribe (d : ℕ) (e : J → ℕ) (p : J → ℝ) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∃ D : Design J, D.d = d ∧ D.e = e ∧ D.p = p ∧ D.groupCut = r ∧ D.homeCut = t := by
  refine ⟨⟨d,e,p,hp,1/t,(1/8)/r,by positivity,by positivity⟩,rfl,rfl,rfl,?_,?_⟩
  · simp only [groupCut]
    field_simp
  simp [homeCut]

variable [Fintype J] {c : ℝ} {w : ℕ → Label J → ℝ} {w₀ : Label J → ℝ}
  {ω : ℕ → Bool}

def costs (k : Penalty) (c : ℝ) (w : ℕ → Label J → ℝ) (ω : ℕ → Bool) :=
  Basin.chargedEnergy D.family sample ω (k.temperature c) w

/-- At late deterministic dates both selections concentrate in probability
throughout the parameter range, even above both pathwise cutoffs. -/
theorem dated (hc : 0 < c) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun x : ℕ × (ℕ → Bool) => Phase.mass (D.costs rlct c w x.2 x.1) leaders)
      (inProbability P) (𝓝 1) ∧
    Tendsto (fun x : ℕ × (ℕ → Bool) => posterior (D.costs multiplicity c w x.2 x.1) home)
      (inProbability P) (𝓝 1) :=
  ⟨D.leads.dated hc iid hw (fun _ => Signal.memLp _ _),
    multiplicity.dated hc D.family home iid hw (fun _ _ => Signal.memLp _ _) D.first⟩

structure Observed (ω : ℕ → Bool) : Prop where
  group : Basin.GroupPath D.family sample ω
  line : Basin.TiltPath D.family D.slope shock sample ω

omit [Fintype J] in
theorem observed [Finite J] : ∀ᵐ ω ∂P, D.Observed ω := by
  let _ := Fintype.ofFinite J
  filter_upwards [Basin.group_path D.family iid (fun _ _ => Signal.memLp _ _),
    D.aligned.tilt_path iid (fun _ => Integrable.of_finite) (measurable_of_countable _)
      (Signal.memLp _ _)] with ω h₁ h₂
  exact ⟨h₁,h₂⟩

/-- The same history exhibits both transitions. The tradeoff on
the RLCT scale concerns total mass on the two leading basins.
The finer scale resolves which member is selected. -/
theorem reversals (H : D.Observed ω) (hc : 0 < c) (hw : Tendsto w atTop (𝓝 w₀)) :
    let p := fun n => Phase.mass (D.costs rlct c w ω n) leaders
    let b := fun n => posterior (D.costs multiplicity c w ω n) home
    (Tendsto p atTop (𝓝 1) ↔ c < D.groupCut) ∧
    (D.groupCut ≤ c → CompactTrace p (Icc (0 : ℝ) 1)) ∧
    (Tendsto b atTop (𝓝 1) ↔ c < D.homeCut) ∧
    (D.homeCut ≤ c → ∀ z, MapClusterPt z atTop b ↔ z ∈ Icc (0 : ℝ) 1) := by
  have hg := D.leads.line hc H.group hw (fun j _ =>
    ⟨fun i => D.slope j - D.slope i,shock,fun i => D.centered j i⟩)
  have hm := multiplicity.threshold hc D.family home (H.group.family home) hw D.first
  rw [(D.thresholds c).1, not_lt] at hg
  rw [(D.thresholds c).2, not_lt] at hm
  exact ⟨hg.1,hg.2,hm⟩

/-! ## Joint support of the posterior limits -/

section Geometry

omit [Fintype J]

def active := Line.active (Basin.fixedProfile D.family) D.slope

def rate (i : Label J) (x : ℝ) := (D.family i).lam - D.slope i * x

def bonus (i : Label J) (y : ℝ) := (D.family i).m - 1 + D.slope i * y

theorem active_iff (i : Label J) (z : Line.Window) :
    i ∈ D.active z ↔ ∀ j, D.rate i (ofLex z).1 ≤ D.rate j (ofLex z).1 ∧
      (D.rate j (ofLex z).1 = D.rate i (ofLex z).1 →
        D.bonus j (ofLex z).2 ≤ D.bonus i (ofLex z).2) := by
  simp only [active, Line.active, mem_ofPred_eq, Optimal, Profile.Ahead, Line.adjust,
    Basin.fixedProfile, loss, lt_self_iff_false, false_or, true_and, not_or, not_lt,
    not_and, rate, bonus]

theorem excluded (j : J) (z : Line.Window) : inside j ∉ D.active z := by
  intro h
  have h₁ := ((D.active_iff _ _).mp h home).1
  have h₂ := ((D.active_iff _ _).mp h kin).1
  norm_num [rate, lam, shape, Shape.lam, slope] at h₁ h₂
  rcases le_total (ofLex z).1 0 with hl|hr
  · linarith [mul_nonpos_of_nonneg_of_nonpos (D.bounds j).1 hl]
  linarith [mul_le_mul_of_nonneg_right (D.bounds j).2 hr]

theorem outer_bound {z : Line.Window} (h : outer ∈ D.active z) :
    1/4 ≤ D.v * (ofLex z).1 := by
  have ha := ((D.active_iff _ _).mp h kin).1
  norm_num [rate, lam, shape, Shape.lam, slope] at ha
  linarith

theorem opposite {z : Line.Window} (h : outer ∈ D.active z) : home ∉ D.active z := by
  intro he
  have ha := ((D.active_iff _ _).mp he kin).1
  norm_num [rate, lam, shape, Shape.lam, slope] at ha
  have hn := nonpos_of_mul_nonpos_right (show D.u * (ofLex z).1 ≤ 0 by linarith) D.left
  linarith [D.outer_bound h, mul_nonpos_of_nonneg_of_nonpos D.right.le hn]

theorem zero_home : home ∈ D.active 0 := by
  rw [active_iff]
  intro j
  cases j <;> norm_num [rate, lam, shape, Shape.lam, slope, bonus, mult]

theorem leaders_tie : {home,kin} ⊆ D.active (toLex (0,D.homeCut)) := by
  intro i hi
  have he : D.u * D.homeCut = 1 := by rw [homeCut, mul_one_div, div_self D.left.ne']
  rw [D.active_iff]
  simp only [mem_insert_iff, mem_singleton_iff] at hi
  rcases hi with rfl|rfl <;> intro j <;> cases j <;>
    norm_num [rate, lam, shape, Shape.lam, slope, bonus, mult, he] <;> linarith

theorem border_tie : {kin,outer} ⊆ D.active (toLex (2*D.groupCut,0)) := by
  let x := 2 * D.groupCut
  have hx : 0 < x := by unfold x groupCut; have := D.right; positivity
  have he : D.v * x = 1/4 := by
    unfold x groupCut
    have := D.right
    field_simp
    ring
  have hh := mul_pos D.left hx
  have hg : D.rate outer x = D.rate kin x := by
    norm_num [rate, lam, shape, Shape.lam, slope]
    linarith
  have hl (j : Label J) : D.rate kin x ≤ D.rate j x ∧
      (D.rate j x = D.rate kin x → D.bonus j 0 ≤ D.bonus kin 0) := by
    cases j with
    | kin => simp
    | outer => simp [hg, bonus, mult, shape]
    | home =>
      refine ⟨?_,fun h => ?_⟩ <;> norm_num [rate, lam, shape, Shape.lam, slope] at * <;> linarith
    | inside j =>
      have hf := mul_le_mul_of_nonneg_right (D.bounds j).2 hx.le
      refine ⟨?_,fun h => ?_⟩ <;> norm_num [rate, lam, shape, Shape.lam, slope] at * <;> linarith
  intro i hi
  rw [active_iff]
  simp only [mem_insert_iff, mem_singleton_iff] at hi
  rcases hi with rfl|rfl
  · exact hl
  intro j
  change D.rate outer x ≤ _ ∧ (D.rate j x = D.rate outer x → _)
  have hb : D.bonus outer 0 = D.bonus kin 0 := by simp [bonus, mult, shape]
  rw [hg]
  exact ⟨(hl j).1,fun h => ((hl j).2 h).trans_eq hb.symm⟩

theorem kin_bound {z : Line.Window} (h : kin ∈ D.active z) (hz : (ofLex z).1 = 0) :
    D.homeCut ≤ (ofLex z).2 := by
  have ht := ((D.active_iff _ _).mp h home).2
  norm_num [rate, hz, lam, shape, Shape.lam, slope, bonus, mult] at ht
  rw [homeCut, div_le_iff₀ D.left]
  linarith

/-- A point, a segment, or two consecutive segments. The two end
basins never occur together. -/
def edges (k : Penalty) (c : ℝ) : Set (Set (Label J)) :=
  match k with
  | .rlct => {A | A = {home,kin} ∨ D.groupCut ≤ c ∧ A = {kin,outer}}
  | .multiplicity => if c < D.homeCut then {{home}} else {{home,kin}}

theorem cuts_pos : 0 < D.groupCut ∧ 0 < D.homeCut :=
  ⟨div_pos (by norm_num) D.right, div_pos one_pos D.left⟩

theorem edge_sets (k : Penalty) (hc : 0 < c) :
    Line.ActiveSets (k.windows c 1) (Basin.fixedProfile D.family) D.slope (D.edges k c) := by
  cases k with
  | rlct =>
    constructor
    · intro z hz
      by_cases he : outer ∈ D.active z
      · have h : D.groupCut ≤ c := by
          have ha : |(ofLex z).1| ≤ 2*c*1 := hz
          have hl := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) ha) D.right.le
          rw [groupCut, div_le_iff₀ D.right]
          linarith [D.outer_bound he]
        refine ⟨{kin,outer},Or.inr ⟨h,rfl⟩, ?_⟩
        intro i hi
        cases i with
        | home => exact (D.opposite he hi).elim
        | inside j => exact (D.excluded j z hi).elim
        | _ => simp
      refine ⟨{home,kin},Or.inl rfl,?_⟩
      intro i hi
      cases i with
      | outer => exact (he hi).elim
      | inside j => exact (D.excluded j z hi).elim
      | _ => simp
    · rintro A (rfl|⟨h,rfl⟩)
      · exact ⟨_,show |(0 : ℝ)| ≤ 2*c*1 by simpa using hc.le,D.leaders_tie⟩
      exact ⟨toLex (2*D.groupCut,0),show |2*D.groupCut| ≤ 2*c*1 by
        rw [abs_of_pos (mul_pos two_pos D.cuts_pos.1)]
        linarith,D.border_tie⟩
  | multiplicity =>
    have ho (z : Line.Window) (hz : (ofLex z).1 = 0) : outer ∉ D.active z := by
      intro h
      have he := D.outer_bound h
      norm_num [hz] at he
    rw [edges]
    split
    next h =>
      constructor
      · intro z hz
        refine ⟨{home},rfl,?_⟩
        intro i hi
        cases i with
        | home => rfl
        | kin =>
          have ha : |(ofLex z).2| ≤ c*1 := hz.2
          linarith [D.kin_bound hi hz.1, le_abs_self (ofLex z).2]
        | inside j => exact (D.excluded j z hi).elim
        | outer => exact (ho z hz.1 hi).elim
      · rintro A (rfl : A = _)
        exact ⟨0,⟨rfl,show |(0 : ℝ)| ≤ c*1 by simpa using hc.le⟩, singleton_subset_iff.mpr
          D.zero_home⟩
    next h =>
      constructor
      · intro z hz
        refine ⟨{home,kin},rfl,?_⟩
        intro i hi
        cases i with
        | inside j => exact (D.excluded j z hi).elim
        | outer => exact (ho z hz.1 hi).elim
        | _ => simp
      · rintro A (rfl : A = _)
        refine ⟨toLex (0,D.homeCut),⟨rfl,?_⟩,D.leaders_tie⟩
        change |D.homeCut| ≤ c*1
        rwa [abs_of_pos D.cuts_pos.2,mul_one,← not_lt]

theorem span_edges (k : Penalty) (c : ℝ) :
    ∀ A ∈ D.edges k c, Gibbs.Spans A (Line.tilt D.slope) := by
  have hk : Gibbs.Spans {home,kin} (Line.tilt D.slope) := Line.spans_pair D.left.ne
  cases k with
  | rlct =>
    rintro A (rfl|⟨_,rfl⟩)
    · exact hk
    exact Line.spans_pair (ne_of_lt (lt_add_of_pos_right D.u D.right))
  | multiplicity =>
    rw [edges]
    split <;> rintro A (rfl : A = _)
    · exact Line.spans_singleton D.slope home
    exact hk

end Geometry


/-- Exact joint cluster law, including complete mixtures on each
edge, for arbitrary convergent log prior charges. -/
theorem mixtures (H : D.Observed ω) (k : Penalty) (hc : 0 < c) (hw : Tendsto w atTop (𝓝 w₀)) :
    Line.ClusterLaw (D.costs k c w ω)
      (fun p => ∃ A ∈ D.edges k c, p ∈ Gibbs.simplex A) := by
  have hh := H.line.clusters k hc hw
  rw [shock_variance, sqrt_one, (D.edge_sets k hc).layers (D.span_edges k c)] at hh
  exact hh

/-- Two posterior samplers can even use different limiting priors. -/
theorem together (H : D.Observed ω) (k : Penalty) (hc : 0 < c) (hw : Tendsto w atTop (𝓝 w₀))
    {v : ℕ → Label J → ℝ} {v₀ : Label J → ℝ} (hv : Tendsto v atTop (𝓝 v₀))
    (i j : Label J) :
    Synchrony.Concurrent (fun n => posterior (D.costs k c w ω n))
        (fun n => posterior (D.costs k c v ω n)) i j ↔
      ∃ A ∈ D.edges k c, i ∈ A ∧ j ∈ A := by
  have hs := k.scan hc H.line.fluctuation H.line.positive
  rw [shock_variance, sqrt_one] at hs
  exact ((H.line.expansion k c hc _ _ hw).concurrent hs
    (H.line.expansion k c hc _ _ hv) i j).trans ((D.edge_sets k hc).together i j)

/-- Even when both endpoints recur with mass approaching one, their
product tends to zero on the entire stream. -/
theorem never_together (H : D.Observed ω) (k : Penalty) (hc : 0 < c)
    (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n => posterior (D.costs k c w ω n) home *
      posterior (D.costs k c w ω n) outer) atTop (𝓝 0) := by
  by_contra hn
  obtain ⟨A,hA,h₁,h₂⟩ := (D.together H k hc hw hw home outer).mp hn
  cases k with
  | rlct => rcases hA with rfl|⟨_,rfl⟩ <;> solve | simp at h₂ | simp at h₁
  | multiplicity =>
    rw [edges] at hA
    split at hA <;> obtain rfl := mem_singleton_iff.mp hA <;> simp at h₂


section Sensors

open Rati.Learning Rati.Condensation

variable {Θ Y Z : Type} (f : Θ → Y) (g : Θ → Z)

/-- Emit a fine label, a coarse label, or silence. The tags distinguish
which label was read. -/
def tag (x : Θ) : Label J → Option (Y ⊕ Z)
  | home => some (.inl (f x))
  | kin => some (.inr (g x))
  | _ => none

/-- The persistent information for each reader, including equality. -/
def report (k : Penalty) (c : ℝ) (x : Θ) : Option (Y ⊕ Z) :=
  match k with
  | .rlct => if c < D.groupCut then some (.inr (g x)) else none
  | .multiplicity => if c < D.homeCut then some (.inl (f x)) else some (.inr (g x))

omit [Fintype J] in
theorem same (hg : Function.FactorsThrough g f) (k : Penalty) (c : ℝ) (x y : Θ) :
    (∃ A ∈ D.edges k c, ∃ i ∈ A, ∃ j ∈ A, tag f g x i = tag f g y j) ↔
      D.report f g k c x = D.report f g k c y := by
  have he : (∃ i ∈ ({home,kin} : Set (Label J)), ∃ j ∈ ({home,kin} : Set (Label J)),
      tag f g x i = tag f g y j) ↔ g x = g y := by
    simp only [mem_insert_iff, mem_singleton_iff, or_and_right, exists_or, exists_eq_left]
    simpa [tag] using (show f x = f y → g x = g y from fun h => hg h)
  cases k with
  | rlct =>
    rw [edges, report, report]
    by_cases h : c < D.groupCut
    · simpa [h, not_le.mpr h] using he
    simp only [ite_eq_right h, iff_true]
    exact ⟨{kin,outer},Or.inr ⟨le_of_not_gt h,rfl⟩,outer,by simp,outer,by simp,rfl⟩
  | multiplicity =>
    rw [edges, report, report]
    split
    · simp [tag]
    simpa using he

variable [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

/-- The priors can depend on the hidden state. Only their finite
logarithmic limits and the critical schedules enter the hypotheses. -/
theorem link_iff (hg : Function.FactorsThrough g f) (H : D.Observed ω)
    (k : Penalty) (hc : 0 < c) {v : Θ → ℕ → Label J → ℝ} {u : Θ → Label J → ℝ}
    (hv : ∀ x, Tendsto (v x) atTop (𝓝 (u x))) (x y : Θ) :
    (∃ i j z, 0 < (Channel.ofDet (R := ℝ) (tag f g x)) i z ∧
      0 < (Channel.ofDet (R := ℝ) (tag f g y)) j z ∧
      Synchrony.Concurrent (fun n => posterior (D.costs k c (v x) ω n))
        (fun n => posterior (D.costs k c (v y) ω n)) i j) ↔
      D.report f g k c x = D.report f g k c y := by
  rw [← D.same f g hg]
  simp only [Channel.ofDet_apply, D.together H k hc (hv x) (hv y)]
  constructor
  · rintro ⟨i,j,z,hx,hy,A,hA,hi,hj⟩
    refine ⟨A,hA,i,hi,j,hj,?_⟩
    split at hx <;> split at hy <;> first | linarith | exact ‹z = _›.symm.trans ‹z = _›
  rintro ⟨A,hA,i,hi,j,hj,he⟩
  exact ⟨i,j,_,by rw [ite_eq_left rfl]; exact one_pos,by rw [ite_eq_left he]; exact one_pos,
    A,hA,hi,hj⟩

end Sensors


open Rati.Learning Rati.Condensation Rati.Condensation.CommonRecovery

/-- A shared-observable hierarchy with two independently placed jumps
in each reader's schedules. Different readers can use different
experiments, data histories, priors and fine/coarse distinctions. -/
theorem hierarchy {R Θ : Type} {Y Z : R → Type} [∀ r, Fintype (Y r)] [∀ r, Fintype (Z r)]
    [∀ r, DecidableEq (Y r)] [∀ r, DecidableEq (Z r)] (T : Finset R)
    (B : R → Design J) (f : ∀ r, Θ → Y r) (g : ∀ r, Θ → Z r)
    (hg : ∀ r ∈ T, Function.FactorsThrough (g r) (f r))
    {ξ : R → ℕ → Bool} (H : ∀ r ∈ T, (B r).Observed (ξ r))
    (k : R → Penalty) {d : R → ℝ} (hd : ∀ r ∈ T, 0 < d r)
    {v : R → Θ → ℕ → Label J → ℝ} {u : R → Θ → Label J → ℝ}
    (hv : ∀ r ∈ T, ∀ x, Tendsto (v r x) atTop (𝓝 (u r x)))
    (N : R → ℕ → ℕ) (hb : ∀ r ∈ T, ∃ M, ∀ᶠ n in atTop, 0 < N r n ∧ N r n ≤ M) :
    learnablePart T (Synchrony.panel
      (fun r x n => posterior ((B r).costs (k r) (d r) (v r x) (ξ r) n))
      (fun r x => Channel.ofDet (tag (f r) (g r) x)) N) =
      part (fun r => (B r).report (f r) (g r) (k r) (d r)) T := by
  rw [Synchrony.common _ _ _ _ hb]
  exact CommonRecovery.of_views _ _ _ fun r hr =>
    (B r).link_iff _ _ (hg r hr) (H r hr) _ (hd r hr) (hv r hr)

omit [Fintype J] in
/-- A finite set of readers can share noise arbitrarily provided each history
has the specified IID law. No independent resampling of the histories is needed. -/
theorem panels [Finite J] {R Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    (T : Finset R) (B : R → Design J) {ξ : R → Ω → ℕ → Bool}
    (h : ∀ r ∈ T, MeasurePreserving (ξ r) Q P) :
    ∀ᵐ η ∂Q, ∀ r ∈ T, (B r).Observed (ξ r η) := by
  change ∀ᵐ η ∂Q, ∀ r ∈ (T : Set R), (B r).Observed (ξ r η)
  rw [ae_ball_iff (Finset.countable_toSet T)]
  exact fun r hr => (h r hr).quasiMeasurePreserving.ae (B r).observed

end Design
end Rati.SLT.NormalCrossing.Reversals
