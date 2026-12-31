/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PanelTrace
import RatiSLT.Analytic.SharedReversal

/-!
# How many reports survive a singular group reversal?

At width N, a pair of different sensors gains log N in effective
group advantage if they differ on a letter impossible under the
background, and half as much otherwise. The nearest-face rank still
decides equality at the shifted threshold. In the unstable region
the conditional testing distance has the whole unit interval as its
cluster set, even as the width tends to infinity.

The last section computes the common learnable part for a committee
of readers. Only the training path within each reader is iid.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Rati.Learning Panel Panel.Conditional

variable {b u v : ℕ → ℝ} {z d : ℝ}

theorem Drift.add (h : Drift b u z) (h' : Drift b v d) :
    Drift b (fun n => u n + v n) (z+d) := by
  obtain ⟨M,hM⟩ := h.window
  obtain ⟨L,hL⟩ := h'.window
  refine ⟨⟨M+L,?_⟩,h.slow.add h'.slow⟩
  filter_upwards [hM,hL] with n hn hm
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add hn hm))
  ring

theorem Drift.div (h : Drift b u z) {r : ℝ} (hr : 0 < r) :
    Drift b (fun n => u n / r) (z/r) := by
  obtain ⟨M,hM⟩ := h.window
  refine ⟨⟨M/r,?_⟩,(h.slow.scale r⁻¹).congr
    (.of_forall fun _ => (div_eq_inv_mul ..).symm)⟩
  filter_upwards [hM] with n hn
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hn hr.le)
  rw [← abs_of_pos hr,← abs_div,abs_of_pos hr]
  congr 1
  ring

theorem Drift.of_offset (hb : Moderate b)
    (ht : Tendsto (fun n => u n - z * (b n * radius n)) atTop (𝓝 d)) :
    Drift b u z := by
  obtain ⟨a,ha,h⟩ := hb.lower
  refine ⟨⟨(|d|+1)/a,?_⟩,((Slow.of_limit ht).add (hb.slow.scale z)).congr
    (.of_forall fun _ => sub_add_cancel ..)⟩
  filter_upwards [h,ht.abs.eventually_le_const (lt_add_one _),
    time_top.eventually_gt_atTop 0,hb.grows.eventually_gt_atTop 0] with n hn hu ht hg
  rw [div_sub' hg.ne',mul_comm (b n * radius n) z,abs_mul,abs_div,abs_of_pos ht,abs_of_pos hg]
  rw [← mul_div_assoc,div_le_div_iff₀ hg ha]
  calc
    _ = |u n - z * (b n * radius n)| * (a * time n) := by ring
    _ ≤ _ := mul_le_mul hu hn (mul_pos ha ht).le (by positivity)

variable {N : ℕ → ℕ}

/-- A growing panel with a controlled logarithmic width. The drift
permits bounded errors on the fine contact scale. -/
structure Budget (b : ℕ → ℝ) (N : ℕ → ℕ) (z : ℝ) : Prop where
  grows : Tendsto N atTop atTop
  rate : Drift b (fun n => log (N n)) z

theorem Budget.nonneg (h : Budget b N z) (hb : Moderate b) : 0 ≤ z := by
  refine ge_of_tendsto h.rate.limit ?_
  filter_upwards [h.grows.eventually_ge_atTop 1,hb.grows.eventually_gt_atTop 0] with n hn ht
  exact div_nonneg (log_nonneg (by exact_mod_cast hn)) ht.le

/-- Includes polynomial and polylogarithmic widths for the two
canonical schedules. The leading coefficient may be any positive real. -/
theorem Budget.round (hb : Moderate b) (ht : Tendsto u atTop atTop)
    (hu : Drift b u z) (hd : 0 < d) :
    Budget b (rounded (fun n => exp (-u n)) d) z := by
  let s := fun n => exp (-u n)
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  obtain ⟨hg,he⟩ := rounding hs (.of_forall fun _ => exp_pos _) hd
  let v (n) := log (rounded s d n) - u n
  have hv : Drift b v 0 := by
    refine Drift.of_offset hb ((he.log hd.ne').congr' ?_)
    filter_upwards [hg.eventually_gt_atTop 0] with n hn
    unfold v
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp,zero_mul,sub_zero,sub_eq_add_neg]
  have hh := hv.add hu
  simp only [v,sub_add_cancel,zero_add] at hh
  exact ⟨hg,hh⟩

theorem Budget.shift (h : Budget b N z) {r : ℕ} (hr : 0 < r) :
    Drift b (fun n => extra r (N n)) (z / r) :=
  h.rate.div (by exact_mod_cast hr)

namespace Penalty

variable (k : Penalty) {c a : ℝ}

/-- At the RLCT penalty the width is the ceiling of d times n^a,
and at multiplicity it is the ceiling of d times (log n)^a. -/
def panelSize (a d : ℝ) := rounded (fun n => exp (-(a * k.size n))) d

theorem panel_budget (hc : 0 < c) (ha : 0 < a) (hd : 0 < d) :
    Budget (k.temperature c) (k.panelSize a d) (a / c) := by
  refine Budget.round (k.moderate hc) (k.size_top.const_mul_atTop ha) ?_ hd
  apply Drift.of_offset (k.moderate hc) (d := 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [k.exact_size c] with n hn
  rw [hn,← mul_assoc,div_mul_cancel₀ _ hc.ne',sub_self]

end Penalty

section Geometry

variable {I X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {D : I → Basin q} {i : I} {A : Finset I} {S : Set I} {δ : I → ℝ}
  {w : ℕ → I → ℝ} {Xs : ℕ → Ω → X} {ω : Ω} {r : ℕ}
  {Y : Type*} [Fintype Y] (ν p p' : ProbDist Y ℝ)

private theorem offset (ha : i ∈ A) {j : I} (hj : j ∉ A) :
    (D j).pairCenter (D i) b (fun n => adjust A (u n) (w n) j - adjust A (u n) (w n) i) =
      fun n => (D j).pairCenter (D i) b (fun l => w l j - w l i) n + u n := by
  ext n
  simp only [Basin.pairCenter,adjust,ite_eq_right hj,ite_eq_left ha]
  ring

/-- Adding the width correction leaves all within-group comparisons
alone and adds the same amount to every active outside drift. -/
theorem adjusted (hb : Moderate b) (hD : Basin.GroupDrift D i A b w S δ)
    (hN : Budget b N z) (hr : 0 < r) :
    Basin.GroupDrift D i A b (fun n => adjust A (extra r (N n)) (w n)) S
      (adjust A (z/r) δ) := by
  refine ⟨hD.member,hD.active,?_,?_,?_⟩
  · intro j hj a ha
    by_cases he : j ∈ A
    · simpa only [adjust,ite_eq_left ha,ite_eq_left he,add_zero] using hD.drift j hj a ha
    rw [offset ha he,show adjust A (z/r) δ j = δ j + z/r by simp [adjust,he]]
    exact (hD.drift j hj a ha).add (hN.shift hr)
  · intro j hj ho
    rw [adjust,ite_eq_right ho]
    exact add_pos_of_pos_of_nonneg (hD.pos j hj ho)
      (div_nonneg (hN.nonneg hb) (Nat.cast_nonneg _))
  intro j hj
  have ho : j ∉ A := fun h => hj (hD.active j h)
  rw [offset hD.member ho]
  refine tendsto_atTop_mono' _ ?_ (hD.far j hj)
  filter_upwards [hb.grows.eventually_gt_atTop 0,hN.grows.eventually_ge_atTop 1] with n hn h
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (div_nonneg (log_nonneg (by exact_mod_cast h)) (Nat.cast_nonneg _))) hn.le

variable [Fintype I] [Nonempty I]

/-- All the active competitors that would matter for a single draw
get the same information-dependent shift. -/
def Protected (D : I → Basin q) (A : Finset I) (S : Set I) (δ : I → ℝ) (z : ℝ) (r : ℕ) :=
  ∀ j ∈ S, j ∉ A → Basin.safeAgainst D A j (δ j + z/r)

variable (H : Basin.GroupPath D Xs ω) (hb : Moderate b)
  (hD : Basin.GroupDrift D i A b w S δ) (hN : Budget b N z)
include H hb hD hN

theorem adjusted_limit (hr : 0 < r) :
    let x := fun n => load r A (Basin.chargedEnergy D Xs ω b w n) (N n)
    (Tendsto x atTop (𝓝 1) ↔ Protected D A S δ z r) ∧
      (¬ Protected D A S δ z r → CompactTrace x (Icc (0 : ℝ) 1)) := by
  have he : Basin.chargedEnergy D Xs ω b (fun n => adjust A (extra r (N n)) (w n)) =
      fun n => adjust A (extra r (N n)) (Basin.chargedEnergy D Xs ω b w n) := by
    ext n j
    simp [Basin.chargedEnergy,adjust,add_assoc]
  have hi : (∀ j ∈ S, j ∉ A → Basin.safeAgainst D A j (adjust A (z/r) δ j)) ↔
      Protected D A S δ z r :=
    ⟨fun h j hj ho => by simpa only [adjust,ite_eq_right ho] using h j hj ho,
      fun h j hj ho => by simpa only [adjust,ite_eq_right ho] using h j hj ho⟩
  have ht := H.classification hb (adjusted hb hD hN hr)
  dsimp only at ht
  rw [he,hi] at ht
  exact ht

/-- Sharp conditional test for an arbitrary finite output alphabet.
The instability conclusion describes the whole distance process. -/
theorem panel_limit :
    let v := fun n => test A (Basin.chargedEnergy D Xs ω b w n) ν p p' (N n)
    let safe := Protected D A S δ z (Gate.order ν p p')
    (Tendsto v atTop (𝓝 1) ↔ p ≠ p' ∧ safe) ∧
      (p ≠ p' → ¬ safe → CompactTrace v (Icc (0 : ℝ) 1)) := by
  have ht := adjusted_limit H hb hD hN (Gate.order_pos ν p p')
  have ha : A.Nonempty := ⟨i,hD.member⟩
  refine ⟨(Conditional.separates_iff ν ha hN.grows).trans (and_congr_right' ht.1),
    fun hne hn => Conditional.reversal ν hne ha hN.grows (ht.2 hn)⟩

end Geometry

namespace Penalty

variable {I X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {D : I → Basin q} {i : I} {A : Finset I}
  {w : ℕ → I → ℝ} {w₀ : I → ℝ} {Xs : ℕ → Ω → X} {ω : Ω}
  {Y : Type*} [Fintype Y] {k : Penalty} {c a : ℝ} {r : ℕ}

/-- The excess speed with which j can outrun the group on the
relevant logarithmic scale. It can be negative. -/
def shortfall (k : Penalty) (D : I → Basin q) (i : I) (A : Finset I) (c : ℝ) (j : I) :=
  c * Basin.groupWidth D A j - k.advantage (D j) (D i)

/-- Exact condition on the width exponent. Every peer must be
covered. Equality requires rank at least five at that peer. -/
def adequate (k : Penalty) (D : I → Basin q) (i : I) (A : Finset I) (c a : ℝ) (r : ℕ) :=
  ∀ j, k.peer (D j) (D i) → j ∉ A →
    r * k.shortfall D i A c j < a ∨
    r * k.shortfall D i A c j = a ∧ 5 ≤ Basin.groupRank D A j

omit [IsProbabilityMeasure q] in
theorem adequate_iff (hc : 0 < c) (hr : 0 < r) :
    k.adequate D i A c a r ↔ Protected D A {j | k.peer (D j) (D i)}
      (fun j => k.advantage (D j) (D i) / c) (a / c) r := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  unfold adequate Protected
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
  unfold shortfall Basin.safeAgainst
  rw [mul_comm (r : ℝ),← lt_div_iff₀ hp,← eq_div_iff hp.ne',sub_lt_iff_lt_add,
    sub_eq_iff_eq_add,div_right_comm a c,← add_div,lt_div_iff₀ hc,eq_div_iff hc.ne',
    mul_comm c,add_comm (a / r)]

omit [IsProbabilityMeasure q] in
theorem adequate.mono {r' : ℕ} (h : k.adequate D i A c a r)
    (ha : 0 ≤ a) (hr : 0 < r') (hle : r' ≤ r) : k.adequate D i A c a r' := by
  intro j hj ho
  rcases lt_or_ge (k.shortfall D i A c j) 0 with ht|ht
  · exact .inl ((mul_neg_of_pos_of_neg (by exact_mod_cast hr) ht).trans_le ha)
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) ht
  rcases h j hj ho with hh|⟨hh,hg⟩
  · exact .inl (he.trans_lt hh)
  exact (he.trans_eq hh).eq_or_lt.elim (fun e => .inr ⟨e,hg⟩) Or.inl

variable [Fintype I] [Nonempty I]

/-- Polynomial and polylogarithmic sample requirements. Failure of
the exponent test causes arbitrarily late complete loss of power and
arbitrarily late perfect tests, in the subsequential sense. -/
theorem Leads.testing (L : k.Leads D i A) (hc : 0 < c) (H : Basin.GroupPath D Xs ω)
    (hw : Tendsto w atTop (𝓝 w₀)) (hN : Budget (k.temperature c) N (a / c))
    (ν p p' : ProbDist Y ℝ) :
    let v := fun n => test A (Basin.chargedEnergy D Xs ω (k.temperature c) w n) ν p p' (N n)
    let ok := k.adequate D i A c a (Gate.order ν p p')
    (Tendsto v atTop (𝓝 1) ↔ p ≠ p' ∧ ok) ∧
      (p ≠ p' → ¬ ok → CompactTrace v (Icc (0 : ℝ) 1)) := by
  have ht := panel_limit ν p p' H (k.moderate hc)
    (L.drift hc (center_integrable H) hw) hN
  dsimp only at ht ⊢
  rw [adequate_iff hc (Gate.order_pos _ _ _)]
  exact ht

end Penalty

open Rati.Condensation Rati.Condensation.CommonRecovery

/-- One reader, with its own stream, group, temperature and report
count. The model is independent of the state to be communicated. -/
structure Scheme.{o,x,i} (Ω : Type o) where
  source : Erasure.Reader.{o,x,i} Ω
  group : Finset source.I
  b : ℕ → ℝ
  w : ℕ → source.I → ℝ
  S : Set source.I
  δ : source.I → ℝ
  scale : Moderate b
  drift : Basin.GroupDrift source.D source.i group b w S δ
  N : ℕ → ℕ
  z : ℝ
  width : Budget b N z

namespace Scheme

variable {Ω : Type*} (L : Scheme Ω)
  {Θ Y : Type} [Fintype Y] (ν : ProbDist Y ℝ) (K : Channel Θ Y ℝ)

def canRead (r : ℕ) := Protected L.source.D L.group L.S L.δ L.z r

theorem nested (h : L.canRead 2) : L.canRead 1 := by
  intro j hj ho
  have he : L.δ j + L.z / (2 : ℕ) ≤ L.δ j + L.z / (1 : ℕ) := by
    norm_num
    linarith [L.width.nonneg L.scale]
  rcases h j hj ho with ht|⟨ht,hr⟩
  · exact .inl (ht.trans_le he)
  exact (ht.trans_le he).eq_or_lt.elim (fun e => .inr ⟨e,hr⟩) Or.inl

def energy (ω : Ω) := Basin.chargedEnergy L.source.D L.source.sample ω L.b L.w

/-- Give the reader only the noisy output. Each replicate takes a
fresh posterior draw given the same training path. -/
def channel (ω : Ω) (n : ℕ) : Channel Θ (Fin (L.N n) → Y) ℝ :=
  ⟨fun x => (row ν (K x) (mass_bounds (L.energy ω n) L.group)).iid (L.N n)⟩

open scoped Classical in
/-- Three possible views. Either the full signal distribution, the
vector of probabilities on new letters, or the constant zero vector. -/
def view (x : Θ) : Y → ℝ :=
  if L.canRead 2 then (K x).prob else if L.canRead 1 then Marks.rare ν (K x) else 0

theorem view_ne (x y : Θ) :
    L.view ν K x ≠ L.view ν K y ↔ K x ≠ K y ∧ L.canRead (Gate.order ν (K x) (K y)) := by
  classical
  by_cases h₂ : L.canRead 2
  · have ha : L.canRead (Gate.order ν (K x) (K y)) := by
      unfold Gate.order
      split
      · exact L.nested h₂
      exact h₂
    simp only [view,ite_eq_left h₂,and_iff_left ha]
    exact not_congr ⟨ProbDist.ext,congrArg ProbDist.prob⟩
  by_cases h : Novel ν (K x) (K y)
  · have he : Marks.rare ν (K x) ≠ Marks.rare ν (K y) := by
      simpa using Gate.rates_ne one_pos h
    have hne : K x ≠ K y := fun e => he (congrArg (Marks.rare ν) e)
    by_cases h₁ : L.canRead 1 <;> simp [view,h₂,h₁,he,hne,Gate.order,h]
  simp [view,h₂,Gate.no_novel h,Gate.order,h]

def Observed (ω : Ω) := Basin.GroupPath L.source.D L.source.sample ω

variable {ω : Ω} (H : L.Observed ω)
include H

theorem recovery (x y : Θ) :
    Tendsto (fun n => tvDist (L.channel ν K ω n x) (L.channel ν K ω n y))
      atTop (𝓝 1) ↔ L.view ν K x ≠ L.view ν K y := by
  rw [view_ne]
  exact (panel_limit ν (K x) (K y) H L.scale L.drift L.width).1

theorem oscillation {x y : Θ} (h : K x ≠ K y) (he : L.view ν K x = L.view ν K y) :
    CompactTrace (fun n => tvDist (L.channel ν K ω n x) (L.channel ν K ω n y))
      (Icc (0 : ℝ) 1) :=
  (panel_limit ν (K x) (K y) H L.scale L.drift L.width).2 h fun hr =>
    ((L.view_ne ν K x y).mpr ⟨h,hr⟩) he

omit H in
theorem typical [MeasurableSpace Ω] {P : Measure Ω}
    (hiid : IsIIDSample L.source.q L.source.sample P)
    (h₃ : L.source.Moment 3) : ∀ᵐ ω ∂P, L.Observed ω := by
  have hh (j : L.source.I) :
      MemLp ((L.source.D j).contrast (L.source.D L.source.i)) 3 L.source.q := by
    by_cases hj : j = L.source.i
    · simp [hj,Basin.contrast]
    exact h₃ j hj
  apply Basin.group_path _ hiid
  intro j a
  convert (hh j).sub (hh a) using 1
  ext x
  simp only [Basin.contrast,Pi.sub_apply]
  ring

section Fixed

variable (M : Erasure.Reader Ω) {k : Penalty} {A : Finset M.I} {c a : ℝ}
  {w : ℕ → M.I → ℝ} {w₀ : M.I → ℝ} (h₂ : M.Moment 2)
  (lead : k.Leads M.D M.i A) (hc : 0 < c) (hw : Tendsto w atTop (𝓝 w₀))
  (hN : Budget (k.temperature c) N (a / c))

/-- Constructor for a group tied through a fixed geometric penalty. -/
def fixed : Scheme Ω where
  source := M
  group := A
  b := k.temperature c
  w := w
  S := {j | k.peer (M.D j) (M.D M.i)}
  δ j := k.advantage (M.D j) (M.D M.i) / c
  scale := k.moderate hc
  drift := lead.drift hc (fun j => by
    by_cases hj : j = M.i
    · simp [hj,Basin.contrast]
    exact (h₂ j hj).integrable (by norm_num)) hw
  N := N
  z := a / c
  width := hN

omit H in
theorem fixed_iff {r : ℕ} (hr : 0 < r) :
    (fixed M h₂ lead hc hw hN).canRead r ↔ k.adequate M.D M.i A c a r :=
  (Penalty.adequate_iff hc hr).symm

end Fixed

omit H in
/-- At a late date fixed in advance, two moments suffice to resolve
every distinct pair, irrespective of the permanence condition. -/
theorem dated [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hiid : IsIIDSample L.source.q L.source.sample P)
    (h₂ : L.source.Moment 2) {x y : Θ} (h : K x ≠ K y) :
    Tendsto (fun u : ℕ × Ω => tvDist (L.channel ν K u.2 u.1 x) (L.channel ν K u.2 u.1 y))
      (inProbability P) (𝓝 1) := by
  have ht := L.drift.dated L.scale hiid fun j hj =>
    h₂ j (fun e => hj (e.symm ▸ L.drift.member))
  refine Conditional.full ν (N := fun u : ℕ × Ω => L.N u.1) h
    (fun u => mass_bounds (L.energy u.2 u.1) L.group) ?_
  exact ((tendsto_natCast_atTop_atTop.comp L.width.grows).comp horizon).atTop_mul_pos
    (by positivity) (ht.pow _)

end Scheme

section Committee

variable {Ω : Type*} {R Θ : Type} {Y : R → Type} [∀ l, Fintype (Y l)]
  (T : Finset R) (L : R → Scheme Ω) (ν : ∀ r, ProbDist (Y r) ℝ)
  (K : ∀ r, Channel Θ (Y r) ℝ)
  {ω : Ω} (H : ∀ r ∈ T, (L r).Observed ω)

/-- Every reader draws its own panel from its own posterior on the
common history. -/
def reports (ω : Ω) (r : R) (n : ℕ) : Channel Θ (Fin ((L r).N n) → Y r) ℝ :=
  (L r).channel (ν r) (K r) ω n

include H in
theorem partition :
    learnablePart T (reports L ν K ω) =
      part (fun r => (L r).view (ν r) (K r)) T := by
  refine of_views T (persistent (reports L ν K ω)) _ fun r hr x y => ?_
  unfold persistent reports
  rw [(L r).recovery _ _ (H r hr),not_not]

include H in
theorem learns [Fintype Θ] [Nonempty Θ] {B : Type} [Fintype B] [Nonempty B]
    [DecidableEq B] (f : Θ → B) :
    Learns T (reports L ν K ω) f ↔
      ∀ r ∈ T, FactorsThrough f ((L r).view (ν r) (K r)) := by
  rw [learns_iff,partition T L ν K H,universal]

/-- No independence between learners. A single event computes the
answer for every family of background and signal laws, even with
an infinite state space. -/
theorem common [MeasurableSpace Ω] {P : Measure Ω}
    (hiid : ∀ r ∈ T, IsIIDSample (L r).source.q (L r).source.sample P)
    (h₃ : ∀ r ∈ T, (L r).source.Moment 3) :
    ∀ᵐ ω ∂P, ∀ ν : ∀ r, ProbDist (Y r) ℝ, ∀ K : ∀ r, Channel Θ (Y r) ℝ,
      learnablePart T (reports L ν K ω) = part (fun r => (L r).view (ν r) (K r)) T := by
  filter_upwards [ae_all_iff.mpr fun r : T => (L r).typical (hiid r r.2) (h₃ r r.2)]
    with ω h ν K
  exact partition T L ν K (fun r hr => h ⟨r,hr⟩)

/-- The datewise partition sees the full sensor rows, even in the
regime with a trivial permanent view. -/
theorem dated_partition [Finite Θ] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hiid : ∀ r ∈ T, IsIIDSample (L r).source.q (L r).source.sample P)
    (h₂ : ∀ r ∈ T, (L r).source.Moment 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ u in inProbability P, partAt T (fun r => reports L ν K u.2 r u.1) t =
      part (fun r x => K r x) T := by
  classical
  have he (r : T) (x y : Θ) : ∀ᶠ u in inProbability P,
      overlap (fun l => reports L ν K u.2 l u.1) t r x y ↔ K r x = K r y := by
    by_cases h : K r x = K r y
    · filter_upwards with u
      simp only [overlap,reports,Scheme.channel,h,tvDist_self,sub_zero,
        ht.2]
    filter_upwards [((L r).dated (ν r) (K r) (hiid r r.2) (h₂ r r.2) h).eventually_const_le
      (show 1 - t < 1 by linarith [ht.1])] with u hu
    unfold overlap reports
    exact iff_of_false (not_lt.mpr (by linarith only [hu])) h
  filter_upwards [eventually_all.mpr fun r : T => eventually_all.mpr fun x =>
    eventually_all.mpr (he r x)] with u hu
  exact of_views T _ _ fun r hr => hu ⟨r,hr⟩

end Committee

namespace Scheme

variable {Ω : Type*} (L : Scheme Ω) {ω : Ω}
  {Θ Y Z : Type} [Fintype Y] [Fintype Z]

/-- A single reader retains exactly its computed view. -/
theorem individual (H : L.Observed ω) (ν : ProbDist Y ℝ) (K : Channel Θ Y ℝ) :
    learnablePart Finset.univ (fun _ : Unit => L.channel ν K ω) =
      fun x => {y | L.view ν K x = L.view ν K y} := by
  refine (partition Finset.univ (fun _ : Unit => L) (fun _ => ν) (fun _ => K)
    (fun _ _ => H)).trans ?_
  funext x
  ext y
  refine ⟨constant_on_paths _ _ (fun _ _ => fun _ _ h => h),fun h => ?_⟩
  exact Relation.ReflTransGen.single ⟨(),Finset.mem_univ _,h⟩

section Labels

variable [DecidableEq Y] [DecidableEq Z] [Nonempty Y] (f : Θ → Y) (g : Θ → Z)

/-- Any pair of nested finite labels can realize both levels with
a single fixed channel. The fine alphabet has positive background
everywhere. The coarse alphabet is new. -/
def background (Y Z : Type) [Fintype Y] [Nonempty Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] : ProbDist (Y ⊕ Z) ℝ :=
  ProbDist.uniformOn (Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩)
    Finset.univ_nonempty.map

def signal : Channel Θ (Y ⊕ Z) ℝ :=
  ⟨fun x => ProbDist.mix (1/2) (by norm_num) (by norm_num)
    (ProbDist.dirac (Sum.inl (f x))) (ProbDist.dirac (Sum.inr (g x)))⟩

omit [Nonempty Y] in
theorem fine (hg : FactorsThrough g f) (x y : Θ) :
    (signal f g x).prob = (signal f g y).prob ↔ f x = f y := by
  constructor
  · intro h
    have he := congrFun h (Sum.inl (f x))
    by_contra hh
    norm_num [signal,ProbDist.dirac_apply,hh] at he
  intro h
  simp only [signal,h,hg h]

theorem coarse (x y : Θ) :
    Marks.rare (background Y Z) (signal f g x) =
      Marks.rare (background Y Z) (signal f g y) ↔ g x = g y := by
  have hz (z : Z) : background Y Z (Sum.inr z) = 0 := by simp [background]
  constructor
  · intro h
    have he := congrFun h (Sum.inr (g x))
    by_contra hh
    norm_num [Marks.rare,hz,signal,hh] at he
  intro h
  ext u
  cases u with
  | inr z => simp [Marks.rare,signal,h]
  | inl y => simp [Marks.rare,background]

open scoped Classical in
/-- The two labels use the very same reports. Only the attainable
orders select between full detail, coarse detail and silence. -/
theorem levels (H : L.Observed ω) (hg : FactorsThrough g f) :
    learnablePart Finset.univ
      (fun _ : Unit => L.channel (background Y Z) (signal f g) ω) =
        if L.canRead 2 then fun x => {y | f x = f y}
        else if L.canRead 1 then fun x => {y | g x = g y}
        else fun _ => univ := by
  rw [L.individual H]
  funext x
  ext y
  by_cases h₂ : L.canRead 2
  · simp [view,h₂,fine f g hg]
  by_cases h₁ : L.canRead 1 <;> simp [view,h₂,h₁,coarse]

end Labels

end Scheme

end Rati.SLT.Phase.Stream.LIL
