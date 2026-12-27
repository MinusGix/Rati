#!/usr/bin/env bash
# Recovery snapshot of the Rati / SLT integration, taken during the full Lean 4.36 port.
# From a Rati checkout run:
#   bash tools/recover-slt.sh [--build] [destination] [local-branch]
# This creates a separate worktree and local commits. It never pushes or switches
# your current checkout. Requires Bash, Git with git-subtree, and Git author identity.
# --build also needs elan, Lean 4.36 and room for the Mathlib cache.
#
# The bridge, the product coin and the 100-module benchmark passed. Full SLT
# verification was interrupted. The optional build reruns that check and the audits.
set -euo pipefail
build=no
if [[ ${1:-} == --build ]]; then build=yes; shift; fi
if (( $# > 2 )); then echo "Usage: bash $0 [--build] [destination] [local-branch]" >&2; exit 2; fi
base=d6d34f1a6d9e184af6179e7c22e2ddc77c75f61e
dest=${1:-../Rati-SLT}
branch=${2:-rati-slt-local}
git_bin=git
if [[ ! -x "$(git --exec-path)/git-subtree" && -x /usr/bin/git ]]; then
  git_bin=/usr/bin/git
fi
if [[ ! -x "$("$git_bin" --exec-path)/git-subtree" ]] && ! command -v git-subtree >/dev/null; then
  echo 'Git with git-subtree is required.' >&2
  exit 1
fi
git cat-file -e "$base^{commit}" || { echo "Fetch Rati commit $base first." >&2; exit 1; }
git var GIT_AUTHOR_IDENT >/dev/null
git var GIT_COMMITTER_IDENT >/dev/null
git check-ref-format --branch "$branch" >/dev/null
if [[ -e $dest || -L $dest ]]; then echo "Destination already exists: $dest" >&2; exit 1; fi
fetch_snapshot() {
  local name=$1 expected=$2
  git fetch --no-tags "https://github.com/resolutionorg/$name.git" refs/tags/v4.35.0
  if [[ $(git rev-parse 'FETCH_HEAD^{commit}') != "$expected" ]]; then
    echo "Unexpected $name snapshot. Stopping before creating the worktree." >&2
    exit 1
  fi
}
slt=139da97691c25ef5b49ee7736734be4619719bd8
hironaka=044d89c9455859446fc5e986667319f910e15f4b
fetch_snapshot slt "$slt"
fetch_snapshot hironaka "$hironaka"
git worktree add -b "$branch" -- "$dest" "$base"
cd -- "$dest"
"$git_bin" subtree add --prefix=vendor/slt -m 'Import resolutionorg/slt v4.35.0 for the Lean 4.36 port' "$slt"
"$git_bin" subtree add --prefix=vendor/hironaka -m 'Import resolutionorg/hironaka v4.35.0 for the Lean 4.36 port' "$hironaka"
apply_snapshot() {
  git apply --index "$@" - <<'RATI_SLT_RECOVERY_PATCH'
diff --git a/.github/workflows/lean_action_ci.yml b/.github/workflows/lean_action_ci.yml
index 823ef26..a145199 100644
--- a/.github/workflows/lean_action_ci.yml
+++ b/.github/workflows/lean_action_ci.yml
@@ -22,6 +22,8 @@ jobs:
         run: |
           find Rati -name '*.lean' -print0 | xargs -0 lake build
           lake test
+      - name: Check singular learning bridges and examples
+        run: lake build RatiSLT RatiSLTExamples
       # docgen-action deploys on every push. Keep checking the same API
       # documentation when Pages is disabled, without attempting a deploy.
       - name: Build API documentation without publishing
@@ -50,7 +52,7 @@ jobs:
           lake build doc-gen4/coreDocs
           # Resolve Git URLs once per package before thousands of docInfo
           # jobs become ready. Lake shares these jobs within one invocation.
-          mapfile -t sources < <(jq -r '(.name, .packages[].name) | "@\(.):srcUri.github"' ../../lake-manifest.json)
+          mapfile -t sources < <(jq -r '(.name, (.packages[] | select(.type == "git") | .name)) | "@\(.):srcUri.github"' ../../lake-manifest.json)
           lake build "${sources[@]}" Rati:docs
           test -s .lake/build/doc/index.html
       - uses: leanprover-community/docgen-action@v1
diff --git a/.github/workflows/slt.yml b/.github/workflows/slt.yml
new file mode 100644
index 0000000..4920f17
--- /dev/null
+++ b/.github/workflows/slt.yml
@@ -0,0 +1,33 @@
+name: Full SLT library
+
+on:
+  push:
+    paths:
+      - 'vendor/**'
+      - 'lakefile.toml'
+      - 'lake-manifest.json'
+      - 'lean-toolchain'
+      - '.github/workflows/slt.yml'
+  pull_request:
+    paths:
+      - 'vendor/**'
+      - 'lakefile.toml'
+      - 'lake-manifest.json'
+      - 'lean-toolchain'
+      - '.github/workflows/slt.yml'
+  workflow_dispatch:
+
+permissions:
+  contents: read
+
+jobs:
+  slt:
+    runs-on: ubuntu-latest
+    steps:
+      - uses: actions/checkout@v7
+      - uses: leanprover/lean-action@v1
+        with:
+          auto-config: 'false'
+          use-mathlib-cache: 'true'
+          build: 'true'
+          build-args: SLT
diff --git a/README.md b/README.md
index 8a81b2b..2aa3d52 100644
--- a/README.md
+++ b/README.md
@@ -207,7 +207,11 @@ lake build       # Build the library imported by Rati.lean
 lake test        # Check the Lean examples, including their guards
 ```
 
-Some modules sit outside the [root imports](Rati.lean). To check one, run `lake build Rati.Cartesian.Structure`. To include every research module, use the [CI command](.github/workflows/lean_action_ci.yml).
+[Singular learning theory](docs/SLT.md) has separate targets in the same workspace.
+Run `lake build RatiSLT RatiSLTExamples` for the finite inference results and product coin.
+Run `lake build SLT` to check the full theory, including its resolution proofs.
+
+Some modules sit outside the [root imports](Rati.lean). To check one, run `lake build Rati.Cartesian.Structure`. To include every module under `Rati/`, use the [CI command](.github/workflows/lean_action_ci.yml).
 
 ```sh
 find Rati -name '*.lean' -print0 | xargs -0 lake build
diff --git a/Rati/Irrationality/Influence.lean b/Rati/Irrationality/Influence.lean
index b3e3f1a..3512576 100644
--- a/Rati/Irrationality/Influence.lean
+++ b/Rati/Irrationality/Influence.lean
@@ -4,6 +4,7 @@ Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rati Contributors
 -/
 import Rati.Irrationality.ClosedLoop
+import Rati.Learning.DataProcessing
 import Rati.Irrationality.TimeInconsistency
 
 /-!
@@ -423,31 +424,8 @@ theorem influence_cap_kl_le {Θ : Type*} [Fintype Θ]
 `AbsCont p q` through any Markov channel `K` cannot increase KL divergence. -/
 theorem klDiv_bind_le {Θ Y : Type*} [Fintype Θ] [Fintype Y]
     (p q : ProbDist Θ ℝ) (habs : AbsCont p q) (K : Channel Θ Y ℝ) :
-    klDiv (p.bind K.kernel) (q.bind K.kernel) ≤ klDiv p q := by
-  unfold klDiv
-  calc ∑ y : Y, (p.bind K.kernel y) * Real.log (p.bind K.kernel y / q.bind K.kernel y)
-      ≤ ∑ y : Y, ∑ θ : Θ, (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) := by
-        refine Finset.sum_le_sum fun y _ => ?_
-        simp only [ProbDist.bind_apply]
-        refine log_sum_ineq Finset.univ
-          (fun θ => p θ * K θ y) (fun θ => q θ * K θ y)
-          (fun θ _ => mul_nonneg (p.nonneg θ) ((K θ).nonneg y))
-          (fun θ _ => mul_nonneg (q.nonneg θ) ((K θ).nonneg y))
-          (fun θ _ hne => mul_ne_zero (habs θ (left_ne_zero_of_mul hne))
-            (right_ne_zero_of_mul hne))
-    _ = ∑ θ : Θ, ∑ y : Y, (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) :=
-        Finset.sum_comm
-    _ = ∑ θ : Θ, p θ * Real.log (p θ / q θ) := by
-        refine Finset.sum_congr rfl fun θ _ => ?_
-        have hterm : ∀ y : Y,
-            (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) =
-              K θ y * (p θ * Real.log (p θ / q θ)) := by
-          intro y
-          by_cases hK : K θ y = 0
-          · simp [hK]
-          · rw [mul_div_mul_right _ _ hK]
-            ring
-        simp_rw [hterm, ← Finset.sum_mul, (K θ).sum_eq_one, one_mul]
+    klDiv (p.bind K.kernel) (q.bind K.kernel) ≤ klDiv p q :=
+  K.klDiv_bind_le p q habs
 
 lemma influence_joint_support {Θ Y : Type*} [Fintype Θ] [Fintype Y]
     (μ : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (M_u M_nat : Channel Θ Θ ℝ)
diff --git a/Rati/Learning.lean b/Rati/Learning.lean
index de3a5f1..3776faf 100644
--- a/Rati/Learning.lean
+++ b/Rati/Learning.lean
@@ -11,6 +11,7 @@ import Rati.Learning.Disclosure
 import Rati.Learning.DisclosureOrder
 import Rati.Learning.Tagged
 import Rati.Learning.Information
+import Rati.Learning.DataProcessing
 import Rati.Learning.FiniteSample
 import Rati.Learning.Extraction
 import Rati.Learning.Minimax
diff --git a/Rati/Learning/DataProcessing.lean b/Rati/Learning/DataProcessing.lean
new file mode 100644
index 0000000..3cc0948
--- /dev/null
+++ b/Rati/Learning/DataProcessing.lean
@@ -0,0 +1,58 @@
+/-
+Copyright (c) 2026 Rati Contributors. All rights reserved.
+Released under Apache 2.0 license as described in the file LICENSE.
+Authors: Rati Contributors
+-/
+import Rati.Learning.Information
+
+/-!
+# Data processing for finite observation laws
+
+A fixed channel preserves support containment and contracts KL divergence.
+-/
+
+namespace Rati.Learning
+
+variable {X Y : Type*} [Fintype X] [Fintype Y]
+
+theorem AbsCont.bind {p q : ProbDist X ℝ} (h : AbsCont p q) (K : Channel X Y ℝ) :
+    AbsCont (p.bind K.kernel) (q.bind K.kernel) := by
+  intro y hp hq
+  apply hp
+  rw [ProbDist.bind_apply] at hq ⊢
+  have hz := (Finset.sum_eq_zero_iff_of_nonneg
+    (fun x _ => mul_nonneg (q.nonneg x) ((K x).nonneg y))).mp hq
+  refine Finset.sum_eq_zero fun x hx => ?_
+  by_cases hpx : p x = 0
+  · rw [hpx, zero_mul]
+  · rw [(mul_eq_zero.mp (hz x hx)).resolve_left (h x hpx), mul_zero]
+
+/-- Postprocessing the observation cannot increase KL divergence. -/
+theorem Channel.klDiv_bind_le (K : Channel X Y ℝ) (p q : ProbDist X ℝ) (habs : AbsCont p q) :
+    klDiv (p.bind K.kernel) (q.bind K.kernel) ≤ klDiv p q := by
+  unfold klDiv
+  calc ∑ y : Y, (p.bind K.kernel y) * Real.log (p.bind K.kernel y / q.bind K.kernel y)
+      ≤ ∑ y : Y, ∑ θ : X, (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) := by
+        refine Finset.sum_le_sum fun y _ => ?_
+        simp only [ProbDist.bind_apply]
+        refine log_sum_ineq Finset.univ
+          (fun θ => p θ * K θ y) (fun θ => q θ * K θ y)
+          (fun θ _ => mul_nonneg (p.nonneg θ) ((K θ).nonneg y))
+          (fun θ _ => mul_nonneg (q.nonneg θ) ((K θ).nonneg y))
+          (fun θ _ hne => mul_ne_zero (habs θ (left_ne_zero_of_mul hne))
+            (right_ne_zero_of_mul hne))
+    _ = ∑ θ : X, ∑ y : Y, (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) :=
+        Finset.sum_comm
+    _ = ∑ θ : X, p θ * Real.log (p θ / q θ) := by
+        refine Finset.sum_congr rfl fun θ _ => ?_
+        have hterm : ∀ y : Y,
+            (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) =
+              K θ y * (p θ * Real.log (p θ / q θ)) := by
+          intro y
+          by_cases hK : K θ y = 0
+          · simp [hK]
+          · rw [mul_div_mul_right _ _ hK]
+            ring
+        simp_rw [hterm, ← Finset.sum_mul, (K θ).sum_eq_one, one_mul]
+
+end Rati.Learning
diff --git a/Rati/Learning/Measure.lean b/Rati/Learning/Measure.lean
new file mode 100644
index 0000000..0a0e45e
--- /dev/null
+++ b/Rati/Learning/Measure.lean
@@ -0,0 +1,35 @@
+/-
+Copyright (c) 2026 Rati Contributors. All rights reserved.
+Released under Apache 2.0 license as described in the file LICENSE.
+Authors: Rati Contributors
+-/
+import Rati.Learning.Channel
+import Mathlib.Probability.ProbabilityMassFunction.Integrals
+
+/-!
+# Finite distributions as probability measures
+
+Use `p.toPMF.toMeasure` when a measure-theoretic result calls for the data law.
+On a finite discrete space its integral is Rati's finite expectation.
+-/
+
+namespace Rati.Learning.ProbDist
+
+variable {X : Type*} [Fintype X]
+
+/-- A real-valued finite law as a Mathlib probability mass function. -/
+noncomputable def toPMF (p : ProbDist X ℝ) : PMF X :=
+  PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
+    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.nonneg x), p.sum_eq_one, ENNReal.ofReal_one])
+
+@[simp]
+theorem toPMF_apply (p : ProbDist X ℝ) (x : X) : p.toPMF x = ENNReal.ofReal (p x) :=
+  rfl
+
+theorem integral_toPMF [MeasurableSpace X] [MeasurableSingletonClass X]
+    (p : ProbDist X ℝ) (f : X → ℝ) :
+    ∫ x, f x ∂p.toPMF.toMeasure = p.expect f := by
+  rw [PMF.integral_eq_sum]
+  simp only [toPMF_apply, ENNReal.toReal_ofReal (p.nonneg _), smul_eq_mul, expect]
+
+end Rati.Learning.ProbDist
diff --git a/RatiSLT.lean b/RatiSLT.lean
new file mode 100644
index 0000000..861f0dc
--- /dev/null
+++ b/RatiSLT.lean
@@ -0,0 +1,3 @@
+import RatiSLT.Finite
+import RatiSLT.Batching
+import RatiSLT.Blackwell
diff --git a/RatiSLT/Batching.lean b/RatiSLT/Batching.lean
new file mode 100644
index 0000000..1a3c910
--- /dev/null
+++ b/RatiSLT/Batching.lean
@@ -0,0 +1,52 @@
+/-
+Copyright (c) 2026 Rati Contributors. All rights reserved.
+Released under Apache 2.0 license as described in the file LICENSE.
+Authors: Rati Contributors
+-/
+import RatiSLT.Finite
+import Rati.Learning.Minimax
+import SLT.VolumeScaling.Comparison
+
+/-!
+# Independent batches preserve learning exponents
+
+Both the data law and the model are repeated. The parameter and its prior
+stay fixed. The identity holds even for a misspecified model.
+-/
+
+namespace Rati.SLT
+
+open Rati.Learning SingularLearningTheory MeasureTheory
+
+variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
+variable {d : ℕ} (q : ProbDist X ℝ) (p : (Fin d → ℝ) → ProbDist X ℝ)
+variable {w₀ w : Fin d → ℝ}
+
+/-- Treating a batch of `T` observations as one datum multiplies excess loss by `T`. -/
+theorem excessLoss_iid (h₀ : AbsCont q (p w₀)) (h : AbsCont q (p w)) (T : ℕ) :
+    excessLoss (q.iid T).toPMF.toMeasure (fun v => ((p v).iid T).prob) w₀ w =
+      (T : ℝ) * excessLoss q.toPMF.toMeasure (fun v => (p v).prob) w₀ w := by
+  rw [excessLoss_eq_klDiv_sub _ (fun v => (p v).iid T) (h₀.iid T) (h.iid T),
+    excessLoss_eq_klDiv_sub q p h₀ h, klDiv_iid h, klDiv_iid h₀, mul_sub]
+
+/-- Any fixed positive batch size gives exactly the same sublevel-volume exponents
+on `W`, for the same parameter measure. This transfers existence in both directions. -/
+theorem hasLLCExponentsOn_iid_iff {μ : Measure (Fin d → ℝ)} {W : Set (Fin d → ℝ)}
+    {lam m : ℝ} (h₀ : AbsCont q (p w₀)) (h : ∀ v ∈ W, AbsCont q (p v))
+    {T : ℕ} (hT : 0 < T) :
+    HasLLCExponentsOn μ W
+      (excessLoss (q.iid T).toPMF.toMeasure (fun v => ((p v).iid T).prob) w₀) lam m ↔
+    HasLLCExponentsOn μ W
+      (excessLoss q.toPMF.toMeasure (fun v => (p v).prob) w₀) lam m := by
+  have hpos : 0 < (T : ℝ) := by exact_mod_cast hT
+  have scale := fun v hv => excessLoss_iid q p h₀ (h v hv) T
+  constructor
+  · intro batch
+    exact batch.of_mutually_dominated hpos (inv_pos.mpr hpos)
+      (fun v hv => (scale v hv).le)
+      (fun v hv => by rw [scale v hv, inv_mul_cancel_left₀ hpos.ne'])
+  · intro single
+    exact single.of_bounded_unit' hpos hpos
+      (fun v hv => (scale v hv).ge) (fun v hv => (scale v hv).le)
+
+end Rati.SLT
diff --git a/RatiSLT/Blackwell.lean b/RatiSLT/Blackwell.lean
new file mode 100644
index 0000000..4a7d4d3
--- /dev/null
+++ b/RatiSLT/Blackwell.lean
@@ -0,0 +1,91 @@
+/-
+Copyright (c) 2026 Rati Contributors. All rights reserved.
+Released under Apache 2.0 license as described in the file LICENSE.
+Authors: Rati Contributors
+-/
+import Rati.Learning.DataProcessing
+import RatiSLT.Finite
+import SLT.VolumeScaling.Comparison
+
+/-!
+# Blackwell comparison of singular learning exponents
+
+In a realizable experiment, postprocessing can only shrink the loss. Thus it
+enlarges every sublevel set. A sufficient statistic admits a reconstruction
+channel, so the comparison holds in both directions.
+-/
+
+namespace Rati.SLT
+
+open Rati.Learning SingularLearningTheory MeasureTheory
+
+variable {X Y : Type*} [Fintype X] [Fintype Y]
+  [MeasurableSpace X] [MeasurableSingletonClass X]
+  [MeasurableSpace Y] [MeasurableSingletonClass Y]
+variable {d : ℕ} {K : Channel (Fin d → ℝ) X ℝ} {L : Channel (Fin d → ℝ) Y ℝ}
+  {w₀ w : Fin d → ℝ} {μ : Measure (Fin d → ℝ)} {W : Set (Fin d → ℝ)}
+
+/-- SLT excess loss with the observation law at the reference parameter as data. -/
+noncomputable def experimentLoss (K : Channel (Fin d → ℝ) X ℝ) (w₀ : Fin d → ℝ) :=
+  excessLoss (K w₀).toPMF.toMeasure (fun v => (K v).prob) w₀
+
+theorem experimentLoss_eq_klDiv (h : AbsCont (K w₀) (K w)) :
+    experimentLoss K w₀ w = klDiv (K w₀) (K w) := by
+  rw [experimentLoss, excessLoss_eq_klDiv_sub _ K.kernel (AbsCont.refl _) h,
+    (klDiv_eq_zero_iff (AbsCont.refl _)).mpr rfl, sub_zero]
+
+theorem experimentLoss_le_of_blackwellDominates (hKL : K.BlackwellDominates L)
+    (h : AbsCont (K w₀) (K w)) :
+    experimentLoss L w₀ w ≤ experimentLoss K w₀ w := by
+  obtain ⟨G, rfl⟩ := hKL
+  rw [experimentLoss_eq_klDiv h, experimentLoss_eq_klDiv (K := G.comp K) (h.bind G)]
+  exact G.klDiv_bind_le _ _ h
+
+/-- Garbling can only lower the learning coefficient. At equal coefficients
+it can only increase multiplicity. Both exponents must exist for this comparison. -/
+theorem exponents_le_of_blackwellDominates {lamK mK lamL mL : ℝ}
+    (hKL : K.BlackwellDominates L) (h : ∀ v ∈ W, AbsCont (K w₀) (K v))
+    (hK : HasLLCExponentsOn μ W (experimentLoss K w₀) lamK mK)
+    (hL : HasLLCExponentsOn μ W (experimentLoss L w₀) lamL mL) :
+    lamL < lamK ∨ (lamL = lamK ∧ mK ≤ mL) :=
+  hK.lex_le_of_dominated hL zero_lt_one fun v hv => by
+    rw [one_mul]
+    exact experimentLoss_le_of_blackwellDominates hKL (h v hv)
+
+/-- A statistic is sufficient here if a parameter-independent channel recovers
+the original laws. Recovery is needed only on the parameter region being studied
+and at the reference point. The statistic itself may be randomized. -/
+theorem hasLLCExponentsOn_iff_of_sufficient {lam m : ℝ}
+    (S : Channel X Y ℝ) (R : Channel Y X ℝ)
+    (recover : ∀ v ∈ insert w₀ W, (R.comp (S.comp K)) v = K v)
+    (h : ∀ v ∈ W, AbsCont (K w₀) (K v)) :
+    HasLLCExponentsOn μ W (experimentLoss K w₀) lam m ↔
+    HasLLCExponentsOn μ W (experimentLoss (S.comp K) w₀) lam m := by
+  have reprocess : (S.comp K).BlackwellDominates (R.comp (S.comp K)) := ⟨R, rfl⟩
+  have leKS : ∀ v ∈ W, experimentLoss K w₀ v ≤ 1 * experimentLoss (S.comp K) w₀ v := by
+    intro v hv
+    have hle := experimentLoss_le_of_blackwellDominates reprocess ((h v hv).bind S)
+    have hr : AbsCont ((R.comp (S.comp K)) w₀) ((R.comp (S.comp K)) v) :=
+      ((h v hv).bind S).bind R
+    rw [experimentLoss_eq_klDiv hr, recover w₀ (Set.mem_insert _ _),
+      recover v (Set.mem_insert_of_mem _ hv)] at hle
+    rwa [one_mul, experimentLoss_eq_klDiv (h v hv)]
+  have leSK : ∀ v ∈ W, experimentLoss (S.comp K) w₀ v ≤ 1 * experimentLoss K w₀ v := by
+    intro v hv
+    rw [one_mul]
+    exact experimentLoss_le_of_blackwellDominates ⟨S, rfl⟩ (h v hv)
+  exact ⟨fun hK => hK.of_mutually_dominated zero_lt_one zero_lt_one leKS leSK,
+    fun hS => hS.of_mutually_dominated zero_lt_one zero_lt_one leSK leKS⟩
+
+/-- Blackwell equivalence transfers existence and the exact pair of exponents.
+Support containment is required only for the original experiment. -/
+theorem hasLLCExponentsOn_iff_of_blackwellEquiv {lam m : ℝ}
+    (hKL : K.BlackwellDominates L) (hLK : L.BlackwellDominates K)
+    (h : ∀ v ∈ W, AbsCont (K w₀) (K v)) :
+    HasLLCExponentsOn μ W (experimentLoss K w₀) lam m ↔
+    HasLLCExponentsOn μ W (experimentLoss L w₀) lam m := by
+  obtain ⟨S, rfl⟩ := hKL
+  obtain ⟨R, hR⟩ := hLK
+  exact hasLLCExponentsOn_iff_of_sufficient S R (fun v _ => by rw [hR]) h
+
+end Rati.SLT
diff --git a/RatiSLT/Finite.lean b/RatiSLT/Finite.lean
new file mode 100644
index 0000000..1a55842
--- /dev/null
+++ b/RatiSLT/Finite.lean
@@ -0,0 +1,45 @@
+/-
+Copyright (c) 2026 Rati Contributors. All rights reserved.
+Released under Apache 2.0 license as described in the file LICENSE.
+Authors: Rati Contributors
+-/
+import Rati.Learning.Information
+import Rati.Learning.Measure
+import SLT.Setting
+
+/-!
+# Excess loss for finite observations
+
+The parameter can vary continuously even when the observations are finite.
+The data law need not belong to the model. Support containment is needed only
+at the two parameters being compared, and only on the support of the data.
+-/
+
+namespace Rati.SLT
+
+open Rati.Learning SingularLearningTheory
+
+variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
+variable {d : ℕ} (q : ProbDist X ℝ) (p : (Fin d → ℝ) → ProbDist X ℝ)
+variable {w₀ w : Fin d → ℝ}
+
+/-- A change of reference model subtracts its KL divergence from the data law. -/
+theorem excessLoss_eq_klDiv_sub (h₀ : AbsCont q (p w₀)) (h : AbsCont q (p w)) :
+    excessLoss q.toPMF.toMeasure (fun v => (p v).prob) w₀ w =
+      klDiv q (p w) - klDiv q (p w₀) := by
+  rw [excessLoss, ProbDist.integral_toPMF, ProbDist.expect, klDiv, klDiv, ← Finset.sum_sub_distrib]
+  refine Finset.sum_congr rfl fun x _ => ?_
+  by_cases hx : q x = 0
+  · simp [hx]
+  rw [logDensityRatio, ← mul_sub, Real.log_div hx (h x hx), Real.log_div hx (h₀ x hx),
+    Real.log_div (h₀ x hx) (h x hx)]
+  ring
+
+/-- In a realizable model, zero excess loss identifies the distribution.
+Different parameters may still describe that same distribution. -/
+theorem excessLoss_eq_zero_iff (h : AbsCont (p w₀) (p w)) :
+    excessLoss (p w₀).toPMF.toMeasure (fun v => (p v).prob) w₀ w = 0 ↔ p w₀ = p w := by
+  rw [excessLoss_eq_klDiv_sub _ p (AbsCont.refl _) h,
+    (klDiv_eq_zero_iff (AbsCont.refl _)).mpr rfl, sub_zero, klDiv_eq_zero_iff h]
+
+end Rati.SLT
diff --git a/RatiSLTExamples/ProductCoin.lean b/RatiSLTExamples/ProductCoin.lean
new file mode 100644
index 0000000..4e09a4d
--- /dev/null
+++ b/RatiSLTExamples/ProductCoin.lean
@@ -0,0 +1,51 @@
+/-
+Copyright (c) 2026 Rati Contributors. All rights reserved.
+Released under Apache 2.0 license as described in the file LICENSE.
+Authors: Rati Contributors
+-/
+import RatiSLT
+import SLT.VolumeScaling.LFoldProduct
+
+/-!
+# A coin with a singular family of optimal parameters
+
+The data always show heads. The model assigns heads probability
+`exp (-(∏ i, w i)²)`, so any zero coordinate gives a perfect fit. This
+example uses the volume definition alone. The model can assign zero
+probability to tails and need not satisfy SLT's strict positivity assumptions.
+-/
+
+namespace Rati.SLT.ProductCoin
+
+open Rati.Learning SingularLearningTheory MeasureTheory
+
+variable {d : ℕ}
+
+noncomputable def coin (w : Fin (d + 1) → ℝ) : ProbDist Bool ℝ :=
+  ProbDist.mix (Real.exp (-((∏ i, w i) ^ 2))) (Real.exp_pos _).le
+    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
+    (ProbDist.dirac false) (ProbDist.dirac true)
+
+theorem covers (w : Fin (d + 1) → ℝ) : AbsCont (ProbDist.dirac true) (coin w) := by
+  intro b hb
+  cases b
+  · simp at hb
+  · simp [coin, Real.exp_ne_zero]
+
+theorem loss (w : Fin (d + 1) → ℝ) :
+    excessLoss (ProbDist.dirac (R := ℝ) true).toPMF.toMeasure
+      (fun v => (coin v).prob) 0 w = (∏ i, w i) ^ 2 := by
+  rw [excessLoss_eq_klDiv_sub _ coin (covers 0) (covers w)]
+  simp [klDiv, coin, Real.log_inv]
+
+/-- A fixed positive batch size preserves both the coefficient 1/2 and the
+multiplicity (the number of factors). For two parameters the loss is x²y². -/
+theorem batch_exponents {T : ℕ} (hT : 0 < T) :
+    HasLLCExponentsOn volume (Set.univ.pi fun _ : Fin (d + 1) => Set.Icc (-1 : ℝ) 1)
+      (excessLoss ((ProbDist.dirac (R := ℝ) true).iid T).toPMF.toMeasure
+        (fun v => ((coin v).iid T).prob) 0) (1 / 2) (d + 1) := by
+  rw [hasLLCExponentsOn_iid_iff _ coin (covers 0) (fun v _ => covers v) hT,
+    funext (loss (d := d))]
+  exact (hasLLCOn_prod_sq d).hasLLCExponentsOn (by positivity)
+
+end Rati.SLT.ProductCoin
diff --git a/docs/SLT.md b/docs/SLT.md
new file mode 100644
index 0000000..884b1f4
--- /dev/null
+++ b/docs/SLT.md
@@ -0,0 +1,112 @@
+# Singular learning theory in Rati
+
+Suppose a coin always lands heads. A learner models the probability of heads as
+$\exp(-(xy)^2)$. Either parameter can explain the data perfectly by being zero.
+The excess loss is $x^2y^2$, and the area of the nearly perfect fits in
+$[-1,1]^2$ scales as $\sqrt{\varepsilon}\,|\log \varepsilon|$.
+The learning coefficient is $1/2$ and the multiplicity is $2$.
+
+The [product coin](../RatiSLTExamples/ProductCoin.lean) proves this for any positive
+number of factors. The coefficient stays $1/2$ and the multiplicity counts the
+factors. The result holds for every fixed positive batch size. It uses sublevel
+volumes directly. The coin assigns zero probability to tails at a perfect fit,
+so the example makes no claim about the hypotheses of the general free energy theorem.
+
+## Build and test
+
+Run the following commands at the Rati root with [elan](https://github.com/leanprover/elan)
+installed. Lake uses Lean and Mathlib 4.36 for all targets.
+
+```sh
+lake exe cache get
+lake build RatiSLT RatiSLTExamples
+```
+
+| Command | Scope |
+| --- | --- |
+| `lake build` | Rati's default library |
+| `lake test` | Rati's ordinary examples |
+| `lake build RatiSLT.Blackwell` | Blackwell comparison and its dependencies |
+| `lake build RatiSLTExamples.ProductCoin` | Singular coin example |
+| `lake build SLT` | The full SLT library and the Hironaka proofs it uses |
+
+Working on a single bridge requires only the SLT modules that it imports.
+The default Rati target has no imports from SLT or Hironaka. CI uses stock
+Lean to check the bridges alongside Rati, and builds the full SLT library
+when the vendored sources or workspace configuration change. The full build
+can also be started manually.
+
+## Where to extend the theory
+
+- [Measure](../Rati/Learning/Measure.lean) turns a finite Rati distribution
+  into a Mathlib `PMF`. Integration against `q.toPMF.toMeasure` recovers
+  `q.expect` on a finite discrete space.
+- [Finite](../RatiSLT/Finite.lean) proves that SLT's excess loss is
+  $D_{\mathrm{KL}}(q\Vert p_w)-D_{\mathrm{KL}}(q\Vert p_{w_0})$ when both
+  models cover the support of the data. This also works for misspecified models.
+- [Batching](../RatiSLT/Batching.lean) proves that grouping independent draws
+  into batches of size $T>0$ scales excess loss by $T$ and preserves both
+  sublevel-volume exponents.
+- [Blackwell](../RatiSLT/Blackwell.lean) compares realizable experiments on
+  the same parameter region with the same prior. If $L$ is a garbling of $K$,
+  KL data processing gives $\mathcal L_L(w) \leq \mathcal L_K(w)$.
+  When both exponent pairs exist, $\lambda_L \leq \lambda_K$. At equality
+  the multiplicity can only increase. A reconstruction channel gives equality
+  of the losses and transfers existence of the exponents in either direction.
+  Recovery is needed only on the region under study and at the reference point.
+
+Keep general finite probability and decision theory in `Rati/Learning/`.
+Use `RatiSLT/` for comparisons that need both libraries. Changes to SLT itself
+can be made directly in `vendor/slt/SLT/`. Import the smallest useful module
+so that routine bridge work stays independent of the full resolution proof.
+
+## Upstream sources
+
+Both dependencies are editable Git subtrees. Their upstream Apache 2.0
+licenses, authorship notices and histories are retained.
+
+| Local package | Upstream snapshot |
+| --- | --- |
+| [SLT](../vendor/slt/) | [resolutionorg/slt v4.35.0](https://github.com/resolutionorg/slt/tree/139da97691c25ef5b49ee7736734be4619719bd8) |
+| [Hironaka](../vendor/hironaka/) | [resolutionorg/hironaka v4.35.0](https://github.com/resolutionorg/hironaka/tree/044d89c9455859446fc5e986667319f910e15f4b) |
+
+Rati carries Lean 4.36 compatibility changes to both packages. Hironaka is
+local because the upstream release needs source changes in the analytic
+resolution proofs imported by SLT. The upstream challenge files are
+statement templates and are outside the library targets.
+
+For an upgrade, merge the selected upstream revision with
+`git subtree pull --prefix=vendor/slt https://github.com/resolutionorg/slt <tag>`
+and analogously for Hironaka. Reconcile the local path dependency, toolchain
+and Mathlib revision, refresh the package manifests from Hironaka to SLT to
+the root, and run the three SLT targets before committing the port.
+
+## Choosing a compiler
+
+Stock Lean 4.36 is the default and the compiler used by CI. To try
+[slean 1.24.0](https://github.com/vjeux/slean) with elan, use a separate
+worktree for its build artifacts. In that worktree, run
+
+```sh
+SLEAN_CDN=0 elan run vjeux/slean:v4.36.0-slean.1.24.0 lake build Rati.Learning RatiSLTExamples
+```
+
+We timed `lake build Rati.Learning RatiSLTExamples` on a four-vCPU Linux
+machine with 16 GiB of RAM and `LEAN_NUM_THREADS=4`. Both compilers started
+with separate copies of the same cached Mathlib packages, no project outputs,
+and no other build running. This workload compiles 100 project modules,
+including the learning library and seven SLT modules.
+
+| Wall time | Lean 4.36 | slean 1.24.0 |
+| --- | ---: | ---: |
+| First project build | 96.13 s | 144.25 s |
+| Comment in `ProductCoin` | 5.64 s | 5.77 s |
+| Comment in `Finite` | 6.01 s | 4.74 s |
+| New theorem in `Finite` | 12.32 s | 11.01 s |
+| No changes | 2.03 s | 0.12 s |
+
+The first build was timed once per compiler. The other rows are medians
+of three runs per compiler, alternating which ran first. A comment rebuilt
+one module. Adding a public theorem rebuilt five modules. These results
+cover this workload only. They exclude installation, cache downloads and the
+full resolution proof.
diff --git a/docs/VISION.md b/docs/VISION.md
index ec6b34d..3de4221 100644
--- a/docs/VISION.md
+++ b/docs/VISION.md
@@ -204,11 +204,11 @@ Standard Kolmogorov measure theory assumes an external, complete $\sigma$-algebr
 
 ### 5. Singular Learning Theory (SLT)
 
-**Targets & Formalization Strategy:**
-- Full classical SLT relies on **Hironaka's resolution of singularities**, which is huge (though tackling targeted algebraic/blowup fragments in Lean is increasingly plausible over time).
-- **Near-term / Structural SLT:** Formalize the **volume-scaling / zeta-function** formulation:
-  - Define the RLCT $\lambda$ and multiplicity $m$ from small-loss volume scaling $V(\varepsilon) = \mu(\{w : K(w) < \varepsilon\}) \sim c\,\varepsilon^\lambda |\log \varepsilon|^{m-1}$ (or poles of $\zeta(z) = \int K(w)^z \varphi(w)\,dw$).
-  - Prove free-energy / Bayesian generalization theorems directly from volume scaling, and compute exact RLCTs and phase transitions for concrete toy singular models (e.g., $K(x, y) = x^2 y^2$, rank-1 matrix factorization, simple ReLU/linear networks).
+The [SLT integration](SLT.md) connects finite experiments to the geometry of small-loss parameter sets. The shared workspace includes Resolution's [SLT](../vendor/slt/) and [Hironaka](../vendor/hironaka/) libraries.
+
+- **Proved in Rati.** Excess loss is a difference of KL divergences under support containment. Fixed positive batch sizes preserve both volume exponents. For realizable models, Blackwell garbling can only lower the learning coefficient or, when it stays equal, increase the multiplicity.
+- **Worked model.** The [product coin](../RatiSLTExamples/ProductCoin.lean) has loss $(w_1 \cdots w_d)^2$, learning coefficient $1/2$ and multiplicity $d$ for every positive $d$.
+- **Next questions.** Characterize when a garbling strictly lowers the coefficient. Compute the exponents for matrix factorization models and relate the resulting geometry to decision risk.
 - **Searching for a More Natural Language:**
   - Asymptotics in $n \to \infty$ feel like forcing a structural/geometric phenomenon back into numeric land.
   - Explore non-asymptotic formulations:
diff --git a/lake-manifest.json b/lake-manifest.json
index 44f9d68..12ce618 100644
--- a/lake-manifest.json
+++ b/lake-manifest.json
@@ -11,6 +11,14 @@
    "inputRev": "v4.36.0",
    "inherited": false,
    "configFile": "lakefile.lean"},
+  {"type": "path",
+   "scope": "",
+   "name": "slt",
+   "manifestFile": "lake-manifest.json",
+   "inherited": false,
+   "dir": "vendor/slt",
+   "copy": false,
+   "configFile": "lakefile.toml"},
   {"url": "https://github.com/leanprover-community/plausible",
    "type": "git",
    "subDir": null,
@@ -81,6 +89,14 @@
    "inputRev": "main",
    "inherited": true,
    "configFile": "lakefile.toml"},
+  {"type": "path",
+   "scope": "",
+   "name": "hironaka",
+   "manifestFile": "lake-manifest.json",
+   "inherited": true,
+   "dir": "vendor/slt/../hironaka",
+   "copy": false,
+   "configFile": "lakefile.toml"},
   {"url": "https://github.com/leanprover/lean4-cli",
    "type": "git",
    "subDir": null,
diff --git a/lakefile.toml b/lakefile.toml
index aead443..cf50f9f 100644
--- a/lakefile.toml
+++ b/lakefile.toml
@@ -10,6 +10,10 @@ relaxedAutoImplicit = false
 weak.linter.mathlibStandardSet = true
 maxSynthPendingDepth = 3
 
+[[require]]
+name = "slt"
+path = "vendor/slt"
+
 [[require]]
 name = "mathlib"
 scope = "leanprover-community"
@@ -22,3 +26,10 @@ name = "Rati"
 name = "examples"
 globs = ["examples.+"]
 leanOptions = { weak.linter.hashCommand = false }
+
+[[lean_lib]]
+name = "RatiSLT"
+
+[[lean_lib]]
+name = "RatiSLTExamples"
+globs = ["RatiSLTExamples.+"]
diff --git a/vendor/hironaka/Hironaka/Analytic/ConvSeries/Radius.lean b/vendor/hironaka/Hironaka/Analytic/ConvSeries/Radius.lean
index 05973f8..e35f473 100644
--- a/vendor/hironaka/Hironaka/Analytic/ConvSeries/Radius.lean
+++ b/vendor/hironaka/Hironaka/Analytic/ConvSeries/Radius.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Mathlib.Algebra.Order.Antidiag.Finsupp
@@ -226,7 +227,8 @@ theorem hasSum_sum_degreeSet {g : (Fin m →₀ ℕ) → E} {a : E} (hg : HasSum
   have he := (Equiv.hasSum_iff (Equiv.sigmaFiberEquiv fun ν : Fin m →₀ ℕ => ν.degree)).mpr hg
   refine he.sigma fun n => ?_
   have : Fintype {ν : Fin m →₀ ℕ // ν.degree = n} :=
-    Fintype.ofFinset (degreeSet m n) fun _ => mem_degreeSet
+    Fintype.ofFinset (p := {ν : Fin m →₀ ℕ | ν.degree = n})
+      (degreeSet m n) fun _ => mem_degreeSet
   rw [Finset.sum_subtype (degreeSet m n) (fun _ => mem_degreeSet) g]
   exact hasSum_fintype fun c : {ν : Fin m →₀ ℕ // ν.degree = n} => g c.1
 
@@ -239,7 +241,8 @@ theorem hasSum_sum_antidiagonal {h : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) 
     (Equiv.sigmaFiberEquiv fun p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) => p.1 + p.2)).mpr hh
   refine he.sigma fun ν => ?_
   have : Fintype {p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) // p.1 + p.2 = ν} :=
-    Fintype.ofFinset (Finset.HasAntidiagonal.antidiagonal ν)
+    Fintype.ofFinset (p := {p : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) | p.1 + p.2 = ν})
+      (Finset.HasAntidiagonal.antidiagonal ν)
       fun _ => Finset.HasAntidiagonal.mem_antidiagonal
   rw [Finset.sum_subtype (Finset.HasAntidiagonal.antidiagonal ν)
     (fun _ => Finset.HasAntidiagonal.mem_antidiagonal) h]
diff --git a/vendor/hironaka/Hironaka/Analytic/Germ/Base.lean b/vendor/hironaka/Hironaka/Analytic/Germ/Base.lean
index 9b07ceb..0274352 100644
--- a/vendor/hironaka/Hironaka/Analytic/Germ/Base.lean
+++ b/vendor/hironaka/Hironaka/Analytic/Germ/Base.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Analytic.ConvSeries.Radius
@@ -73,7 +74,8 @@ theorem ennreal_tsum_eq_tsum_sum_degreeSet (g : (Fin n →₀ ℕ) → ℝ≥0
   rw [← (Equiv.sigmaFiberEquiv fun ν : Fin n →₀ ℕ => ν.degree).tsum_eq, ENNReal.tsum_sigma']
   refine tsum_congr fun d => ?_
   have : Fintype {ν : Fin n →₀ ℕ // ν.degree = d} :=
-    Fintype.ofFinset (degreeSet n d) fun _ => mem_degreeSet
+    Fintype.ofFinset (p := {ν : Fin n →₀ ℕ | ν.degree = d})
+      (degreeSet n d) fun _ => mem_degreeSet
   rw [tsum_fintype, Finset.sum_subtype (degreeSet n d) (fun _ => mem_degreeSet) g]
   rfl
 
diff --git a/vendor/hironaka/Hironaka/AnalyticSpace/Oka/Coeff.lean b/vendor/hironaka/Hironaka/AnalyticSpace/Oka/Coeff.lean
index 2995d2c..a9bed24 100644
--- a/vendor/hironaka/Hironaka/AnalyticSpace/Oka/Coeff.lean
+++ b/vendor/hironaka/Hironaka/AnalyticSpace/Oka/Coeff.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.AnalyticSpace.Oka.PolySection
@@ -98,7 +99,7 @@ theorem sum_mul_polyOfCoeff_eq_zero_iff {q N d : ℕ} (P : Fin q → Polynomial
         ∑ jk : Fin q × Fin N, coeffMat P (d + N) N l jk * c jk.1 jk.2 = 0 := by
   constructor
   · intro h l
-    have := congrArg (fun Q => Polynomial.coeff Q l) h
+    have := congrArg (fun Q : Polynomial R => Q.coeff l) h
     simp only [Polynomial.coeff_zero] at this
     rw [coeff_sum_mul_polyOfCoeff] at this
     exact this
diff --git a/vendor/hironaka/Hironaka/AnalyticSpace/Oka/PolySection.lean b/vendor/hironaka/Hironaka/AnalyticSpace/Oka/PolySection.lean
index e5edb58..1cda5fb 100644
--- a/vendor/hironaka/Hironaka/AnalyticSpace/Oka/PolySection.lean
+++ b/vendor/hironaka/Hironaka/AnalyticSpace/Oka/PolySection.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.AnalyticSpace.Oka.Model
@@ -85,7 +86,7 @@ theorem natDegree_polyOfCoeff_lt {N : ℕ} (c : Fin N → R) (hN : 0 < N) :
 
 theorem polyOfCoeff_eq_zero_iff {N : ℕ} (c : Fin N → R) : polyOfCoeff c = 0 ↔ ∀ k, c k = 0 := by
   refine ⟨fun h k => ?_, fun h => by simp [polyOfCoeff, h]⟩
-  simpa [coeff_polyOfCoeff] using congrArg (Polynomial.coeff · (k : ℕ)) h
+  simpa [coeff_polyOfCoeff] using congrArg (fun P : Polynomial R => P.coeff k) h
 
 end Algebra
 
diff --git a/vendor/hironaka/Hironaka/Manifold/BlowUp/Lift.lean b/vendor/hironaka/Hironaka/Manifold/BlowUp/Lift.lean
index e26388f..ab571c3 100644
--- a/vendor/hironaka/Hironaka/Manifold/BlowUp/Lift.lean
+++ b/vendor/hironaka/Hironaka/Manifold/BlowUp/Lift.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.BlowUp.Charts
@@ -271,7 +272,8 @@ include hc in
 /-- `u_{σ i} · D_k(u) = (g ∘ π_i)(u)_{τ k}`. -/
 theorem mul_liftDir (k : Fin c) {u : Fin n → 𝕜} (hu : blowUpChartMap σ i u ∈ V₁) :
     u (σ i) * liftDir σ τ i g k u = g (blowUpChartMap σ i u) (τ k) :=
-  mul_coordQuot (σ i) _ (fun _ hv h0 => normalComp_eq_zero hc k hv h0) hu
+  mul_coordQuot (σ i) _ (N := blowUpChartMap σ i ⁻¹' V₁)
+    (fun _ hv h0 => normalComp_eq_zero hc k hv h0) hu
 
 variable (hV₂ : IsOpen V₂) {g' : (Fin n → 𝕜) → (Fin n → 𝕜)} (hg₁ : Set.BijOn g V₁ V₂)
   (hg' : AnalyticOnNhd 𝕜 g' V₂) (hgg' : ∀ x ∈ V₁, g' (g x) = x)
diff --git a/vendor/hironaka/Hironaka/Manifold/BlowUp/Transform/DerivChart.lean b/vendor/hironaka/Hironaka/Manifold/BlowUp/Transform/DerivChart.lean
index a64b71e..65cdcdd 100644
--- a/vendor/hironaka/Hironaka/Manifold/BlowUp/Transform/DerivChart.lean
+++ b/vendor/hironaka/Hironaka/Manifold/BlowUp/Transform/DerivChart.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Algebra.Local.Chart
@@ -230,7 +231,7 @@ theorem chartRingHom_chartDerivRing_eq_coordDerivStalk (j : Fin n) (g : chartRin
         refine Finset.sum_congr rfl fun m _ => ?_
         rw [Derivation.smul_apply, smul_eq_mul, κ.awayPderiv_algebraMap j m f]
         rfl
-      rw [hL, map_add, map_sum, hχ]
+      rw [hL, χ.map_add, map_sum, hχ]
       have hR : ∀ m, coordDerivStalk E ψ Φ hΦ.mem_maximalAtlas ha' (τ j)
           (germMap π h.contMDiff a' (κ.x m)) * germMap π h.contMDiff a' (κ.pderiv m f) =
             if m < j then coord E ψ Φ hΦ.mem_maximalAtlas ha' (τ m) *
@@ -284,11 +285,11 @@ theorem chartRingHom_chartDerivRing_eq_coordDerivStalk (j : Fin n) (g : chartRin
   · intro z w hz hw ihz ihw
     change χ (κ.chartDerivRing r j (⟨z, hz⟩ + ⟨w, hw⟩)) =
       coordDerivStalk E ψ Φ hΦ.mem_maximalAtlas ha' (τ j) (χ (⟨z, hz⟩ + ⟨w, hw⟩))
-    rw [map_add, map_add, ihz, ihw, map_add, map_add]
+    rw [map_add, χ.map_add, ihz, ihw, χ.map_add, map_add]
   · intro z w hz hw ihz ihw
     change χ (κ.chartDerivRing r j (⟨z, hz⟩ * ⟨w, hw⟩)) =
       coordDerivStalk E ψ Φ hΦ.mem_maximalAtlas ha' (τ j) (χ (⟨z, hz⟩ * ⟨w, hw⟩))
-    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ihz, ihw,
+    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, χ.map_add, map_mul, map_mul, ihz, ihw,
       map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
 
 end Formulas
diff --git a/vendor/hironaka/Hironaka/Manifold/DirectLimit/Chain.lean b/vendor/hironaka/Hironaka/Manifold/DirectLimit/Chain.lean
index 073ffdf..f9728a2 100644
--- a/vendor/hironaka/Hironaka/Manifold/DirectLimit/Chain.lean
+++ b/vendor/hironaka/Hironaka/Manifold/DirectLimit/Chain.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.FiniteSuccession.Functor.Triple
@@ -76,7 +77,7 @@ variable (c : OpenEmbeddingChain.{u} 𝕜 E)
 /-- The composite embedding `X n → X m` for `n ≤ m`, `ι (m-1) ∘ ⋯ ∘ ι n`
 (`Nat.leRecOn`). -/
 def iter : ∀ {n m : ℕ}, n ≤ m → AnalyticMap (c.X n) (c.X m) := fun {n _} h =>
-  Nat.leRecOn (C := fun k => AnalyticMap (c.X n) (c.X k)) h (fun {k} g => (c.ι k).comp g)
+  Nat.leRecOn (motive := fun k => AnalyticMap (c.X n) (c.X k)) h (fun {k} g => (c.ι k).comp g)
     ContMDiffMap.id
 
 /-- The composite from a piece to itself is the identity. -/
diff --git a/vendor/hironaka/Hironaka/Manifold/DirectLimit/Manifold.lean b/vendor/hironaka/Hironaka/Manifold/DirectLimit/Manifold.lean
index 80a3d55..8f0ca5c 100644
--- a/vendor/hironaka/Hironaka/Manifold/DirectLimit/Manifold.lean
+++ b/vendor/hironaka/Hironaka/Manifold/DirectLimit/Manifold.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.DirectLimit.Chain
@@ -276,6 +277,7 @@ instance limitIsManifold : IsManifold 𝓘(𝕜, E) ω c.Limit := by
       (c.toLimit n ⁻¹' Set.range (c.toLimit m) ∩ φ.source ∩ c.transition n m ⁻¹' ψ.source) :=
     (c.contMDiffOn_transition n m).mono fun x hx => hx.1.1
   rw [contMDiffOn_iff_of_mem_maximalAtlas' (IsManifold.subset_maximalAtlas hφ)
+    (s := c.toLimit n ⁻¹' Set.range (c.toLimit m) ∩ φ.source ∩ c.transition n m ⁻¹' ψ.source)
     (IsManifold.subset_maximalAtlas hψ) (fun x hx => hx.1.2) fun x hx => hx.2] at h1
   simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
     modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
diff --git a/vendor/hironaka/Hironaka/Manifold/FiniteSuccession/CompatibleFamily/Defs.lean b/vendor/hironaka/Hironaka/Manifold/FiniteSuccession/CompatibleFamily/Defs.lean
index d1f1b9b..264e959 100644
--- a/vendor/hironaka/Hironaka/Manifold/FiniteSuccession/CompatibleFamily/Defs.lean
+++ b/vendor/hironaka/Hironaka/Manifold/FiniteSuccession/CompatibleFamily/Defs.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.FiniteSuccession.Defs
@@ -321,7 +322,7 @@ variable {M : AnalyticManifold.{u} 𝕜 E} (S : FiniteSuccession M)
 case `a = 0`). -/
 def stageMapLE {a b : Fin (S.length + 1)} (hab : a ≤ b) :
     AnalyticMap (S.stage b) (S.stage a) :=
-  Nat.leRecOn (C := fun k => (hk : k < S.length + 1) →
+  Nat.leRecOn (motive := fun k => (hk : k < S.length + 1) →
       AnalyticMap (finStages M S.later ⟨k, hk⟩) (S.stage a))
     (n := a.1) (m := b.1) hab
     (fun {k} f hk => (f (Nat.lt_of_succ_lt hk)).comp (S.map ⟨k, Nat.lt_of_succ_lt_succ hk⟩))
diff --git a/vendor/hironaka/Hironaka/Manifold/FiniteSuccession/Functor/ToSuccessionPushforward.lean b/vendor/hironaka/Hironaka/Manifold/FiniteSuccession/Functor/ToSuccessionPushforward.lean
index 45d6d47..d519efb 100644
--- a/vendor/hironaka/Hironaka/Manifold/FiniteSuccession/Functor/ToSuccessionPushforward.lean
+++ b/vendor/hironaka/Hironaka/Manifold/FiniteSuccession/Functor/ToSuccessionPushforward.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.FiniteSuccession.Functor.Pushforward
@@ -284,6 +285,7 @@ theorem heq_mapOf_cons_succ (P : PushforwardStage ψ s T₀) (hne : Z.Nonempty)
   heq_blowUpπ_imageVal_of_eq (stageAux_cons_succ hZ R P hne i (Nat.lt_succ_of_lt hi))
     ((FiniteSuccession.cons _ hZ R).centerSub (i + 1) hi)
 
+set_option maxHeartbeats 400000 in
 /-- **The peeling lemma**: for a nonempty first centre `Z`, the push-forward of `cons hZ R` started
 at `P` is `cons` of the pushed-forward centre `(j_0)_* Z` and the push-forward of `R` started at the
 first blow-up step. -/
diff --git a/vendor/hironaka/Hironaka/Manifold/IdealSheaf/Deriv.lean b/vendor/hironaka/Hironaka/Manifold/IdealSheaf/Deriv.lean
index 5e9f971..bc59273 100644
--- a/vendor/hironaka/Hironaka/Manifold/IdealSheaf/Deriv.lean
+++ b/vendor/hironaka/Hironaka/Manifold/IdealSheaf/Deriv.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.IdealSheaf.Order
@@ -112,7 +113,9 @@ theorem derivative_stalkIdeal_eq_span {U : Opens M} {k : ℕ}
   have hbφ : b ∈ φ.source := hV hb
   rw [hf b (hVU hb), ← range_germ_map (homOfLE hVU) hb f,
     Ideal.derivative_span_eq_of_span _ (coordDerivStalk_mem_span ψ φ hφ hbφ)]
-  refine congrArg Ideal.span (congrArg (_ ∪ ·) (congrArg Set.iUnion (funext fun i => ?_)))
+  refine congrArg Ideal.span ?_
+  congr 1
+  refine congrArg Set.iUnion (funext fun i => ?_)
   rw [← Set.range_comp]
   refine congrArg Set.range (funext fun j => ?_)
   exact coordDerivStalk_germ E ψ φ hφ hbφ V hV hb i _
diff --git a/vendor/hironaka/Hironaka/Manifold/Sheaf/LocalRing.lean b/vendor/hironaka/Hironaka/Manifold/Sheaf/LocalRing.lean
index 6adac5a..3ed0c1e 100644
--- a/vendor/hironaka/Hironaka/Manifold/Sheaf/LocalRing.lean
+++ b/vendor/hironaka/Hironaka/Manifold/Sheaf/LocalRing.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.Sheaf.ContMDiff
@@ -66,7 +67,7 @@ theorem contMDiffSheafCommRing.isUnit_stalk_iff {x : M}
     let V : Opens M := ⟨Subtype.val '' V₀, U.2.isOpenMap_subtype_val V₀ hV₀⟩
     have hUV : V ≤ U := Subtype.coe_image_subset (U : Set M) V₀
     have hV : V₀ = Set.range (Set.inclusion hUV) := by
-      convert! (Set.range_inclusion hUV).symm
+      rw [Set.range_inclusion hUV]
       ext y
       change _ ↔ y ∈ Subtype.val ⁻¹' Subtype.val '' V₀
       rw [Set.preimage_image_eq _ Subtype.coe_injective]
diff --git a/vendor/hironaka/Hironaka/Resolution/Algebraic/Monomial/Restrict/Rename.lean b/vendor/hironaka/Hironaka/Resolution/Algebraic/Monomial/Restrict/Rename.lean
index ab0ab6d..8abfc4c 100644
--- a/vendor/hironaka/Hironaka/Resolution/Algebraic/Monomial/Restrict/Rename.lean
+++ b/vendor/hironaka/Hironaka/Resolution/Algebraic/Monomial/Restrict/Rename.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Resolution.Algebraic.Monomial.State
@@ -124,7 +125,7 @@ variable {ρ σ : ℕ → ℕ} {D P : MonomialState} (h : Rel ρ σ D P)
 include h
 
 theorem injOn_of_subset {T : Finset ℕ} (hT : ∀ c ∈ T, c < D.nextComp) : Set.InjOn ρ T :=
-  h.mono.injOn.mono hT
+  h.mono.injOn.mono fun _ hc => hT _ hc
 
 theorem injOn_face {T : Finset ℕ} (hT : T ∈ D.nerve) : Set.InjOn ρ T :=
   h.injOn_of_subset fun _ hc => D.lt_nextComp_of_mem hT hc
diff --git a/vendor/hironaka/Hironaka/Resolution/Analytic/Functor/Family.lean b/vendor/hironaka/Hironaka/Resolution/Analytic/Functor/Family.lean
index cdc41c4..e94646e 100644
--- a/vendor/hironaka/Hironaka/Resolution/Analytic/Functor/Family.lean
+++ b/vendor/hironaka/Hironaka/Resolution/Analytic/Functor/Family.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.FiniteSuccession.Functor.LocalCover
@@ -402,7 +403,9 @@ theorem finite_nonempty_pullback_inclusion {M : AnalyticManifold.{u} 𝕜 E} (T
     (U : Opens M) (hfin : Finite {j // T.F.hyp j ≠ ∅}) :
     Finite {j // (T.pullback (M.inclusion U) (isLocalDiffeomorph_inclusion M U)).F.hyp j ≠ ∅} := by
   have hfin' : {j | T.F.hyp j ≠ ∅}.Finite := Set.finite_coe_iff.mp hfin
-  refine Set.finite_coe_iff.mpr (hfin'.subset ?_)
+  refine Set.finite_coe_iff.mpr (show Set.Finite
+    {j | (T.pullback (M.inclusion U) (isLocalDiffeomorph_inclusion M U)).F.hyp j ≠ ∅} from ?_)
+  refine hfin'.subset ?_
   intro j hj he
   exact hj (by change ⇑(M.inclusion U) ⁻¹' T.F.hyp j = ∅; rw [he, Set.preimage_empty])
 
diff --git a/vendor/hironaka/Hironaka/Resolution/Analytic/Functor/FibreProductRestrict.lean b/vendor/hironaka/Hironaka/Resolution/Analytic/Functor/FibreProductRestrict.lean
index 39b7bac..2445ac5 100644
--- a/vendor/hironaka/Hironaka/Resolution/Analytic/Functor/FibreProductRestrict.lean
+++ b/vendor/hironaka/Hironaka/Resolution/Analytic/Functor/FibreProductRestrict.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Resolution.Analytic.Functor.Family
@@ -98,7 +99,7 @@ theorem isInducing_prodMk (hg₂ : IsCoprodOfOpenEmbeddings g₂) :
     have hopen : IsOpen (⇑p₁ '' Z₀) := by
       rw [himg]
       exact (Φ.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source
-        fun w hw => hw.1.2).mpr hZ₀o
+        fun w (hw : w ∈ Z₀) => hw.1.2).mpr hZ₀o
     refine ⟨(⇑p₁ '' Z₀) ×ˢ V j, (hopen.prod (hVclo j).2).mem_nhds ⟨⟨z, hzZ₀, rfl⟩, hj⟩, ?_⟩
     rintro w ⟨⟨w', hw', hww'⟩, hw₂⟩
     have hw'₂ : w' ∈ p₂ ⁻¹' V j := hw'.2
diff --git a/vendor/hironaka/Hironaka/Resolution/Analytic/MaximalContact/Propagation.lean b/vendor/hironaka/Hironaka/Resolution/Analytic/MaximalContact/Propagation.lean
index fa2c72a..06e996e 100644
--- a/vendor/hironaka/Hironaka/Resolution/Analytic/MaximalContact/Propagation.lean
+++ b/vendor/hironaka/Hironaka/Resolution/Analytic/MaximalContact/Propagation.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.IdealSheaf.Basic
@@ -139,7 +140,8 @@ theorem locallyIsoEquivalent_on_nhd (I : AnalyticManifold.IdealSheaf M) {m : ℕ
     filter_upwards [(continuous_subtype_val.tendsto q₀).eventually (W.2.eventually_mem hpW)]
       with x hx
     change extendSection 𝕜 E g (Φ x.1) = extendSection 𝕜 E (sectionOfContMDiffOn _ W hW) x.1
-    rw [extendSection_of_mem 𝕜 E _ hx, sectionOfContMDiffOn_apply]
+    rw [extendSection_of_mem 𝕜 E (sectionOfContMDiffOn _ W hW) hx,
+      sectionOfContMDiffOn_apply]
     rfl
   -- the stalks at `p` of `Φ₀^*J` and `ι₀^*J`
   have hkey : ∀ J : AnalyticManifold.IdealSheaf M,
@@ -365,7 +367,8 @@ theorem locallyIsoEquivalent_on_nhd (I : AnalyticManifold.IdealSheaf M) {m : ℕ
           with x hx
         change extendSection 𝕜 E (chartSection E ψ e' he' i) (Φ x.1) =
           extendSection 𝕜 E (sectionOfContMDiffOn _ W (hWi i)) x.1
-        rw [extendSection_of_mem 𝕜 E _ hx, sectionOfContMDiffOn_apply,
+        rw [extendSection_of_mem 𝕜 E (sectionOfContMDiffOn _ W (hWi i)) hx,
+          sectionOfContMDiffOn_apply,
           extendSection_of_mem 𝕜 E _ (hΦ.apply_mem_source hx.1)]
         rfl
       rw [hgerm, ← map_sub]
diff --git a/vendor/hironaka/Hironaka/Resolution/Analytic/OrderReduction/Step21Defs.lean b/vendor/hironaka/Hironaka/Resolution/Analytic/OrderReduction/Step21Defs.lean
index 1cff4ba..8b57b57 100644
--- a/vendor/hironaka/Hironaka/Resolution/Analytic/OrderReduction/Step21Defs.lean
+++ b/vendor/hironaka/Hironaka/Resolution/Analytic/OrderReduction/Step21Defs.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Manifold.Snc.Defs
@@ -45,7 +46,8 @@ namespace HypersurfaceFamily
 variable {M : Type u} (F : HypersurfaceFamily M) (hF : Finite {j // F.hyp j ≠ ∅})
 
 /-- The finite set of nonempty members of a family with finitely many of them. -/
-def nonemptyFinset : Finset F.ι := (Set.finite_coe_iff.mp hF).toFinset
+def nonemptyFinset : Finset F.ι :=
+  (show Set.Finite {j : F.ι | F.hyp j ≠ ∅} from Set.finite_coe_iff.mp hF).toFinset
 
 theorem mem_nonemptyFinset (j : F.ι) : j ∈ F.nonemptyFinset hF ↔ F.hyp j ≠ ∅ :=
   Set.Finite.mem_toFinset _
diff --git a/vendor/hironaka/Hironaka/Resolution/Analytic/Principalization/Assembly.lean b/vendor/hironaka/Hironaka/Resolution/Analytic/Principalization/Assembly.lean
index 37a8ee0..007d929 100644
--- a/vendor/hironaka/Hironaka/Resolution/Analytic/Principalization/Assembly.lean
+++ b/vendor/hironaka/Hironaka/Resolution/Analytic/Principalization/Assembly.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Hironaka.Resolution.Analytic.Principalization.DisjoinInput
@@ -85,7 +86,8 @@ theorem finite_nonempty_restrictTriple
     (hW : IsCompact (closure (W : Set M))) :
     Finite {j // (restrictTriple T W).F.hyp j ≠ ∅} := by
   have hfin := T.isSnc.finite_of_isCompact hW
-  refine Set.finite_coe_iff.mpr (hfin.subset fun j hj => ?_)
+  refine Set.finite_coe_iff.mpr (show Set.Finite {j | (restrictTriple T W).F.hyp j ≠ ∅} from ?_)
+  refine hfin.subset fun j hj => ?_
   obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hj
   exact ⟨x.1, hx, subset_closure x.2⟩
 
diff --git a/vendor/hironaka/Hironaka/Scheme/BlowUp/Rees/Defs.lean b/vendor/hironaka/Hironaka/Scheme/BlowUp/Rees/Defs.lean
index 8a6b6a4..d927f09 100644
--- a/vendor/hironaka/Hironaka/Scheme/BlowUp/Rees/Defs.lean
+++ b/vendor/hironaka/Hironaka/Scheme/BlowUp/Rees/Defs.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Mathlib.RingTheory.GradedAlgebra.RingHom
@@ -80,8 +81,8 @@ theorem reesAlgebra.coeff_mem_pow (p : reesAlgebra I) (n : ℕ) : (p : R[X]).coe
 theorem reesAlgebra.eq_monomial_of_mem_grading {n : ℕ} {p : reesAlgebra I}
     (hp : p ∈ reesAlgebra.grading I n) :
     (p : R[X]) = monomial n ((p : R[X]).coeff n) ∧ (p : R[X]).coeff n ∈ I ^ n := by
-  refine ⟨Polynomial.ext fun j => ?_, reesAlgebra.coeff_mem_pow p n⟩
-  rw [coeff_monomial]
+  refine ⟨AddMonoidAlgebra.ext <| Finsupp.ext fun j => ?_, reesAlgebra.coeff_mem_pow p n⟩
+  rw [coeff_monomial_apply]
   split_ifs with h
   · rw [h]
   · exact reesAlgebra.coeff_eq_zero_of_mem_grading hp (Ne.symm h)
@@ -89,7 +90,7 @@ theorem reesAlgebra.eq_monomial_of_mem_grading {n : ℕ} {p : reesAlgebra I}
 /-- An element of the Rees algebra that is a monomial of degree `i` lies in the `i`-th piece. -/
 theorem reesAlgebra.mem_grading_of_coe_eq_monomial {i : ℕ} {p : reesAlgebra I} {c : R}
     (hp : (p : R[X]) = monomial i c) : p ∈ reesAlgebra.grading I i :=
-  fun j hj => by rw [hp, coeff_monomial, ite_eq_right (Ne.symm hj)]
+  fun j hj => by rw [hp, coeff_monomial_apply, ite_eq_right (Ne.symm hj)]
 
 /-- The `n`-th piece consists of the monomials `c tⁿ`, `c ∈ I ^ n`. -/
 theorem reesAlgebra.mem_grading_iff_exists {n : ℕ} {p : reesAlgebra I} :
diff --git a/vendor/hironaka/lake-manifest.json b/vendor/hironaka/lake-manifest.json
index ba102f8..37a6e04 100644
--- a/vendor/hironaka/lake-manifest.json
+++ b/vendor/hironaka/lake-manifest.json
@@ -5,17 +5,17 @@
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
+   "rev": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "name": "mathlib",
    "manifestFile": "lake-manifest.json",
-   "inputRev": "v4.35.0",
+   "inputRev": "v4.36.0",
    "inherited": false,
    "configFile": "lakefile.lean"},
   {"url": "https://github.com/leanprover-community/plausible",
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "dfa4f38190d07c37e315953e08b90fe2d95b3c24",
+   "rev": "054b228ce0ac61d767c6e71ba73a24728f191b72",
    "name": "plausible",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
@@ -25,7 +25,7 @@
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "d6b4c7be5be75ec4917c873ac50c756dc1436372",
+   "rev": "4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9",
    "name": "LeanSearchClient",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
@@ -35,7 +35,7 @@
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93",
+   "rev": "8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0",
    "name": "importGraph",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
@@ -45,7 +45,7 @@
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "df72b022e558978a1c50264cfc4d7fec86fa8e04",
+   "rev": "2f0f3520daeac2d9310ff25b7a877a0e5cdaa203",
    "name": "proofwidgets",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
@@ -55,7 +55,7 @@
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "4a174c490d8707121c4a9290800489f105d85e07",
+   "rev": "66ff77cf0c4c898799e4b94d14db55f7a02d0c5a",
    "name": "aesop",
    "manifestFile": "lake-manifest.json",
    "inputRev": "master",
@@ -65,7 +65,7 @@
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
+   "rev": "ff055a2fcc835935e0ae607339b455a5f5896b4b",
    "name": "Qq",
    "manifestFile": "lake-manifest.json",
    "inputRev": "master",
@@ -75,7 +75,7 @@
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "66e469188fe07963e5cf666c7d4433f45b8131c5",
+   "rev": "b4b25a3886a16daacaf6615c2eea7170a6e8f458",
    "name": "batteries",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
@@ -85,10 +85,10 @@
    "type": "git",
    "subDir": null,
    "scope": "leanprover",
-   "rev": "c24fe6078c630e89b489bffe59b3e20ac30d12c8",
+   "rev": "50810f72af7618bee62fe9800dc26e806c188703",
    "name": "Cli",
    "manifestFile": "lake-manifest.json",
-   "inputRev": "v4.35.0",
+   "inputRev": "v4.36.0",
    "inherited": true,
    "configFile": "lakefile.toml"}],
  "name": "hironaka",
diff --git a/vendor/hironaka/lakefile.toml b/vendor/hironaka/lakefile.toml
index 2fcce72..af81db8 100644
--- a/vendor/hironaka/lakefile.toml
+++ b/vendor/hironaka/lakefile.toml
@@ -1,3 +1,4 @@
+# Modified by Rati contributors for the shared Lean 4.36 workspace.
 # Hironaka's resolution of singularities in characteristic zero, formalized in Lean 4 over Mathlib:
 # the library `Hironaka`
 # (schemes, analytic manifolds and analytic spaces) and the worked examples `HironakaExamples`.
@@ -22,11 +23,11 @@ maxSynthPendingDepth = 3
 [[require]]
 name = "mathlib"
 scope = "leanprover-community"
-rev = "v4.35.0"
+rev = "v4.36.0"
 
 [[lean_lib]]
+# Keep porting warnings visible while accepting upstream uses of deprecated Mathlib names.
 name = "Hironaka"
-leanOptions = { warningAsError = true }
 
 [[lean_lib]]
 name = "HironakaExamples"
diff --git a/vendor/hironaka/lean-toolchain b/vendor/hironaka/lean-toolchain
index a6aff06..00f8483 100644
--- a/vendor/hironaka/lean-toolchain
+++ b/vendor/hironaka/lean-toolchain
@@ -1 +1 @@
-leanprover/lean4:v4.35.0
+leanprover/lean4:v4.36.0
diff --git a/vendor/slt/SLT/Analysis/Calculus/InverseFunctionTheorem/InjOn.lean b/vendor/slt/SLT/Analysis/Calculus/InverseFunctionTheorem/InjOn.lean
index 17088cd..543a032 100644
--- a/vendor/slt/SLT/Analysis/Calculus/InverseFunctionTheorem/InjOn.lean
+++ b/vendor/slt/SLT/Analysis/Calculus/InverseFunctionTheorem/InjOn.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Claude
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Mathlib.Analysis.Calculus.ContDiff.Operations
@@ -63,7 +64,7 @@ theorem Set.InjOn.injOn_det_fderiv_ne_zero [FiniteDimensional ℝ E] {f : E →
     (hinj : InjOn f (s ∩ f ⁻¹' t)) (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s)
     (hcl : MapsTo f s (closure t)) : InjOn f {x | x ∈ s ∧ (fderiv ℝ f x).det ≠ 0} := by
   have hstrict : ∀ x ∈ s, HasStrictFDerivAt f (fderiv ℝ f x) x := fun x hx =>
-    (hf.contDiffAt (hs.mem_nhds hx)).hasStrictFDerivAt one_ne_zero
+    (hf.contDiffAt (hs.mem_nhds hx)).hasStrictFDerivAt_fderiv one_ne_zero
   have hsurj : ∀ x, (fderiv ℝ f x).det ≠ 0 → ((fderiv ℝ f x : E →L[ℝ] E) : E →ₗ[ℝ] E).range = ⊤ :=
     fun x hx => LinearMap.range_eq_top.mpr ((Module.End.isUnit_iff _).mp
       ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))).2
diff --git a/vendor/slt/SLT/Analysis/Meromorphic/HalfPlaneGlue.lean b/vendor/slt/SLT/Analysis/Meromorphic/HalfPlaneGlue.lean
index 09efe99..00e8011 100644
--- a/vendor/slt/SLT/Analysis/Meromorphic/HalfPlaneGlue.lean
+++ b/vendor/slt/SLT/Analysis/Meromorphic/HalfPlaneGlue.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Mathlib.Analysis.Meromorphic.Basic
@@ -123,11 +124,13 @@ theorem exists_meromorphic_glue (ζ : ℂ → ℂ) (a : ℝ) {P : Set ℂ} (hPc
       have : (N : ℝ) ≤ M := by exact_mod_cast hNM
       linarith
     have hf : AnalyticOnNhd ℂ (G N) ({z : ℂ | a - N < z.re} \ P) := fun z hz ↦
-      DifferentiableOn.analyticAt (fun w hw ↦ (hGd N w hw.1 hw.2).differentiableWithinAt)
+      DifferentiableOn.analyticAt (fun w (hw : w ∈ {z : ℂ | a - N < z.re} \ P) ↦
+          (hGd N w hw.1 hw.2).differentiableWithinAt)
         ((hopen N).mem_nhds hz)
     have hg : AnalyticOnNhd ℂ (G M) ({z : ℂ | a - N < z.re} \ P) := fun z hz ↦
       DifferentiableOn.analyticAt
-        (fun w hw ↦ (hGd M w (hNM' w hw.1) hw.2).differentiableWithinAt)
+        (fun w (hw : w ∈ {z : ℂ | a - N < z.re} \ P) ↦
+          (hGd M w (hNM' w hw.1) hw.2).differentiableWithinAt)
         ((hopen N).mem_nhds hz)
     refine hf.eqOn_of_preconnected_of_eventuallyEq hg
       (isPreconnected_halfPlane_diff_countable _ hPc) (z₀ := ((a + 1 : ℝ) : ℂ))
diff --git a/vendor/slt/SLT/BayesGibbs/CompactPosterior/RatioProbability.lean b/vendor/slt/SLT/BayesGibbs/CompactPosterior/RatioProbability.lean
index 70fed79..7e363c2 100644
--- a/vendor/slt/SLT/BayesGibbs/CompactPosterior/RatioProbability.lean
+++ b/vendor/slt/SLT/BayesGibbs/CompactPosterior/RatioProbability.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.FreeEnergy.StochasticAsymptotics
@@ -37,7 +38,7 @@ theorem tendstoInMeasure_finite_pi_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fi
   have hi i := (tendstoInMeasure_iff_norm.mp (h i)) ε hε
   have hsum : Tendsto (fun n ↦ ∑ i, P {ω | ε ≤ ‖X n ω i‖}) atTop (𝓝 0) := by
     simpa only [Pi.zero_apply, sub_zero, Finset.sum_const_zero] using
-      tendsto_finset_sum Finset.univ (fun i _ ↦ hi i)
+      tendsto_finsetSum Finset.univ (fun i _ ↦ hi i)
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
     (fun _ ↦ bot_le) fun n ↦ ?_
   refine (measure_mono ?_).trans (measure_iUnion_fintype_le P _)
diff --git a/vendor/slt/SLT/ChartForm/Chart.lean b/vendor/slt/SLT/ChartForm/Chart.lean
index e6be658..1b7a0c8 100644
--- a/vendor/slt/SLT/ChartForm/Chart.lean
+++ b/vendor/slt/SLT/ChartForm/Chart.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Chris Elliott, Claude
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.PartialResolution.Structural.Terminal
@@ -280,7 +281,7 @@ theorem _root_.Analytic.IsMonomialChart.exists_resolutionChartData {K : (Fin n 
         (hcube.image hΦc).measure_lt_top).ne
       (fun z hz => ((hψdiff z (hcubeW' hz.1)).hasFDerivAt.hasFDerivWithinAt).congr
         (hΦeq.mono inter_subset_left) (hΦeq hz.1))
-      ((hc'.injOn.mono fun z hz =>
+      ((hc'.injOn.mono fun z (hz : z ∈ s₀) =>
         (⟨hcubeW' hz.1, hz.2⟩ : z ∈ W' ∧ monomialEval z (h.filter fun k => b k = 0) ≠ 0)).congr
         (hΦeq.mono inter_subset_left).symm)
   set Nz := Metric.closedBall (0 : Fin n → ℝ) ϱ ∩
diff --git a/vendor/slt/SLT/FreeEnergy/ChartQuotient.lean b/vendor/slt/SLT/FreeEnergy/ChartQuotient.lean
index 91b440e..4cce2fa 100644
--- a/vendor/slt/SLT/FreeEnergy/ChartQuotient.lean
+++ b/vendor/slt/SLT/FreeEnergy/ChartQuotient.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.FreeEnergy.LocalQuotient
@@ -120,6 +121,7 @@ theorem exists_analytic_quotient_of_chart {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs
     have hO : IsOpen (Metric.ball a₀ (ε a₀) ∩ Metric.ball a₁ (ε a₁)) :=
       Metric.isOpen_ball.inter Metric.isOpen_ball
     refine Set.EqOn.of_subset_closure
+      (t := Metric.ball a₀ (ε a₀) ∩ Metric.ball a₁ (ε a₁))
       (s := (Metric.ball a₀ (ε a₀) ∩ Metric.ball a₁ (ε a₁)) ∩ {u | P u ≠ 0}) ?_
       (fun v hv ↦ (hG a₀ h₀ v hv.1).1.continuousAt.continuousWithinAt)
       (fun v hv ↦ (hG a₁ h₁ v hv.2).1.continuousAt.continuousWithinAt) inter_subset_left
diff --git a/vendor/slt/SLT/FreeEnergy/Discharge.lean b/vendor/slt/SLT/FreeEnergy/Discharge.lean
index ed3e89b..682691a 100644
--- a/vendor/slt/SLT/FreeEnergy/Discharge.lean
+++ b/vendor/slt/SLT/FreeEnergy/Discharge.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.FreeEnergy.SamplewiseResolution
@@ -314,8 +315,10 @@ theorem ae_continuousOn_tail (I : FundamentalConditionI s q f K W)
     (hcont : ∀ᵐ x ∂q, ContinuousOn (f x) W) {δ : ℝ} (hδ : 0 < δ) :
     ∀ᵐ x ∂q, ContinuousOn (fun w ↦ f x w / Real.sqrt (K w)) {w | w ∈ W ∧ δ ≤ K w} := by
   filter_upwards [hcont] with x hx
-  refine (hx.mono fun w hw ↦ hw.1).div
-    (Real.continuous_sqrt.comp_continuousOn (I.continuousOn_K.mono fun w hw ↦ hw.1)) fun w hw ↦ (Real.sqrt_pos.mpr (hδ.trans_le hw.2)).ne'
+  have hsub : {w | w ∈ W ∧ δ ≤ K w} ⊆ W := fun _ hw ↦ hw.1
+  exact (hx.mono hsub).div
+    (Real.continuous_sqrt.comp_continuousOn (I.continuousOn_K.mono hsub))
+    fun w hw ↦ (Real.sqrt_pos.mpr (hδ.trans_le hw.2)).ne'
 
 /-- [Hit26, Equation (5.0.5)]: [Wat09, Theorem 5.9] for
 `ψ_n`, the empirical process of `f/√K`, on the compact `{K ≥ δ}`, under fundamental condition I and
diff --git a/vendor/slt/SLT/FreeEnergy/StochasticAsymptotics.lean b/vendor/slt/SLT/FreeEnergy/StochasticAsymptotics.lean
index 9fd35fe..851ee5b 100644
--- a/vendor/slt/SLT/FreeEnergy/StochasticAsymptotics.lean
+++ b/vendor/slt/SLT/FreeEnergy/StochasticAsymptotics.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.FreeEnergy.FrozenKernel
@@ -351,10 +352,12 @@ theorem _root_.MeasureTheory.tendstoInDistribution_comp_of_continuousOn_Ioi {Ω
   -- assemble
   have hZc : (P' {ω' | Z ω' < c}).toReal ≤ δ := by
     refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
-    exact (measure_mono fun ω' (hω' : Z ω' < c) ↦ hω'.le).trans hk.le
+    exact (measure_mono (show {ω' | Z ω' < c} ⊆ {ω' | Z ω' ≤ c} from
+      Set.preimage_mono (f := Z) Iio_subset_Iic_self)).trans hk.le
   have hXc : (P {ω | X n ω < c}).toReal ≤ δ := by
     refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
-    exact (measure_mono fun ω (hω : X n ω < c) ↦ hω.le).trans hn₁.le
+    exact (measure_mono (show {ω | X n ω < c} ⊆ {ω | X n ω ≤ c} from
+      Set.preimage_mono (f := X n) Iio_subset_Iic_self)).trans hn₁.le
   have hA := abs_integral_sub_le_of_eqOn (P := P) F (hgceq c) (X n)
     (F.continuous.comp_aestronglyMeasurable (hgm.comp_aemeasurable (hXm n)).aestronglyMeasurable)
     (F.continuous.comp_aestronglyMeasurable
diff --git a/vendor/slt/SLT/MeasureTheory/Function/AsympUnifIntegrable.lean b/vendor/slt/SLT/MeasureTheory/Function/AsympUnifIntegrable.lean
index 63ec669..ba64a99 100644
--- a/vendor/slt/SLT/MeasureTheory/Function/AsympUnifIntegrable.lean
+++ b/vendor/slt/SLT/MeasureTheory/Function/AsympUnifIntegrable.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
@@ -283,7 +284,8 @@ private theorem AsympUnifIntegrable.tailExpectation_limit_le (hX : AsympUnifInte
         refine liminf_le_liminf (Eventually.of_forall fun n ↦ lintegral_mono fun ω ↦ ?_)
         refine (cutoff_bounds M _).2.trans ?_
         exact indicator_le_indicator_of_subset
-          (fun x (hx : M < |x|) ↦ show M₀ < |x| from (le_max_left M₀ 0).trans_lt hx)
+          (show {x : ℝ | M < |x|} ⊆ {x : ℝ | M₀ < |x|} from
+            fun _ hx ↦ (le_max_left M₀ 0).trans_lt hx)
           (fun _ ↦ zero_le) _
     _ ≤ ENNReal.ofReal ε := by
         refine (liminf_le_liminf hM₀).trans_eq ?_
diff --git a/vendor/slt/SLT/SingularIntegrals.lean b/vendor/slt/SLT/SingularIntegrals.lean
index e211804..83d25d1 100644
--- a/vendor/slt/SLT/SingularIntegrals.lean
+++ b/vendor/slt/SLT/SingularIntegrals.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.FreeEnergy.FrozenKernel
@@ -505,7 +506,7 @@ theorem normalCrossingIntegral_bounds_of_nonneg {d : ℕ} (k h : Fin d → ℕ)
     have hstep₁ : ∫ x in cube d b', zIntegrand k h β p n (ext ξ) (ext φ) x
         ≤ ∫ x in cube d b, zIntegrand k h β p n (ext ξ) (ext φ) x :=
       setIntegral_mono_set hint ((ae_restrict_mem hcube).mono fun x hx ↦ hnonneg x hx)
-        hsub.eventuallyLE
+        hsub.eventuallySubset
     have hstep₂ : ∫ x in cube d b', zIntegrand₀ k h (3 * β / 2) p n x *
           (exp (-(β * ‖ξ‖ ^ 2 / 2)) * (φ x₀ / 2))
         ≤ ∫ x in cube d b', zIntegrand k h β p n (ext ξ) (ext φ) x := by
diff --git a/vendor/slt/SLT/SingularIntegrals/Density/Continuity.lean b/vendor/slt/SLT/SingularIntegrals/Density/Continuity.lean
index 1310a15..7ebb0b0 100644
--- a/vendor/slt/SLT/SingularIntegrals/Density/Continuity.lean
+++ b/vendor/slt/SLT/SingularIntegrals/Density/Continuity.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.SingularIntegrals.Density.Reduced
@@ -95,7 +96,7 @@ private theorem continuousAt_lintegral_indicator {d : ℕ} {S : Set (Fin d → 
     · have he : ∀ᶠ s in 𝓝 t, A y < s := Ioi_mem_nhds (lt_of_le_of_ne (not_lt.mp hty) hy.symm)
       have heq : ∀ᶠ s in 𝓝 t,
           (Ioo (0 : ℝ) (A y)).indicator (fun s ↦ ENNReal.ofReal (F (s, y))) s = 0 :=
-        he.mono fun s hs ↦ Set.indicator_of_notMem (fun hx ↦ (not_lt.mpr hs.le) hx.2) _
+        he.mono fun s hs ↦ Set.indicator_of_notMem (fun (hx : s ∈ Ioo 0 (A y)) ↦ (not_lt.mpr hs.le) hx.2) _
       simpa only [Set.indicator_of_notMem (show t ∉ Ioo (0 : ℝ) (A y) from fun hx ↦ hty hx.2)]
         using tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
 
diff --git a/vendor/slt/SLT/SingularIntegrals/DeterministicFreeEnergy.lean b/vendor/slt/SLT/SingularIntegrals/DeterministicFreeEnergy.lean
index 159a45e..815cbb8 100644
--- a/vendor/slt/SLT/SingularIntegrals/DeterministicFreeEnergy.lean
+++ b/vendor/slt/SLT/SingularIntegrals/DeterministicFreeEnergy.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.SingularIntegrals.Resolution
@@ -773,7 +774,7 @@ theorem le_chartIntegral_of_traceMass_pos {α : R.ι} (hT : 0 < R.essentialTrace
         rw [integral_const_mul, hBox_def, integral_box_eq_integral_cube]
         simp only [hgt]
     _ ≤ ∫ u in Box, G u := setIntegral_mono_on hgint (hGint.mono_set hBox_sub) hBoxmeas hpt
-    _ ≤ ∫ u in cube d (R.b α), G u := setIntegral_mono_set hGint hGnonneg hBox_sub.eventuallyLE
+    _ ≤ ∫ u in cube d (R.b α), G u := setIntegral_mono_set hGint hGnonneg hBox_sub.eventuallySubset
     _ = R.chartIntegral α β n := rfl
 
 end ResolutionAtlas
diff --git a/vendor/slt/SLT/SingularIntegrals/NormalCrossing.lean b/vendor/slt/SLT/SingularIntegrals/NormalCrossing.lean
index 61fe225..220a2d8 100644
--- a/vendor/slt/SLT/SingularIntegrals/NormalCrossing.lean
+++ b/vendor/slt/SLT/SingularIntegrals/NormalCrossing.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.Analysis.SpecialFunctions.Pow.LogBounds
@@ -495,7 +496,7 @@ private theorem mconv_logPowerDensity {lam c₁ c₂ C₁ C₂ : ℝ} (n : ℕ)
         rw [hρ₁]
         simp only
         unfold logPowerDensity
-        rw [indicator_of_notMem (fun h ↦ ht h.1), mul_zero, ENNReal.ofReal_zero]
+        rw [indicator_of_notMem (fun (h : t ∈ Ioo 0 c₁) ↦ ht h.1), mul_zero, ENNReal.ofReal_zero]
       simp [h0]
   simp_rw [hfiber]
   have hmeas : Measurable (Function.uncurry fun t p ↦
@@ -923,7 +924,7 @@ private theorem lower_bound_core {s c₀ n : ℝ} (hs : 0 < s) (hc₀ : 0 < c₀
     _ ≤ _ :=
         setIntegral_mono_set hint
           ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnonneg))
-          hsub.eventuallyLE
+          hsub.eventuallySubset
 
 /-- The `t`-integral behind the upper bound of [Wat09, Theorem 4.7]: for `0 < c ≤ n c₀` and `n ≥ 2`,
 `log (c/t) ≤ log n + |log (c₀/t)|` on `(0, c)`, and the resulting integral is
diff --git a/vendor/slt/SLT/SingularIntegrals/Zeta/RealBounds.lean b/vendor/slt/SLT/SingularIntegrals/Zeta/RealBounds.lean
index 9291680..b8a26c4 100644
--- a/vendor/slt/SLT/SingularIntegrals/Zeta/RealBounds.lean
+++ b/vendor/slt/SLT/SingularIntegrals/Zeta/RealBounds.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.SingularIntegrals.TypeOfAtlas
@@ -268,7 +269,7 @@ theorem monomialMellinProduct_le_sum (α : R.ι) {b c : ℝ}
         ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦
           mul_nonneg
             (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hu.1 j) _)
-            (R.weight_nonneg α u hu)) hsub.eventuallyLE
+            (R.weight_nonneg α u hu)) hsub.eventuallySubset
     _ ≤ ∑ γ, R.realChartMellin γ x :=
       Finset.single_le_sum (fun γ _ ↦ R.realChartMellin_nonneg γ x) (Finset.mem_univ α)
 
diff --git a/vendor/slt/SLT/VolumeScaling/Laplace/Moments.lean b/vendor/slt/SLT/VolumeScaling/Laplace/Moments.lean
index 75e5420..fcd32e1 100644
--- a/vendor/slt/SLT/VolumeScaling/Laplace/Moments.lean
+++ b/vendor/slt/SLT/VolumeScaling/Laplace/Moments.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.VolumeScaling.Laplace.Asymptotic
@@ -649,7 +650,7 @@ private theorem integrableOn_tail_pow_exp (hfin : μ K ≠ ⊤)
     refine setIntegral_mono_set (hg_int _ (le_max_right _ _)) ?_ ?_
     · exact ae_restrict_of_forall_mem measurableSet_Ioi
         (fun ε hε => hg_nonneg _ (le_max_right _ _) ε hε)
-    · exact (Set.Ioi_subset_Ioi hmax).eventuallyLE
+    · exact (Set.Ioi_subset_Ioi hmax).eventuallySubset
   have hT_meas : Measurable T := hT_anti.measurable
   -- our function equals `T ∘ f` a.e. on `K`
   have hcomp : (fun x => ∫ ε in Ioi (f x), g ε) =ᵐ[μ.restrict K] (T ∘ f) := by
@@ -668,7 +669,7 @@ private theorem integrableOn_tail_pow_exp (hfin : μ K ≠ ⊤)
   rw [Real.norm_of_nonneg hnn]
   exact setIntegral_mono_set (hg_int 0 le_rfl)
     (ae_restrict_of_forall_mem measurableSet_Ioi (fun ε hε => hg_nonneg 0 le_rfl ε hε))
-    (Set.Ioi_subset_Ioi hx).eventuallyLE
+    (Set.Ioi_subset_Ioi hx).eventuallySubset
 
 /-- **The Bochner composed layer cake (`<` form).** For a finite measure `ν`,
 a measurable a.e.-nonnegative `f`, and `g ≥ 0` integrable near `0`, the
@@ -740,7 +741,7 @@ private theorem integral_tail_eq_integral_meas_le (ν : Measure α) [IsFiniteMea
     rw [Real.norm_of_nonneg hJnn, intervalIntegral.integral_of_le hx0, hC]
     exact setIntegral_mono_set hg_int
       (ae_restrict_of_forall_mem measurableSet_Ioi (fun ε hε => hg_nn ε hε.le))
-      Set.Ioc_subset_Ioi_self.eventuallyLE
+      Set.Ioc_subset_Ioi_self.eventuallySubset
   -- tail = total − initial, a.e.
   have htail : (fun x => ∫ ε in Ioi (f x), g ε)
       =ᵐ[ν] fun x => C - ∫ ε in (0 : ℝ)..f x, g ε := by
diff --git a/vendor/slt/SLT/VolumeScaling/Laplace/Representation.lean b/vendor/slt/SLT/VolumeScaling/Laplace/Representation.lean
index 080170b..7fc2bcf 100644
--- a/vendor/slt/SLT/VolumeScaling/Laplace/Representation.lean
+++ b/vendor/slt/SLT/VolumeScaling/Laplace/Representation.lean
@@ -3,6 +3,7 @@ Copyright (c) 2026 Resolution. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: Rohan Hitchcock
 -/
+-- Modified by Rati contributors for Lean 4.36.
 module
 
 public import SLT.VolumeScaling.Laplace.Scale
@@ -107,7 +108,7 @@ private theorem lintegral_exp_kernel_inner {s t : ℝ} (hs : 0 < s) (ht : 0 ≤
   have hset : (Ici t ∩ Ioi 0 : Set ℝ) =ᵐ[volume] (Ioi t : Set ℝ) := by
     have h2 : (Ici t ∩ Ioi 0 : Set ℝ) =ᵐ[volume] (Ioi t ∩ Ioi 0 : Set ℝ) :=
       MeasureTheory.ae_eq_set_inter (Ioi_ae_eq_Ici (a := t)).symm
-        Filter.EventuallyEq.rfl
+        Filter.EventuallyEqSet.rfl
     rwa [Ioi_inter_Ioi, sup_eq_left.mpr ht] at h2
   have hint : IntegrableOn (fun ε => s * Real.exp (-(s * ε))) (Ioi t) := by
     simpa [IntegrableOn, neg_mul] using (exp_neg_integrableOn_Ioi t hs).const_mul s
diff --git a/vendor/slt/lake-manifest.json b/vendor/slt/lake-manifest.json
index c329745..9bc5a61 100644
--- a/vendor/slt/lake-manifest.json
+++ b/vendor/slt/lake-manifest.json
@@ -1,129 +1,104 @@
-{
- "version": "1.3.0",
+{"version": "1.3.0",
  "packagesDir": ".lake/packages",
- "packages": [
-  {
-   "url": "https://github.com/resolutionorg/hironaka",
-   "type": "git",
-   "subDir": null,
+ "packages":
+ [{"type": "path",
    "scope": "",
-   "rev": "044d89c9455859446fc5e986667319f910e15f4b",
    "name": "hironaka",
    "manifestFile": "lake-manifest.json",
-   "inputRev": "v4.35.0",
    "inherited": false,
-   "configFile": "lakefile.toml"
-  },
-  {
-   "url": "https://github.com/leanprover-community/mathlib4",
+   "dir": "../hironaka",
+   "copy": false,
+   "configFile": "lakefile.toml"},
+  {"url": "https://github.com/leanprover-community/mathlib4",
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "56a005855ea17e0b0958f73ec801ae140b0a1679",
+   "rev": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "name": "mathlib",
    "manifestFile": "lake-manifest.json",
-   "inputRev": "v4.35.0",
+   "inputRev": "v4.36.0",
    "inherited": false,
-   "configFile": "lakefile.lean"
-  },
-  {
-   "url": "https://github.com/leanprover-community/plausible",
+   "configFile": "lakefile.lean"},
+  {"url": "https://github.com/leanprover-community/plausible",
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "dfa4f38190d07c37e315953e08b90fe2d95b3c24",
+   "rev": "054b228ce0ac61d767c6e71ba73a24728f191b72",
    "name": "plausible",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
    "inherited": true,
-   "configFile": "lakefile.toml"
-  },
-  {
-   "url": "https://github.com/leanprover-community/LeanSearchClient",
+   "configFile": "lakefile.toml"},
+  {"url": "https://github.com/leanprover-community/LeanSearchClient",
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "d6b4c7be5be75ec4917c873ac50c756dc1436372",
+   "rev": "4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9",
    "name": "LeanSearchClient",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
    "inherited": true,
-   "configFile": "lakefile.toml"
-  },
-  {
-   "url": "https://github.com/leanprover-community/import-graph",
+   "configFile": "lakefile.toml"},
+  {"url": "https://github.com/leanprover-community/import-graph",
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93",
+   "rev": "8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0",
    "name": "importGraph",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
    "inherited": true,
-   "configFile": "lakefile.toml"
-  },
-  {
-   "url": "https://github.com/leanprover-community/ProofWidgets4",
+   "configFile": "lakefile.toml"},
+  {"url": "https://github.com/leanprover-community/ProofWidgets4",
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "df72b022e558978a1c50264cfc4d7fec86fa8e04",
+   "rev": "2f0f3520daeac2d9310ff25b7a877a0e5cdaa203",
    "name": "proofwidgets",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
    "inherited": true,
-   "configFile": "lakefile.lean"
-  },
-  {
-   "url": "https://github.com/leanprover-community/aesop",
+   "configFile": "lakefile.lean"},
+  {"url": "https://github.com/leanprover-community/aesop",
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "4a174c490d8707121c4a9290800489f105d85e07",
+   "rev": "66ff77cf0c4c898799e4b94d14db55f7a02d0c5a",
    "name": "aesop",
    "manifestFile": "lake-manifest.json",
    "inputRev": "master",
    "inherited": true,
-   "configFile": "lakefile.toml"
-  },
-  {
-   "url": "https://github.com/leanprover-community/quote4",
+   "configFile": "lakefile.toml"},
+  {"url": "https://github.com/leanprover-community/quote4",
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
+   "rev": "ff055a2fcc835935e0ae607339b455a5f5896b4b",
    "name": "Qq",
    "manifestFile": "lake-manifest.json",
    "inputRev": "master",
    "inherited": true,
-   "configFile": "lakefile.toml"
-  },
-  {
-   "url": "https://github.com/leanprover-community/batteries",
+   "configFile": "lakefile.toml"},
+  {"url": "https://github.com/leanprover-community/batteries",
    "type": "git",
    "subDir": null,
    "scope": "leanprover-community",
-   "rev": "66e469188fe07963e5cf666c7d4433f45b8131c5",
+   "rev": "b4b25a3886a16daacaf6615c2eea7170a6e8f458",
    "name": "batteries",
    "manifestFile": "lake-manifest.json",
    "inputRev": "main",
    "inherited": true,
-   "configFile": "lakefile.toml"
-  },
-  {
-   "url": "https://github.com/leanprover/lean4-cli",
+   "configFile": "lakefile.toml"},
+  {"url": "https://github.com/leanprover/lean4-cli",
    "type": "git",
    "subDir": null,
    "scope": "leanprover",
-   "rev": "c24fe6078c630e89b489bffe59b3e20ac30d12c8",
+   "rev": "50810f72af7618bee62fe9800dc26e806c188703",
    "name": "Cli",
    "manifestFile": "lake-manifest.json",
-   "inputRev": "v4.35.0",
+   "inputRev": "v4.36.0",
    "inherited": true,
-   "configFile": "lakefile.toml"
-  }
- ],
+   "configFile": "lakefile.toml"}],
  "name": "slt",
  "lakeDir": ".lake",
- "fixedToolchain": false
-}
+ "fixedToolchain": false}
diff --git a/vendor/slt/lakefile.toml b/vendor/slt/lakefile.toml
index 99eda21..fca3f0b 100644
--- a/vendor/slt/lakefile.toml
+++ b/vendor/slt/lakefile.toml
@@ -1,3 +1,4 @@
+# Modified by Rati contributors for the shared Lean 4.36 workspace.
 name = "slt"
 version = "0.1.0"
 keywords = ["math"]
@@ -17,12 +18,11 @@ maxSynthPendingDepth = 3               # Mathlib's setting
 [[require]]
 name = "mathlib"
 scope = "leanprover-community"
-rev = "v4.35.0"
+rev = "v4.36.0"
 
 [[require]]
 name = "hironaka"
-git = "https://github.com/resolutionorg/hironaka"
-rev = "v4.35.0"
+path = "../hironaka"
 
 [[lean_lib]]
 name = "SLT"
diff --git a/vendor/slt/lean-toolchain b/vendor/slt/lean-toolchain
index a6aff06..00f8483 100644
--- a/vendor/slt/lean-toolchain
+++ b/vendor/slt/lean-toolchain
@@ -1 +1 @@
-leanprover/lean4:v4.35.0
+leanprover/lean4:v4.36.0
RATI_SLT_RECOVERY_PATCH
}
apply_snapshot --check
apply_snapshot
git diff --cached --check
git commit -m 'Integrate SLT into Rati, with batching and Blackwell comparison on Lean 4.36'
printf 'Recovered Rati / SLT in %s on %s\n' "$PWD" "$branch"
if [[ $build == yes ]]; then
  lake exe cache get
  lake build Rati.Learning Rati.Irrationality.Influence RatiSLT RatiSLTExamples
  lake env lean --stdin <<'BRIDGE_AUDIT'
import RatiSLTExamples.ProductCoin
#print axioms Rati.Learning.ProbDist.integral_toPMF
#print axioms Rati.SLT.excessLoss_eq_klDiv_sub
#print axioms Rati.SLT.excessLoss_eq_zero_iff
#print axioms Rati.SLT.excessLoss_iid
#print axioms Rati.SLT.hasLLCExponentsOn_iid_iff
#print axioms Rati.SLT.experimentLoss_le_of_blackwellDominates
#print axioms Rati.SLT.exponents_le_of_blackwellDominates
#print axioms Rati.SLT.hasLLCExponentsOn_iff_of_sufficient
#print axioms Rati.SLT.hasLLCExponentsOn_iff_of_blackwellEquiv
#print axioms Rati.SLT.ProductCoin.batch_exponents
BRIDGE_AUDIT
  lake build SLT
  lake env lean --stdin <<'SLT_AUDIT'
import SLT
import Hironaka.Resolution.Standard.Analytic
#print axioms Hironaka.Resolution.Standard.exists_proper_analytic_monomialization
#print axioms SingularLearningTheory.exists_resolution_of_isConnected
#print axioms SingularLearningTheory.free_energy_formula
#print axioms SingularLearningTheory.free_energy_formula_expectation
SLT_AUDIT
fi
