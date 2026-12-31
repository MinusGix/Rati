#!/usr/bin/env bash
# Build the SLT integration and retain local diagnostics across retries.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
mkdir -p .lake/slt-checks
out=$(mktemp -d ".lake/slt-checks/$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")
echo "Checking SLT with $LEAN_NUM_THREADS Lean threads. Logs are in $out"

# These are counters for the entire Linux cgroup. A full file cache can
# raise memory.current even when the processes themselves are small.
cg=/sys/fs/cgroup
sample_memory() {
  local peak=NA limit=NA
  if [[ -r $cg/memory.peak ]]; then read -r peak < "$cg/memory.peak"; fi
  if [[ -r $cg/memory.max ]]; then read -r limit < "$cg/memory.max"; fi
  awk -v OFS="\t" -v t="$(date -u +%FT%TZ)" -v peak="$peak" -v limit="$limit" '
    NR == 1 { total = $1 }
    { count[$1] = $2 }
    END { print t, total, peak, limit, count["anon"], count["file"], count["kernel"],
          count["max"], count["oom"], count["oom_kill"] }
  ' "$cg/memory.current" "$cg/memory.stat" "$cg/memory.events" >> "$out/memory.tsv"
}
if [[ -r $cg/memory.current && -r $cg/memory.stat && -r $cg/memory.events ]]; then
  printf 'utc\ttotal_bytes\tpeak_bytes\tlimit_bytes\tanon_bytes\tfile_bytes\tkernel_bytes\tmax_events\toom\toom_kill\n' > "$out/memory.tsv"
  sample_memory
  (while sleep 4; do sample_memory; done) &
  sampler=$!
  trap 'kill "$sampler" 2>/dev/null || true; sample_memory' EXIT
fi

# Keep replayed upstream warnings in the log without flooding the terminal.
lake build Rati.Learning Rati.Irrationality.Influence RatiSLT RatiSLTExamples RatiSLT.Analytic \
  RatiSLT.Analytic.Risk RatiSLT.Analytic.WBIC RatiSLT.Analytic.Correction RatiSLT.Analytic.Crossing \
  RatiSLT.Analytic.WBICLimit RatiSLT.Analytic.PairInfluence \
  RatiSLT.Analytic.QuadraticSwitch RatiSLT.Analytic.Rotation \
  RatiSLT.Analytic.WBICLaw RatiSLT.Analytic.QuadraticOrder RatiSLT.Analytic.Refinement \
  RatiSLT.Analytic.Readout RatiSLT.Analytic.Detection \
  RatiSLT.Analytic.PanelLikelihood RatiSLT.Analytic.PanelRisk RatiSLT.Analytic.PanelShift \
  RatiSLT.Analytic.PanelExperiment RatiSLT.Analytic.PanelOrder \
  RatiSLT.Analytic.Quarter RatiSLT.Analytic.WBICRecovery \
  RatiSLT.Analytic.Blocks RatiSLT.Analytic.BlockRecovery \
  RatiSLT.Analytic.Thermodynamics RatiSLT.Analytic.Pilot \
  RatiSLT.Analytic.Rays RatiSLT.Analytic.TerminalOrder RatiSLT.Analytic.ArcIntegral \
  RatiSLT.Analytic.Coexistence RatiSLT.Analytic.EmpiricalFace \
  RatiSLT.Analytic.MomentOrder RatiSLT.Analytic.MomentExpansion RatiSLT.Analytic.AnnealedFace \
  RatiSLT.Analytic.AnnealedSwitch RatiSLT.Analytic.AnnealedPanel RatiSLTExamples.RadialCompetition \
  RatiSLT.Analytic.RadialSlice RatiSLT.Analytic.LogChart RatiSLT.Analytic.Poles \
  RatiSLT.Analytic.LocalSupport RatiSLT.Analytic.FieldSupport \
  RatiSLT.Analytic.EmpiricalPoles RatiSLT.Analytic.MixedOrder RatiSLT.Analytic.MixedLimit \
  RatiSLT.Analytic.PolePricing RatiSLT.Analytic.MixedPosterior \
  RatiSLT.Analytic.LogCurve RatiSLT.Analytic.LogCrossing \
  RatiSLT.Analytic.MultiplicityDuel RatiSLTExamples.WBICTransition \
  RatiSLT.Analytic.Cooling \
  RatiSLT.Analytic.Newton \
  RatiSLT.Analytic.PoleTransport \
  RatiSLTExamples.SignedDirections RatiSLTExamples.NewtonSharp \
  RatiSLT.Analytic.Edge \
  RatiSLT.Analytic.SecantExpansion RatiSLT.Analytic.ThermalSlope RatiSLT.Analytic.EdgeCount \
  RatiSLT.Analytic.StreamControl RatiSLT.Analytic.SamplePath \
  RatiSLT.Analytic.FutureBound RatiSLT.Analytic.Passage \
  RatiSLT.Analytic.SharedPassage \
  RatiSLT.Analytic.Excursions RatiSLT.Analytic.IteratedLog \
  RatiSLT.Analytic.LogDeviation RatiSLT.Analytic.BoundedLaw \
  RatiSLT.Analytic.SquareLaw RatiSLT.Analytic.CovarianceBall \
  RatiSLT.Analytic.PathSelection \
  RatiSLT.Analytic.GaussianComparison RatiSLT.Analytic.Overshoot \
  RatiSLT.Analytic.Moderate RatiSLT.Analytic.Recrossing \
  RatiSLT.Analytic.PathThreshold \
  RatiSLT.Analytic.SharedReversal \
  RatiSLT.Analytic.GroupDistance RatiSLT.Analytic.GroupContact \
  RatiSLT.Analytic.GroupThreshold \
  RatiSLT.Analytic.TiltWindows \
  RatiSLTExamples.Reversals \
  RatiSLT.Analytic.VectorComparison RatiSLT.Analytic.BoxBounds \
  RatiSLT.Analytic.JointRecurrence RatiSLT.Analytic.ExcursionCover \
  RatiSLT.Analytic.JointExclusion \
  RatiSLT.Analytic.ScoreFrame RatiSLT.Analytic.NearestFace RatiSLT.Analytic.ContactRank \
  RatiSLT.Analytic.ReferenceDesign RatiSLTExamples.ContactRanks \
  RatiSLT.Analytic.PanelTrace RatiSLT.Analytic.GroupLearning \
  RatiSLT.Analytic.Universal \
  RatiSLTExamples.SingularPrior \
  RatiSLT.Analytic.Predictive \
  RatiSLT.Analytic.PredictiveBounds \
  RatiSLT.Analytic.Ensemble \
  RatiSLT.Analytic.Tracking RatiSLT.Analytic.Turnover RatiSLT.Analytic.RevisionLaw \
  RatiSLT.Analytic.MarkedLikelihood RatiSLT.Analytic.MarkedExperiment RatiSLT.Analytic.Novel \
  RatiSLT.Analytic.SharedMarks RatiSLT.Analytic.GaussianWindow \
  RatiSLT.Analytic.Displacement RatiSLT.Analytic.LocalSwitch RatiSLT.Analytic.Contact \
  RatiSLT.Analytic.Diagram RatiSLT.Analytic.LevelTrace RatiSLT.Analytic.Sublevels \
  RatiSLT.Analytic.PopulationScore RatiSLTExamples.SignalParity \
  RatiSLT.Analytic.Recurrence RatiSLT.Analytic.VertexMarket \
  RatiSLT.Analytic.Power RatiSLT.Analytic.Critical RatiSLT.Analytic.Readers RatiSLT.Analytic.Panels \
  RatiSLT.Analytic.Uniform RatiSLT.Analytic.Expectation \
  RatiSLT.Analytic.Interpolation RatiSLTExamples.Reentry \
  RatiSLT.Analytic.Margins RatiSLT.Analytic.Pooling RatiSLT.Analytic.Selection \
  RatiSLTExamples.PhaseTransition RatiSLTExamples.ValueLearning RatiSLTExamples.EmpiricalMarket SLT 2>&1 |
  tee "$out/build.log" |
  awk '/ Built |^✖|^error|^Build completed/ {print; fflush()}'
lake env lean tools/CheckSLT.lean 2>&1 | tee "$out/axioms.log"
