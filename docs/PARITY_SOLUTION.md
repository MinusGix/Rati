# The unrestricted noisy-parity converse in Lean

For each $0<p<1/2$, let $V$ be the [scalar pinning formula](PARITY_PINNING.md) and $O$ the minimum over **all finite independent private mask laws**, finite extensions of the resulting experiment, and private and shared records that decode the reports exactly. [ParitySolution](../Rati/Condensation/ParitySolution.lean) proves $O=V$ and classifies every minimizing system. In particular, allowing the encoder to use hidden randomness cannot lower the cost.

| Question | Theorem in the `Masks` namespace |
|---|---|
| What lower bound holds for a given decoder and extension? | `pinScore_le` |
| Which scalar budget is greatest? | `optimum_greatest` |
| What is the value, and do binary masks suffice? | `optimum_eq_pinScore`, `optimum_binary` |
| Can any independent mask laws improve on the original minimum? | `helps_iff`, `optimum_eq_target_iff` |
| Do two specified laws attain the global optimum? | `attains_iff` |
| Which shared and private records attain it? | `fullSolution` |
| Where is the minimum largest as a function of noise? | `peak` |

The crossing $p_\star$ is the unique solution of the [entropy equation](PARITY_PINNING.md#one-inverse-used-twice). Its [rational enclosure](../Rati/Condensation/ParityBracket.lean) is $0.15895568287411<p_\star<0.15895568287412$. The [four-cost bound](PARITY_PEAK.md#the-spread-is-an-error-bar) sharpens this to $|p_\star-0.15895568287411615723|\le10^{-18}$. Strict improvement starts **above** it. Below it only agreement gates attain the minimum. Above it only ordered flags do. At equality both are possible, subject to the [event test](PARITY_EQUALITY.md#the-event-test) for the flag solution. The threshold concerns the existence of a choice of laws. A particular pair can fail to improve above it.

If an optimal shared map is frozen at its design noise, [two test settings](PARITY_FROZEN.md) determine its exact usefulness relative to every other optimum for learning a new noise. The [classification of experiments](../Rati/Condensation/ParityFrozenLabels.lean) uses the full equality statement, including the elimination of hidden randomization at optimality.

## What the proof must exclude

Write $S$ for the shared label, $X,Y$ for the reports, $I=\log 2-h(p)$ and

$$
A=H(S\mid X),\qquad B=H(S\mid Y),\qquad J=I+A+B-H(S).
$$

Keeping the raw reports in the private slots realizes $\max(A,B,J)$, and every decoder costs at least this much. Fix a candidate costing at most $V$. A label is *frequent* if it has positive probability and surprise at most $2V$. The weak inequality matters at a tie.

1. Without a frequent label the [four-bit-pair argument](PARITY_EQUALITY.md#why-the-gate-is-forced) forces the agreement gate in its optimal range.
2. With a frequent label, it suffices to show that every such deterministic table with at most four reports per side and sixteen labels has the partition of two ordered flags. This is [`FlagsOnFour`](../Rati/Condensation/ParityFlagReduction.lean). The local tests can initially be arbitrary Boolean functions of the reports.
3. The [local optimizer theorem](PARITY_PINNING.md#which-bit-should-the-readers-flag) then determines the bit and the two mark probabilities. The [equality argument](PARITY_EQUALITY.md) restores deleted reports, allows arbitrary finite extensions and determines the private slots. In particular, the shared partition is deterministic on the original observations. Each private record must factor through its own report and the shared record, in addition to decoding.

The equivalence in [ParityEquality](../Rati/Condensation/ParityEquality.lean) goes both ways. It would be insufficient to know that every table costs *at least* $V$. We need a statement about label patterns at equality as well.

## From labels to two real variables

Take a frequent label as silence and call its complement an announcement. For $p\le0.30$ the [gain bound](PARITY_MASKS.md#a-sharp-bound-per-exceptional-outcome) forces the total announcement probability below $0.31$ and $p>0.115$. Mark the rows and columns in which the conditional probability of an announcement is at least $\theta$, with $1/2\le\theta\le1-p$. Write $x,y$ for their marginal masses. The entropy chord bounds both by $1/2$. They are **unconditional** flag probabilities. A priority rule using just one bit value has mask biases $2x,2y$.

[ParityFlagSolved](../Rati/Condensation/ParityFlagSolved.lean) assigns a proposition to a closed rectangle in $(p,x,y)$. Every cheap table with those widths must be an ordered-flag partition in one orientation. The rectangle argument itself works for arbitrary finite report and label alphabets. Three different proofs of that same proposition suffice.

### 1. Strict separation

The [binary estimate](PARITY_FLAG_BOUND.md) keeps only silence versus announcement. It prices each row and column separately and charges possible overlap at rate $U$ per unit of product mass. Nonnegative singleton prices $\alpha,\beta$ give the necessary inequality

$$
(1+\alpha+\beta)V\ \ge\ I+D_0+xR_X+yR_Y-xyU.
$$

A strict violation excludes the entire rectangle. The checker uses affine bounds on $V$ and $I-V$ and interpolates the scaled payments between corners. This test also works on the axes $x=0$ and $y=0$.

### 2. Separation with a rebate

The binary estimate forgets that two nonsilent labels may have to be distinguished when both flags fire. On these rectangles a single nonnegative rebate $\tau$ works for both orientations. The [charge on actual agreements](PARITY_COLLISIONS.md) pays it from the conditional entropy of the reader who distinguishes the labels. If neither reader pays, a reserve from the joint term has to cover it.

The rational data include a cap $c$ with $\theta\le c$ and $p\le1-c$. For silent probability $w$ the breakpoints are now ordered as $0,p,1-c,1-\theta$. [Seven inequalities](../Rati/Condensation/ParityFlagIncome.lean) at those endpoints cover the capped and uncapped cases. They scale the payment by the marked mass and the rebate by $xy$. At fixed noise, the latter is affine in either width separately. A binary entropy chord supplies the capacity for the rebate. The [reserve](../Rati/Condensation/ParityFlagDiscountBox.lean) is least at the smallest noise and the largest two widths. These facts justify checking the corners of the box.

### 3. Contact with an exact optimizer

At the optimal flags a strictly separating inequality would be false. Instead use the [stationary prices](PARITY_COLLISIONS.md#why-the-prices-meet-the-pin-exactly). With $b=2(1-p)$, choose the exact silent mass $M=1-x-y+bxy$ and tangent $1+\log M$. The prices depend on the actual point in the rectangle. They give the weighted priority objective exactly. The [stationary comparison](../Rati/Condensation/ParityFlagAnchor.lean) bounds it below by $(1+\alpha+\beta)V$.

This leaves no slack in the total cost. The [contact inequalities](../Rati/Condensation/ParityFlagContact.lean) give strict margins for errors in the assignment of cells. Consequently no announcements lie outside the flagged union, every intersection is an agreement, and the first flag takes its whole row. [Recognition](../Rati/Condensation/ParityFlagRecognition.lean) recovers the entire partition, including repeated labels.

The order is chosen by comparing the actual charges to the readers. [ParityFlagMosaic](../Rati/Condensation/ParityFlagMosaic.lean) checks the contact conditions in **both** orientations. The [rational interval test](../Rati/Condensation/ParityFlagContactTest.lean) encloses the prices after cancelling common terms. It proves the inequalities throughout the rectangle without rounding the exact optimizer to a grid point.

## How the noise intervals join

For each interval the check needs an upper bound on $V$ and a lower bound on $I-V$. Through $0.158956$ it uses the gate and an entropy tangent. From that endpoint onward it uses [linearly interpolated trial marks](../Rati/Condensation/ParityFlagMovingBand.lean). Binary tangents bound the two singleton costs. A [chord for the message entropy](../Rati/Condensation/ParityFlagTrial.lean) bounds the joint cost. Each choice is an attainable comparison, so the subdivision may cut **through** the optimizer transition.

Contact also needs an enclosure of the first pinned width. On a noise interval $[l,u]$, take the least of $h(l)/2$ and the three costs of a trial at $u$. This is a lower bound on $V$ throughout the interval by the rising gate branch, the decreasing pin branch and the trial inequality for a pin. The [width test](../Rati/Condensation/ParityFlagPinRange.lean) uses this lower bound and the affine upper bound to bracket the first mark using just two singleton comparisons. The argument uses properties of the scalar formula proved before the unrestricted converse.

| Closed noise range | Intervals | Binary separation | With rebate | Contact | Certificate |
|---|---:|---:|---:|---:|---|
| $[0.115,0.157]$ | 3 | 72 | 0 | 0 | [Cover](../Rati/Condensation/ParityFlagCover.lean) |
| $[0.157,0.158956]$ | 2 | 111 | 100 | 42 | [Band157](../Rati/Condensation/ParityFlagBand157.lean) |
| $[0.158956,0.162]$ | 2 | 121 | 119 | 70 | [Band158956](../Rati/Condensation/ParityFlagBand158956.lean) |
| $[0.162,0.19]$ | 8 | 228 | 88 | 82 | [Band162](../Rati/Condensation/ParityFlagBand162.lean) |
| $[0.19,0.30]$ | 15 | 297 | 0 | 164 | [Band190](../Rati/Condensation/ParityFlagBand190.lean) |
| **Total** | **30** | **829** | **307** | **358** | **1,494 leaves** |

These counts describe the stored proof trees. A square split uses symmetry to cover both off-diagonal children from one proof. A row or column split checks both children. Each noise interval covers the entire $[0,1/2]^2$ of flag widths. The [gain estimate](../Rati/Condensation/ParityGainWindow.lean) and the [high-noise argument](PARITY_EXACT_FLAGS.md) close the two tails, including their endpoints.

## What is trusted

A numerical search proposed the subdivisions and prices. The Lean source contains the rational proposals. [The logarithm lemma](../Rati/Condensation/ParityFlagFastLog.lean) bounds a finite odd-power series and its remainder, then rounds the endpoints outward. The kernel evaluates the rational inequalities with `decide +kernel`. Proofs of the interpolation, contact and subdivision rules transfer those inequalities to real costs. The [worked numerical table](../Rati/Condensation/ParityTrialExamples.lean) uses the longer logarithm series in [RationalEntropy](../Rati/Condensation/RationalEntropy.lean) to verify the last decimal place. The [C++ enumeration](PARITY_THRESHOLD.md#independent-check-by-table-enumeration) and the Python calculations are independent checks. The Lean build needs neither program.

From the repository root, the first command checks the unrestricted solution and the second checks the worked examples and [audits their logical dependencies](../examples/CondensationAudit.lean).

```sh
lake build Rati.Condensation.ParitySolution
lake build examples.CondensationAudit
```

For a direct dependency check, import the solution and inspect the following declarations.

```lean
import Rati.Condensation.ParitySolution

open Rati.Condensation.NoisyParity.Masks

#print axioms fullSolution
#print axioms optimum_eq_pinScore
#print axioms helps_iff
```

Each uses only `propext`, `Classical.choice` and `Quot.sound`. The audit applies the same check to every declaration in the imported condensation modules and the worked examples.

## Reproducing the search

[The optional price search](../tools/flag_prices.py) regenerates the four `ParityFlagBand` files from the interval endpoints. It first tries the stationary prices near contact, then a linear program for strict separation, with the rebate test available below $0.19$. When a test fails it splits the rectangle. The linear program maximizes the smallest margin so that rounding the proposed prices can still leave strictly positive margins.

```sh
python3 -B tools/flag_prices.py
```

The default compares the proposed files with the stored ones. NumPy 2.5.4 and SciPy 1.18.1 reproduced the certificates here. Other solver versions may choose different prices. To inspect a new proposal without overwriting the originals, pass `--output DIR` with an empty directory. For one band add, for example, `--band 158956`. A match is a reproducibility check. The actual proof is the Lean build above.
