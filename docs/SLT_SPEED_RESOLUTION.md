# How well can we estimate the speed of vanishing irrationality?

Keep the independent actions at ages $i=1,\dots,n$. Their log odds
are $2x i^{-\alpha}$. Suppose the signal $x$ and speed $\alpha$ are
unknown, with $\delta\le |x|\le1$ and $0\le a\le\alpha\le b\le1/2$.
The band and the signal floor are known and may change with $n$.

**A signal can be large enough to identify a speed but too small
to estimate it uniformly.** For example, on the full critical
band $[0,1/2]$, each fixed nonzero signal allows almost sure speed
recovery. A fixed positive floor up to $1/2$ gives worst-case
mean squared error of order $1/(\log n)^3$. A floor of $n^{-\gamma}$
for any $\gamma>0$ prevents uniform consistency on that same band.

## The rate for a moving band

Use the [same scales as for reward estimation](SLT_SPEED_BANDS.md).
For $L=\log n\ge16$ set

$$
h=4+(1-2b)L/4,\qquad T=L/h,\qquad I=n^{1-2b}T.
$$

For $0<\delta\le1/2$, put

$$
Q=\frac{h}{\delta\sqrt I},
\qquad
r=\min\left\{b-a,\ \frac{\log(1+Q)}{L}\right\}.
$$

[The minimax mean squared speed error](../RatiSLTExamples/SpeedMinimax.lean)
lies between $r^2/32768$ and $C r^2$ with a universal constant $C$.
The lower bound covers every deterministic full-record estimate
and every randomized procedure with finitely many possible reports.
The upper bound needs only two integers, each in $[-n-1,n+1]$.

* At $\delta=0$ the [exact minimax risk](../RatiSLTExamples/JointMinimax.lean)
  is $(b-a)^2/4$ at every horizon. Use the midpoint. Zero signal
  makes the endpoints observationally identical.
* For fixed $a<b<1/2$ and fixed $\delta>0$ in the stated range,
  $h$ grows like $L$ and $T$ stays bounded, so the formula gives
  order $n^{-(1-2b)}$.
* At $b=1/2$, $h=4$ and $I=T=L/4$. The
  [full-band result](../RatiSLTExamples/JointMinimax.lean) also
  proves the inverse cubic log rate with the original
  [integer-arithmetic encoder](../RatiSLTExamples/IntegerHistory.lean).

## Uniform consistency

For arbitrary sequences of bands and floors in the stated range,
[uniform consistency](../RatiSLTExamples/SpeedConsistency.lean) in
mean square is equivalent to

$$
\min\left\{b-a,\ \max\left(0,\ b-\frac12-\frac{\log\delta}{\log n}\right)\right\}
\longrightarrow 0.
$$

The [difference from $r$](../RatiSLTExamples/SpeedPhase.lean) is
at most $2\log\log n/\log n$. For any fixed nontrivial band and
$\delta=n^{-\gamma}$ with $\gamma>0$, the criterion is exactly
$b+\gamma\le1/2$. At equality the logarithm in $r$ matters. The
formula gives speed error of order $\log\log n/\log n$ in root
mean square. Here uniformity is over the entire parameter set
at each horizon, including signals changing with the horizon.

## Why a logarithm appears

For the [lower bound](../RatiSLTExamples/SpeedPair.lean) choose
$d=r/64$. Compare $(\delta e^{Ld},b)$ with $(\delta,b-d)$.
Both have the same predictor at age $n$. At earlier ages their
squared differences sum to at most

$$
360 I T^2(\delta e^{Ld}d)^2\le 1.
$$

Thus the total variation distance between the action records is
at most $1/2$. Shrinking the signal allows a larger shift in speed,
up to the point where the exponential compensation becomes costly.

For the upper bound use [two windows](../RatiSLTExamples/BandWindows.lean)
of log-distance from $n$, namely $[0,T]$ and $[2T,3T]$ with the
integer endpoint convention in Lean. Weight actions by $i^{-b}$.
[Round down each sum](../RatiSLTExamples/SpeedFit.lean) and fit the
pair whose two predicted counts are closest to the message. The
general encoder uses real weights and the decoder minimizes over
a compact set. Both are mathematical constructions.

A speed gap $d$ amplifies the slower signal by at least $e^{Ld/2}$
in the late window. Either the two signals already differ by
$\delta(e^{Ld/2}-1)/2$ or the amplification forces a visible
[late discrepancy](../RatiSLTExamples/SpeedWindow.lean).
The [residual estimate](../RatiSLT/ContrastFit.lean) bounds
$E[(e^{L|\widehat\alpha-\alpha|/2}-1)^2]$ by a constant times
$Q^2$. Taking logs and using the known width gives the stated rate.

[Pointwise recovery](SLT_HISTORY_DECISIONS.md) asks a different
question. It allows the number of observations needed for a desired
accuracy to depend on the true signal and speed.
