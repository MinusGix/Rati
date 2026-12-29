# One prior rule for changing prices

How should we learn when we know the current price but do not know
where prices are headed? The [regret frontier](SLT_REGRET_FRONTIER.md)
uses the limiting price ratio to choose a learner. **A single
posterior rule attains every feasible average exponent under uniform
success**, without knowing this ratio, the target exponent or the
evaluation weights. It also works when prices oscillate.

## Set prior odds from the observed experiment

Use the [sign prediction experiment](SLT_SEGMENT_MAXIMUM.md). The
true fraction of low-signal people is $v$. Write $P_v$ for the law
of the records, $C$ for the current price, and define

$$
 B=\sum_{i<n}N_i m_i d_i^2,\qquad w=\frac1{1+C},\qquad
 D=D_{\rm KL}(P_w\Vert P_0).
$$

Here $w$ is the fraction at which the two prediction costs cross.
Calculate $D$ from the design, **before** seeing any signs. For $B>0$
the [cutoff rule](../RatiSLTExamples/CutoffPrior.lean) puts mass $q$
on $v=0$ and spreads the rest uniformly, with

$$
 \frac{q}{1-q}=\frac{1+C}{B}(e^D-1).
$$

Use this prior for the ordinary posterior regret minimizer. The
prior may change between horizons. Its exact information radius
is $w$. The learner never uses the true $v$.

Assume $\sup_i m_i d_i^2<\infty$ and $C\ge2$. Write $r_f(v)$
for regret averaged over the observations and any randomization,
$W_f=\sup_v r_f(v)$, and

$$
 R_f(p)=p\,r_f(0)+(1-p)\int_0^1 r_f(v)\,dv.
$$

The evaluation weight $p\in[0,1]$ can change arbitrarily. Define
the two costs and their maximum

$$
 A=(1-p)\min\left(w,\frac{1+C}{B}\right),\qquad
 E=p e^{-D},\qquad F=\max(A,E).
$$

## At a finite horizon

Write $g$ for the cutoff rule. Each comparison constant below
is independent of the price, horizon and evaluation weight.

* [Worst regret](../RatiSLTExamples/CutoffMaximum.lean) satisfies
  $W_g\asymp\min(1,(1+C)/\sqrt B)$. In fact $W_g\le K W_f$ for
  **every randomized predictor** $f$. For the lower bound, choosing
  the [most likely action](../Rati/Learning/ModalAction.lean) loses
  at most a factor of two for two nonnegative losses.
* [Average regret](../RatiSLTExamples/CutoffAverage.lean) satisfies
  $R_g(p)\le K F$. Cost $A$ is unavoidable testing loss near the
  switch. Cost $E$ protects the pure population.
* For every $a>1$ there are $u_a>0$ and $K_a>0$ such that
  $W_f\le u_a$ implies $F^a\le K_a R_f(p)$.
  This [converse](../RatiSLTExamples/UniformFloor.lean) tests a
  fraction just beyond $w$. A low probability of predicting low
  there would violate the worst-regret bound. A
  [likelihood estimate](../RatiSLT/EndpointFloor.lean) transfers
  this probability back to $v=0$.
* If $p<1$ and
  $\log(1+pB/((1-p)(1+C)))\le D$, the same rule also achieves
  [Bayes regret within a constant](../RatiSLTExamples/CutoffBayes.lean)
  for that evaluation prior.

For a **fixed rule**, $W_f$ also equals the greatest regret averaged
over **any** distribution of $v$, attained at a point mass. This
[identity](../RatiSLTExamples/MixedMaximum.lean) concerns worst
regret. The formulas for $R_f(p)$ use the atom and uniform component.

## For a sequence of experiments

Suppose $B\to\infty$ and $C\ge2$ eventually. Uniform success means
$W_f\to0$. It is possible exactly when $(1+C)/\sqrt B\to0$.
Under that condition $F\to0$ and the
[logarithmic comparison](../RatiSLTExamples/AdaptiveLogRisk.lean) is

$$
 \frac{\log R_g(p)}{\log F}\longrightarrow1,\qquad
 \limsup_n\frac{\log R_f(p)}{\log F}\le1
 \quad\text{for every uniformly successful }f.
$$

The proof gives eventual positivity. The denominator is eventually
negative, so an upper bound on the ratio limits how fast regret
can fall. More directly, $R_g(p)^a=o(R_f(p))$ for every $a>1$.
These conclusions permit differences in logarithmic factors.

For any eventually positive reference scale $T$ define an exponent
$s$ by $T^t R\to0$ for every $t<s$.
[`adaptive_exponent`](../RatiSLTExamples/AdaptiveExponent.lean)
characterizes exactly when some uniformly successful rule achieves
$s$. The two tests are $(1+C)/\sqrt B\to0$ and $T^t F\to0$ for
every $t<s$. [`cutoff_universal`](../RatiSLTExamples/AdaptiveExponent.lean)
shows the same $g$ passes every feasible test. This includes the
[matched designs](SLT_REGRET_FRONTIER.md#a-matched-design)
with different optimal powers and the same exposure.

Within a few information widths of the critical price,
the same rule achieves the [best false-alarm correction](SLT_ALARM_FRONTIER.md)
compatible with uniform-prior efficiency. Multiplying its odds by a
known factor lets the user set a different budget for average loss.
