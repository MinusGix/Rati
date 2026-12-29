# Validating a shared record on fresh data

Suppose a researcher claims a record $K$ is as useful as the [reference bit](CONDENSATION_TRANSFER.md) for *every* bounded decision. They know the disagreement probability $p$ and have access to the original labelled bits for validation. The decoder that uses the record later gets no such labels.

At $p=0.20$ there are two population targets. Predict one bit with at least 80% accuracy and keep the **best** reward on the [five-action table](CONDENSATION_TRANSFER.md#try-it-at-20-disagreement) at most 0.70. A finite sample can bound the errors in these statements.

## A test with 20,000 observations

Before seeing the validation data, fix the representation, the bit to predict, a predictor $f$ that uses the record, and the sample size. Collect 20,000 fresh, independent observations $(X_i,Y_i,K_i)$ with the same joint law. For a code on long blocks, sample **one** independent uniform position per independently encoded block. The record here includes the position. Many positions in the same block share the message and are generally dependent.

1. Compute the accuracy $\widehat a$ of the **fixed** predictor.
2. Group the validation rows by the **entire record label**. In each group sum the payoffs of each of the five actions and take the largest sum. Add these group maxima and divide by 20,000 to obtain $\widehat v$. Choose the maximizing actions on the validation sample itself.
3. Use $x=\widehat v+0.01-0.70$ and $g=0.80-\widehat a+0.01$. The following two bounds hold together with probability at least **96%** over the validation sample.
$$
\delta(B,K)\le(70/9)x,\qquad
\delta(K,B)\le\frac{2g+2.8(70/9)x}{0.8}.
$$

Here $\delta(B,K)$ measures what a decision maker might gain from the record over the reference. $\delta(K,B)$ measures the converse. Both permit the decision maker to change the prior and the task. Use the smaller of each bound and 1. A negative upper bound is a failed consistency check. Neither the score tolerances nor the bounds on later losses are conditional guarantees given that the test passed.

For example, scores $\widehat a=0.80$ and $\widehat v=0.70$ give upper bounds $7/90$ and $107/360$ respectively. Even a one-point margin on each score can leave a sizeable uncertainty in later decisions. When the record is known to be a readout of the reference, the [sharper one-score theorem](CONDENSATION_TRANSFER.md#when-ordinary-accuracy-alone-certifies-transfer) applies.

## Why use the same sample to choose the bets?

Let $V_u(K)$ be the true optimal reward on a task $u$. For a rule $d$ write $\widehat V_u(d)$ for its validation average. Fix a population optimizer $d_*$ before the sample is drawn. We need only its existence.
$$
\max_d\widehat V_u(d)\ \ge\ \widehat V_u(d_*),
\qquad \mathbb E\widehat V_u(d_*)=V_u(K).
$$
If the empirical maximum is too low, so is the empirical reward of **one fixed rule**. Thus the same one-sided Hoeffding bound works for the maximum. The rule need never be identified. On the prediction task $v$, the opposite inequality $V_v(K)\ge V_v(f)$ holds for the predictor chosen in advance.

For a fixed $N>0$ and $r,s\ge 0$, the probability of either failure
$$
V_u(K)>\max_d\widehat V_u(d)+r
\quad\text{or}\quad
V_v(K)<\widehat V_v(f)-s
$$
is at most $e^{-2Nr^2}+e^{-2Ns^2}$. The two scores can use the same data. Equal radii $\sqrt{\log(2/\delta)/(2N)}$ give failure probability at most $\delta$. The Lean proof allows choosing the score tolerances $x,g$ using the validation scores. It does not cover selecting the representation, changing the prior or tuning the predictor on these data. Repeated inspections need their own error control.

## When the test is uninformative

The error probability has **no factor for the size of the record alphabet**. The ability to obtain a useful bound can depend on that size dramatically. If all labels are distinct, the sample optimum is exactly 1. For each observed label choose an action paying 1 on that row. This is possible even for a random label independent of the state. Reporting only the reward of a weak learned opponent would hide this problem and would invalidate the upper bound.

Coarsening the labels just for the evaluation changes the claim. A valid bound for the coarser record covers later users of that coarser record. It gives no upper bound on what someone with the full record could earn.

## Checked statements

* [UnitTail](../Rati/Learning/UnitTail.lean) combines [Hoeffding's lemma](../Rati/Math/UnitMoment.lean) with the finite independent sample law.
* [EmpiricalDecision](../Rati/Learning/EmpiricalDecision.lean) proves the two one-sided inequalities and the groupwise maximum formula for finite tasks.
* [DecisionValidation](../Rati/Learning/DecisionValidation.lean) gives the simultaneous bounds for [any certifying pair](LEARNING_DECISION_TESTS.md) and the interpolation result.
* [ParityAuditSample](../Rati/Condensation/ParityAuditSample.lean) specializes the test to noisy parity, including the 20,000-draw confidence calculation and the case with no repeated labels. The [sharp coefficient](../Rati/Condensation/ParityAuditSharp.lean) concerns the population excess. The statistical bound is sufficient and carries no optimality claim.
