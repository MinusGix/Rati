# Many pairs and one shared description

Suppose the encoder sees $n$ independent copies of a finite pair $(X,Y)$. The two readers each want their entire word back, exactly. How large is the smallest worst excess $V_n$, **per pair**? All entropies use nats. Here $V_n$ denotes the total, so the quantity of interest is $V_n/n$.

For two fair bits disagreeing with probability $p$, the limit has a short expression,

$$
V_\infty(p)=h(p)-(1-p)h\!\left(\frac{p}{2(1-p)}\right)-p\log 2.
$$

At the [one-pair crossing](PARITY_PEAK.md) this is about $0.06465$ nats per pair, versus $0.21897$ even with the best independent masks for one pair. The saving comes from sharing a description across positions. The readers still recover every bit.

**Verification boundary.** [`TwoReaderTension`](../Rati/Condensation/TwoReaderTension.lean) and the [Lean example](../examples/Condensation.lean) check the finite identities below. The block limit, covering proof and binary optimization on this page are mathematical arguments outside that check. The one-pair theorem and its [prediction consequences](CONDENSATION_FRONTIERS.md#an-operational-separation) stand independently.

## The same charge in all three coordinates

For a shared label $S$ write

$$
T(X,Y;S)=\big(I(Y;S\mid X),\,I(X;S\mid Y),\,I(X;Y\mid S)\big).
$$

This is the tension vector of [Vinod M. Prabhakaran and Manoj M. Prabhakaran, Definition 2.2](https://arxiv.org/pdf/1206.1282#page=3). The [two-reader theorem](../Rati/Condensation/TwoReader.lean) makes it enough to use the original reports as private records. For this choice **the vector of excesses is exactly**

$$
T(X,Y;S)+H(S\mid X,Y)(1,1,1).
$$

The first two entries simplify to $H(S\mid X),H(S\mid Y)$. The third is their sum plus $I(X;Y)-H(S)$. These statements hold for a shared label on any finite extension. The charge vanishes exactly when the label is determined by the reports on the support. See `objective_eq_tension` and `tension_eq_iff`.

There is a second useful reading of the same identity. Set $i_X=I(S;X)$ and $i_Y=I(S;Y)$. Then the largest excess is

$$
H(S)-\min(i_X,i_Y)+[I(X;Y)-\max(i_X,i_Y)]_+.
$$

The least informed reader sets the first cost. A surcharge applies if even the better informed reader gets less than $I(X;Y)$. [`objective_eq_gained` and `tied_iff`](../Rati/Condensation/TwoReaderTension.lean) give this formula and the equal-information criterion for a three-way tie. Neither condition assumes binary observations.

## The many-pair limit

For a finite auxiliary $Q$ with any joint law extending the pair, put

$$
A=H(X\mid Q),\qquad B=H(Y\mid Q),\qquad C=I(X,Y;Q).
$$

Define $D(A,B,C)$ as the largest of $A+C-H(X)$, $B+C-H(Y)$ and $A+B+C-H(X,Y)$. These three gaps are precisely $T(X,Y;Q)$. Then

$$
\lim_{n\to\infty}\frac{V_n}{n}
=\inf_Q \|T(X,Y;Q)\|_\infty
=R_0(H(X\mid Y),H(Y\mid X))-I(X;Y),
$$

where $R_0(a,b)$ is the smallest common rate in the lossless Gray–Wyner region at private rates $a,b$. The [Gray–Wyner region and its affine relation to tension](https://arxiv.org/pdf/1206.1282#page=12) give the rate interpretation. Here is a derivation for this particular objective.

**Lower bound.** For any block label $S$, choose $K$ uniformly from the $n$ positions, independently. Take $Q=(K,S,X_{<K},Y_{<K})$ and consider the pair at position $K$. The chain rule and independence give

$$
C=I(X^n,Y^n;S)/n\le H(S)/n,\qquad
A\le H(X^n\mid S)/n,\qquad B\le H(Y^n\mid S)/n.
$$

For the last two bounds, dropping the past of the other word can only increase conditional entropy. Each rate gap is therefore bounded by the corresponding excess per pair. This includes stochastic labels and arbitrary private records.

**Upper bound.** A Gray–Wyner code at rates arbitrarily near $(A,B,C)$ gives a common index $S$ with entropy at most $nC+o(n)$. The first private index costs at most $nA+o(n)$. Given both indices the uncertainty about $X^n$ is at most $\log 2+\Pr(\text{error})n\log|\mathcal X|$, by exposing the error indicator. This gives $H(X^n\mid S)\le nA+o(n)$, and likewise for $Y^n$. For condensation, use $S$ and keep the **original words** in the private slots. The indices were only used to bound conditional entropy. Thus decoding is exact for every $n$. Apply [`objective_le_of_rates`](../Rati/Condensation/TwoReaderTension.lean). The next section gives a direct finite alternative.

**Why those particular private rates?** Let $a=H(X\mid Y)$, $b=H(Y\mid X)$, $u=A-a$, $v=B-b$ and $I=I(X;Y)$. Then
$$
D=C-I+\max(u,v,u+v).
$$
Move any positive private excess into the common message and fill unused private space as needed. If both $u,v$ are negative, move $\min(-u,-v)$ of the common message into **both** private messages. There is enough common rate since $C+A\ge H(X)$ and $C+B\ge H(Y)$. Splitting messages to within one symbol and taking the closure justifies real rates. The new common rate is $I+D$ at private rates $a,b$. Conversely a feasible triple with those private rates has three equal gaps. This proves the last equality.

**Independent private masks.** Extra variables $U,V$ independent of one another and of the words do not lower this limit. For example,
$$
I(YV;S\mid XU)\ge I(Y;S\mid XU)=I(Y;S,U\mid X)\ge I(Y;S\mid X),
$$
and the other side is symmetric. Dropping both masks can only decrease the third coordinate $I(XU;YV\mid S)$. Apply this to whole words before the lower bound. In the other direction the encoder can ignore the masks and keep them in the private records. They can still matter greatly for [one pair](PARITY_ONSET.md).

## A finite covering argument

One can get an explicit upper bound without taking a coding theorem as a black box. Here the only sampling in the encoder is an auxiliary on a finite extension.

**Covering lemma.** Draw $w$ from a finite law $P$. Give each $w$ a nonempty set of acceptable labels of positive total probability $r_w$ under a reference law $\pi$ on $M$ labels. There is a deterministic acceptable choice $s(w)$ with

$$
H(s)\le \mathbb E[-\log r_w]+1+\log\log(1+M).
$$

Choose the label covering the greatest remaining mass $m_j$ at each step $j$. Assign it to those newly covered points. Let $R_j$ be the sum of $P(w)r_w$ over points still uncovered just before this step. Averaging over $\pi$ shows $m_j\ge R_j$. A used label cannot cover another point later. For any $\epsilon>0$,

$$
\mathbb E\frac{r_w}{P(s=s(w))+\epsilon}
=\sum_j\frac{R_j-R_{j+1}}{m_j+\epsilon}
\le\sum_j\log\frac{R_j+\epsilon}{R_{j+1}+\epsilon}
\le\log(1+1/\epsilon).
$$

Apply concavity of the logarithm. Replacing $m_j+\epsilon$ by $m_j$ in the expected negative log costs at most $\sum_j m_j\log(1+\epsilon/m_j)\le M\epsilon$. Take $\epsilon=1/M$.

**Apply it to the words.** Draw $(Z,Q^n)$ jointly from $n$ copies of $((X,Y),Q)$, with $Z=(X^n,Y^n)$. Let $T$ be the table of counts of the letters $(X,Y,Q)$ in these words. For $w=(z,q^n)$ accept any label $s\in\mathcal Q^n$ giving the same table with $z$. Take $\pi$ to be the marginal law of $Q^n$. Let $r(z,t)$ be the probability of table $t$ under this independent trial with $z$ fixed. Grouping the terms of relative entropy by table gives

$$
\mathbb E[-\log r(Z,T)]\le I(Z;Q^n)+H(T\mid Z)
\le nC+|\mathcal X||\mathcal Y||\mathcal Q|\log(n+1).
$$

Indeed, the conditional divergence between the true and trial laws of the table is the left side minus $H(T\mid Z)$. Coarsening the word to its table can only reduce divergence. The second inequality counts possible tables.

Use the covering lemma to choose $S$. Its entropy is at most $nC+O(\log n)$. For each chosen word $s$, predict the first word with the product of the single-letter laws $P_{X\mid Q=s_i}$. The realized log loss agrees **exactly** with the log loss using $q^n$ because the counts agree. Its expectation is $nA$. Conditional entropy is at most this expected log loss. Likewise $H(Y^n\mid S)\le nB$. With the raw private slots this gives the finite bound

$$
V_n\le nD(A,B,C)+|\mathcal X||\mathcal Y||\mathcal Q|\log(n+1)
+1+\log\log(1+|\mathcal Q|^n).
$$

## The binary formula

For the fair pair with crossover $0<p<1/2$, both target private rates equal $h(p)$. [Lei Yu, Theorem 1 and equation (4)](https://arxiv.org/pdf/2212.14696#page=3) give the common rate. In that paper's bit units use $\alpha=\beta=1-h(p)/\log 2$. Its two inverse entropies are $a=b=p$, in region $\mathcal D_1$ since $2p(1-p)\ge p$. Convert to nats, then subtract $\log 2-h(p)$ to obtain the expression at the top of the page.

The auxiliary realizing the bound is particularly simple. On a disagreement pick a fair bit. On agreement copy the common bit, flipping it with probability $d=p/(2(1-p))$. Each pair among $X,Y,Q$ then disagrees with probability $p$. Hence all three pairwise informations agree. We have $H(Q\mid X,Y)=(1-p)h(d)+p\log 2$. Sending this auxiliary literally would incur that entire extra charge. A block covering amortizes it.

The maximum also moves. Differentiating the formula gives $-\tfrac12\log(16d(1-d)^3)$. The factor $16d(1-d)^3$ increases up to $d=1/4$, then decreases to one at $d=1/2$. Thus the unique interior maximum has $16d(1-d)^3=1$ and $d<1/4$, or $p\approx0.138461$. These decimal comparisons are numerical illustrations.
