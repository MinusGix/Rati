# What can an objection do?

Someone makes horror films. Someone else wishes they did not exist, because nobody should be portrayed that way. An agent is trying to serve both.

[The previous page](WRONG_VALUES.md) limited what an agent's mistakes about our *goods* can cost. It left out things we hate. Two different questions hide there:

1. **Does anyone object?** The agent may be unsure. This is about uncertainty.
2. **Someone does object. What follows?** This is about people who want different things. It is a bargain.

The second needs no special rule for bad things. What an objection can achieve follows from what the objector would give up for it. Results cited by theorem name are in [Objections.lean](../Rati/Irrationality/Objections.lean).

## 1. Unsure whether anyone objects

A plain credence is not enough. If the agent is wrongly certain that we would like something horrible, no expected value will stop it. Judging by the worst case is too much. It makes a thing only if *every* picture of us approves, so one that dislikes everything stops everything (`worst_case_needs_unanimity`).

Mix the two. Use the agent's credences, and put a small fixed weight $\varepsilon$ on the picture that objects most. Compare always with *not making the thing*. In Rati's work on imprecise beliefs this is [exactly](../Rati/Bridge/IrrationalityInfra.lean) what a Knightian agent does if up to $\varepsilon$ of its beliefs could be anything (`epsContamInfra_eval_eq`).

If no picture gains more than $g$, there is a threshold at $\frac{1-\varepsilon}{\varepsilon}g$. With $\varepsilon=1\%$ that is $99g$.

* A stronger objection blocks the thing, **even if the agent gives it no credence at all** (`horror_blocked`).
* If the expected gain is $g$ and all objections are weaker than that, the thing is made (`mild_passes`).

The threshold is fixed as long as the possible gain is. If a doubtful novelty is worth only so much at any scale, the block holds at every stake. This is [bounded appetite](PULL.md) again.

This rule can stop something from being made. It gives no reward for destroying what exists, because it never compares with a world where the thing is removed.

## 2. What an objection is worth

Now suppose the objection is real and known. Measure it by how much of their own share the person would give up. If they have share $s$ and the thing costs them $h$ on a logarithmic scale, they would pay at most

$$
s\,(1-e^{-h}).
$$

(`will_pay_iff`). The maker accepts when the payment covers what the thing is worth to them. A deal that suits everyone exists **exactly when the objectors' prices together cover the maker's gain** (`deal_iff`).

I had proposed a cap on objections where nobody is hurt. **It is not needed.** Even an infinitely strong objection is worth less than the objector's own share (`price_lt_share`). Many people who object a little can together buy off what one of them could not.

Two people who hate each other's films may trade one for the other. That is the same bargain, paid in films.

## 3. The mind that dislikes everything

This is the hard case. Whether it is dangerous depends on **what happens if there is no deal**.

| If there is no deal... | The mind that dislikes everything |
|---|---|
| nothing gets made | stops everything, whatever its share (`empty_default_is_veto`) |
| each person uses their own share as they like | costs the others at most its share (`worst_mind_costs_its_share`) |

In the second case, take such a mind with a share of one in a billion. Everyone else keeps at least 99.9999999% of what they would have had without it. We do not have to decide whether it is human, or sane, or whether it deserves its seat. **The seat is safe to give.**

Two more ways to gain influence also fail:

* **Caring louder.** Multiplying everything someone cares about by a constant leaves the bargain unchanged (`louder_does_not_pay`). In a plain sum it always works (`louder_wins_a_sum`). Rati had this for [two people](../Rati/Bargaining/Axiomatic.lean).
* **Splitting up.** Dividing a share among many holders buys no more than one holder with the strongest of their objections could (`splitting_buys_nothing`).

**Threats are a different matter.** Rati's [threat-resistant rules](BARGAINING_PHILOSOPHY.md) ignore harms that the one causing them does not profit from. A mind that *sincerely* enjoys harm does profit, so it passes that filter. The default has to do the work. It should also be what each person would do *for their own sake*. Otherwise people could plan films only in order to be paid not to make them.

## 4. The same inside one person

A person can be a crowd too. One part of me loves horror and another is ashamed of it. If the parts bargain over my share, the same results apply. My share bounds what they can all do together, and becoming more divided gives me no more influence over others.

For weighted products the levels fit together. The agent can weigh people, and people their own parts, and the result is one product with multiplied weights (`expected_value` in [WrongValues.lean](../Rati/Irrationality/WrongValues.lean)). Bargains with *defaults* need not combine so neatly, since a person's parts may disagree about what happens without a deal.

## 5. Who is at the table?

Bargaining serves those who take part. This is its real weakness here.

Suppose someone wants to create a world of misery, and values it at more than all the objectors own. **They cannot buy it off, however strongly they object** (`outbid`). A price is the wrong protection for a victim.

The victims themselves would refuse. If they are at the table, and the default for them is to be left alone, no deal that harms them is acceptable. That brings back the question of [what is ours](OWNERSHIP.md). My share cannot include what is done *to you*. So:

* **An objection for one's own sake** is a price. It gets traded.
* **An objection on behalf of a victim** should give way to the victim's own seat, which cannot be outbid.

This also gives a reason to end misery that exists already. It comes from those who suffer, and no one's dislike has to command it.

## 6. What stays open

**Who has a seat is an input.** Bargaining divides things among those taking part. It says nothing about who should. For people about to be created, animals or strangers with no power, a seat exists only if those who design the agent, or the people it serves, choose to give one. I know of no rule that settles this without putting in our own ethics. The results above hold for any list of seats, including the protection for victims in Section 5, which assumes that they are on it.

**Where shares come from.** Every guarantee here is relative to them. Equal shares for present people are natural. Nothing on this page derives them.

**Public things.** I have used one maker and a thing that exists or does not. Films have audiences, who would pay as well. With many on both sides, some will understate what they would pay and leave it to others. An agent that knows us well could find the bargain without asking for bids. This makes its picture of us matter again.

**Unknown objections.** The rule in Section 1 covers only objections that some picture contains.

## 7. What to formalize next

**A bargain that does not pay for appetite.** Under Nash, a value that is harder to satisfy gets more (`riskAversion_penalizes_nash_share` in [CurvedAndMarketTU.lean](../Rati/Bargaining/CurvedAndMarketTU.lean) has an example). An agent facing such a rule may gain by becoming greedier. With shares fixed in advance it should not. The [chart of the agent](map/README.md) places this among the other open questions.
