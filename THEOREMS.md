# A sharp threshold for moment ratios of phase-type distributions

1. [Can three consecutive moments rule out a small Markov model?](#result-uniform-threshold)
2. [Does the same threshold apply when the number of states is fixed?](#result-fixed-size)
3. [How many transient states can changing only the sixth moment require?](#result-fixed-moments)
4. [Can we prescribe the increase caused by adding one moment?](#result-one-more-moment)

<a name="result-uniform-threshold"></a>

## When does a moment ratio count states?

**Assumptions.** Let $T$ be the time to absorption in a finite continuous-time Markov chain with at most $s\ge 1$ transient states. Its mean is positive. Write $m_r=\mathbb E[T^r]$, with $m_0=1$, and $H_k=m_{k-1}m_{k+1}/m_k^2$ for real $k\ge1$.

**Result.** For $1\le k\le 5$, the minimum of $H_k$ is $1+1/(s+k-1)$. The minimizers are Erlang laws with $s$ equal-rate stages, with an optional atom at zero for $k\gt 1$. Thus

$$
s\ge \frac{1}{H_k-1}-(k-1).
$$

There is a single sequence of rings that eventually violates the inequality for each fixed $k\gt 5$. The amount by which the right side exceeds the number of states tends to infinity.

**Scope.** How large the ring needs to be depends on the order. The result gives no single size that works for all orders above five.

<details>
<summary>Proof idea</summary>

Sum over returns to a state before counting the remaining states. A scalar inequality gives order five and interpolation reaches the lower orders.

</details>

[Original statement](paper/intro.tex) · `th:main`

<a name="result-fixed-size"></a>

## Fixing the number of states

**Assumptions.** Fix the number $s\ge1$ of available transient states and let $k\ge1$ be real. Minimize $H_k=m_{k-1}m_{k+1}/m_k^2$ over phase-type laws of positive mean with at most $s$ states.

**Result.** The orders at which the Erlang value is minimal form an interval from 1 to an endpoint $K_s\gt 5$, including the endpoint if it is finite. The endpoint can be infinite. The endpoints tend to 5 as $s$ grows, with

$$
\limsup_{s\to\infty}(K_s-5)\log s\le\log 384.
$$

Before the endpoint, every minimizer conditioned on positive time is Erlang with $s$ equal-rate stages. At $k=1$ the law must also have no mass at zero. At a finite endpoint a strictly positive non-Erlang law also attains the minimum.

**Scope.** The result does not give a closed formula for every endpoint.

<details>
<summary>Proof idea</summary>

Collapse very fast states and normalize the weighted law to control rare long waits. Then rule out violations near the equal-rate chain.

</details>

[Original statement](paper/intro.tex) · `th:finite`

<a name="result-fixed-moments"></a>

## Keeping five moments unchanged

**Assumptions.** Among all phase-type laws, fix the raw moments $m_j=j!$ for $1\le j\le 5$. Set $m_6=684+\delta$ with $0\lt \delta\lt 36$.

**Result.** One state fits the first five moments. The smallest number $M_6$ of transient states needed for all six satisfies

$$
\frac{91}{\delta}-5\lt M_6\le 3\left\lceil\frac{324}{\delta}\right\rceil+1.
$$

For $m_6=685$, this gives $M_6\ge87$. The table after Theorem 7.1 sharpens the upper bound from 973 to **955** by taking Erlang order 318 in the construction.

**Scope.** The exact minimum for this example is unknown from these bounds. At the excluded endpoint $m_6=720$, an exponential law of mean one matches all six moments.

<details>
<summary>Proof idea</summary>

Apply the moment bounds to the time remaining after a suitable age. This raises the lower bound for the example from 4 to 87 states.

</details>

### Does the result apply?

**Case 1.** A phase-type law has $m_j=j!$ for $1\le j\le5$. Its sixth moment is 685.

**Claim.** A phase-type model with at most 25 transient states can match all six moments of this law.

<details>
<summary>Show the answer</summary>

**Refuted.** Here $\delta=1$. The strict lower bound is $M_6\gt 86$, so at least 87 states are necessary.

</details>

**Case 2.** A phase-type law has $m_j=j!$ for $1\le j\le5$. Its sixth moment is 720.

**Claim.** A phase-type model with at most 25 transient states can match all six moments of this law.

<details>
<summary>Show the answer</summary>

**Supported.** An exponential law of mean one has $m_j=j!$ for every integer $j\ge1$. One state suffices. This endpoint lies outside the theorem.

</details>

**Case 3.** A phase-type law has $m_j=j!$ for $1\le j\le5$. The sixth moment is unknown.

**Claim.** A phase-type model with at most 25 transient states can match all six moments of this law.

<details>
<summary>Show the answer</summary>

**Undetermined.** Both 685 and 720 are possible. They give opposite answers to the question about 25 states.

</details>

[Original statement](paper/fixed.tex) · `th:fixed`

<a name="result-one-more-moment"></a>

## An exact jump in size

**Assumptions.** Choose an integer $n\ge2$. The moments may depend on $n$. Count the minimum number of transient states over all phase-type fits.

**Result.** There is a strictly positive acyclic phase-type law whose first five moments need exactly 3 states and whose first six need exactly $n+2$. These minima hold over all phase-type fits and also over strictly positive fits. A mixture of three exponentials fits the first five.

**Scope.** Strict positivity means no mass at time zero. The first five moments in this construction can change with the target size.

<details>
<summary>Proof idea</summary>

Separate two time scales. Remove the time spent in two short-lived states and apply the order-five inequality to what remains.

</details>

[Original statement](paper/jump.tex) · `th:jump`

## What was checked

The [Lean proof](lean/PhaseTypeMoments/Renewal.lean) starts at the recursive representation and derives the five integer bounds. The [formalization record](formalization.yaml) explains which probabilistic steps and real orders use the written argument. The [checks](checks/verify.py) expand the certificates and verify the examples. [Version 2](https://hexagonmath.org/2612.03584v2) gives a direct proof for integer orders 1 through 5 in Section 4.1. [Version 1](https://hexagonmath.org/2612.03584v1) gives the original descent argument.
