# A uniform power gap for powerful numbers

Let $n_k$ be the $k$th powerful natural number in increasing order. A number is powerful if every prime divisor $p$ occurs with $p^2$ dividing the number. The [strong variant of Erdős problem 364](https://github.com/google-deepmind/formal-conjectures/blob/eef6dee9d889a551dba1d506a43599ff56dd5291/FormalConjectures/ErdosProblems/364.lean) asks for one exponent that works at every index. We prove

$$
\exists c\in\mathbb R,\quad c>0\quad\text{and}\quad
\forall k\in\mathbb N,\quad n_{k+2}-n_k>n_k^c.
$$

[The Lean solution](Erdos364Solution.lean) exposes this result as `Erdos364.erdos_364.variants.strong` and `Erdos364.erdos_364_strong`. It also proves a quantitative bound for arbitrary triples. The [Mathlib-only challenge](Erdos364Challenge.lean) reproduces the [Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/eef6dee9d889a551dba1d506a43599ff56dd5291/FormalConjecturesForMathlib/Data/Nat/Full.lean). Both 0 and 1 have empty sets of prime factors in Lean. The sequence starts $0,1,4,8,9,\ldots$ and the subtraction in the formal statement takes place in $\mathbb R$.

**Scope.** The [separate question about three consecutive powerful numbers](https://www.erdosproblems.com/364) remains open for small triples. The theorem allows a gap of two whenever $n^c<2$. It rules out consecutive triples once $n^c\ge 2$, leaving a finite range far too large for a practical search.

## An explicit cutoff

Write $G=$ `EffectiveGranville.granvilleCutoff 4 4` and set

$$
B=8\left(\frac32\log 2+4G(1+2\log 2)\right).
$$

All logarithms are natural. The challenge gives the full expression for $G$ and calls $B$ `Erdos364.logBound`. These are noncomputable real expressions in Lean.

**`Erdos364.powerful_triple_cutoff`** applies whenever $0<n<n+u<n+v$ are three powerful integers. If $0<c\le 1/(64G)$ and $v\le n^c$, then $n<\exp B$. The three numbers need neither be adjacent in the enumeration nor be pairwise coprime.

### Why the dependence on coefficients matters

The offsets $u,v$ can change with $n$. A fixed-form consequence of abc with an unspecified constant depending on the polynomial gives no control over that change. Here [GranvilleRidout](https://github.com/saasom/effective-granville-ridout-roth/tree/c9639a711c8d4546fa6b61c793086f47a74edbe7) supplies `EffectiveGranville.effective_granville_additive`. Its additive term is linear in the logarithmic coefficient height, with the same multiplier for every pair of offsets.

Take $f(X)=X(X+u)(X+v)$. It is monic, primitive and separable over $\mathbb Q$. The degree-four binary form $XY(X+uY)(X+vY)$ has one simple root at infinity. At the coprime pair $(n,1)$ its value is $M=n(n+u)(n+v)$. With degree parameter 4 and $\varepsilon=1/4$ the imported theorem gives

$$
\frac74\log n < \log\operatorname{rad}(M)+4G h(f).
$$

Every prime dividing $M$ divides at least one powerful factor. Hence $\operatorname{rad}(M)^2\mid M$. Since $G>1$, the exponent is at most one and $v\le n$. Thus $M\le (2n)^3$, giving $\log\operatorname{rad}(M)\le \tfrac32\log(2n)$.

All coefficients are nonnegative, so their absolute sum equals $f(1)=(1+u)(1+v)$. Consequently

$$
h(f)=1+\log f(1)\le 1+2\log 2+2c\log n.
$$

The coefficient of $\log n$ contributed by the height term is at most $8Gc\le 1/8$. Subtracting this and the radical contribution leaves at least $7/4-3/2-1/8=1/8$. The strict inequality gives $\log n<B$.

### One exponent for every index

Choose $c=\min(1/(64G),\log 2/B)>0$. A positive starting value with outer gap at most $n^c$ would satisfy $c\log n<cB\le\log 2$. That forces the gap below two, impossible for three distinct integers.

Every square is powerful, so the set is infinite and `Nat.nth Nat.Powerful` is strictly increasing. The proof handles $k=0$ and $k=1$ directly. Their right sides are $0^c=0$ and $1^c=1$, while each outer gap is at least two. For every later index the positive-triple argument applies.

## Sources and credits

[Paul Erdős, p. 31](https://www.renyi.hu/~p_erdos/1976-39.pdf#page=7) proposed the two-step power gap in the proceedings of the Fifth Manitoba Conference on Numerical Mathematics, held in 1975 and published in 1976. The statement and definitions are adapted from Formal Conjectures, copyright 2025 The Formal Conjectures Authors, under Apache-2.0.

The Granville proof uses the integer probe obstruction associated with OpenAI’s [Vojta’s conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) and Witt-ring methods from [The abc conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf). The OAI Lean modules enter transitively through GranvilleRidout. See [formalization.yaml](formalization.yaml) for the source relationships. No priority claim is made.

Author and responsible maintainer — Sigurd Høystad. AI collaborators — Gemini Neon and GPT-6.3 Astra. [Apache-2.0](LICENSE).

## Local verification

The [manifest](lake-manifest.json) pins the dependencies for Lean 4.35.0. Run these commands from the repository root.

```sh
lake --wfail build
lake build Erdos364Challenge
lake --wfail build Erdos364Compare
lake env lean -DwarningAsError=true -DautoImplicit=false --stdin <<'LEAN'
import Erdos364Solution
import Erdos364Audit
run_meta Erdos364.Audit.sweep
LEAN
```

The default build checks the solution and [audit](Erdos364Audit.lean). Only the separate challenge target contains the two intentional placeholders. [Erdos364Compare](Erdos364Compare.lean) reads its compiled declarations as data and checks both theorem types and their definitions. The last command traverses private dependency bodies in a full environment. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[comparator.json](comparator.json) selects both theorems for Lake Comparator. The [manual preflight workflow](.github/workflows/palomar-preflight.yml) selects the full hosted profile.
