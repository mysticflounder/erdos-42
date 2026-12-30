# A quantitative form of Erdős problem 42

Label: PROVEN (1 referee report, all confirmed: referee/0042-proof1.json).

This is the working text that the referee checked and that the Lean development follows. The
paper, [`paper/erdos-42.pdf`](paper/erdos-42.pdf), presents the same argument with references.
Sections 6 and 7 (problem 43 and earlier work) were revised after the referee report.

## Statement

**Theorem.** There are absolute constants `c > 0` and `N_0` such that for every
`N >= N_0` and every nonempty Sidon set `A ⊂ {1,...,N}` there is a Sidon set
`B ⊂ {1,...,N}` with

    |B| >= c log N / log log N   and   (A - A) ∩ (B - B) = {0}.

Every subset of a Sidon set is a Sidon set, so this gives the assertion of
problem 42 for each fixed `M`, with a threshold `N_0(M) <= exp(C M log(2M))`
for an absolute constant `C`.

A *Sidon set* in an abelian group is a set in which `x + y = z + w` implies
`{x,y} = {z,w}`. All logarithms are natural.

The proof uses two external facts.

- Bertrand's postulate (Mathlib: `Nat.exists_prime_lt_and_le_two_mul`).
- The Cauchy-Davenport theorem: `|S + T| >= min(p, |S| + |T| - 1)` for nonempty
  `S, T ⊂ Z/pZ`, `p` prime (Mathlib: `ZMod.cauchy_davenport`). By induction,
  the `k`-fold sumset `kS` satisfies `|kS| >= min(p, k(|S| - 1) + 1)`.

## 1. Setup

Let `p` be a prime with `4N < p < 8N`, let `G = Z/pZ`, and let `a = |A|`.
The `a(a-1)` differences `x - y` with `x != y` in `A` are distinct (Sidon) and
nonzero, and lie in `[-(N-1), N-1]`. Hence `a(a-1) <= 2N - 2 < p/2`, and they
stay distinct and nonzero modulo `p`. Let `F ⊂ G` be the set of their residues.
Then `F = -F`, `0 ∉ F`, `|F| = a(a-1)`.

From `(a-1)^2 <= a(a-1) < p/2` we get `a < 1 + sqrt(p/2) <= sqrt p` for
`p >= 12`, and

    a^2 = |F| + a < p/2 + sqrt p <= 0.51 p     for p >= 10^4.          (1.1)

For `t ∈ G` let `h(t)` be the number of pairs `(x,y) ∈ A^2` with
`x - y ≡ t (mod p)`. So `h(0) = a` and `h(t) = 1_F(t)` for `t != 0`.

For `x ∈ G` let `v_x ∈ R^G` be the vector `v_x(z) = 1_A(z + x)`, where `A` is
regarded as a subset of `G`. Then `<v_x, v_y> = h(x - y)`. For a nonempty
`X ⊂ G` let `u_X = |X|^{-1} Σ_{x ∈ X} v_x`. For nonempty `X, Y` let
`e(X,Y)` be the proportion of the pairs `(x,y) ∈ X × Y` with `x - y ∉ F`. Then

    <u_X, u_Y> = 1 - e(X,Y) + a |X ∩ Y| / (|X||Y|).                    (1.2)

In particular `e(X,Y) >= 1 - <u_X, u_Y>` and `|u_X|^2 <= 1 + a/|X|`.
Translations act by isometries: `<u_{X+t}, u_{Y+t}> = <u_X, u_Y>`.

Put `def(X) = 1 - |u_X|^2`. Fix an integer `ℓ >= 1` and set

    θ = 1/(10^4 ℓ^2),   K = 10^4 ℓ^3,   q = (θ/2)^ℓ,   Q_1 = qp/(4ℓ),   Q_2 = Ka.

Assume that `p >= 10^4`, `ℓ < p/10`, and

    q^2 sqrt p >= 32 ℓ^2 K.                                             (1.3)

Since `a < sqrt p`, (1.3) gives `(Q_1/2) q = q^2 p/(8ℓ) >= 4 ℓ Q_2`. In
particular `Q_1 >= Q_2 >= ℓ^3`. Call a set `X` *large* if `|X| >= Q_2`. For
large `X`, `|u_X|^2 <= 1 + 1/K <= 1 + θ`. For large `X, Y`, the identity
`2<u,w> = |u|^2 + |w|^2 - |u-w|^2` therefore gives

    e(X,Y) >= 1 - <u_X,u_Y> >= |u_X - u_Y|^2 / 2 - θ.                  (1.4)

**Claim.** There is a Sidon set `C ⊂ G` with `|C| = ℓ` such that `x - y ∉ F`
for all `x, y ∈ C`.

Sections 2 and 3 are tools, Section 4 proves the Claim, and Section 5 deduces
the theorem.

## 2. Greedy selection

**Lemma 1.** Let `Q >= ℓ^3`, and let either

- (a) `W_1 = ... = W_ℓ = W`, where `e(Y,Y') >= θ` for all `Y, Y' ⊂ W` of size
  at least `Q`; or
- (b) `W_1, ..., W_ℓ ⊂ G` be such that `e(Y,Y') >= θ` whenever `i != j`,
  `Y ⊂ W_i`, `Y' ⊂ W_j`, and `|Y|, |Y'| >= Q`.

If `q |W_i| >= 4ℓQ` for every `i`, then the Claim holds.

*Proof.* Choose `x_1 ∈ W_1, ..., x_ℓ ∈ W_ℓ` one after the other. Before step
`i` let

    W_j' = {y ∈ W_j : y - x_r ∉ F for all r < i}      (j >= i),

and suppose that `|W_j'| >= (θ/2)^{i-1} |W_j|`; this is at least
`q|W_j| >= 4ℓQ`. For `j > i` let `Y_j` be the set of `x ∈ W_i'` for which fewer
than `(θ/2)|W_j'|` elements `y ∈ W_j'` satisfy `y - x ∉ F`. If
`|Y_j| >= Q`, then `e(Y_j, W_j') < θ/2`, against the hypothesis. So
`|Y_j| < Q`.

Call `x` *forbidden* if `x = x_r`, or `x = x_r + x_s - x_t`, or
`2x = x_r + x_s` for some `r, s, t < i`. There are at most
`ℓ + ℓ^3 + ℓ^2 <= 3ℓ^3 <= 3Q` forbidden elements (`p` is odd). If
`{x_1,...,x_{i-1}}` is a Sidon set and `x` is not forbidden, then
`{x_1,...,x_{i-1}, x}` is a Sidon set with one more element: a relation in which
`x` occurs, after cancelling equal terms on the two sides, has one of the forms
`x = x_r`, `x + x_t = x_r + x_s`, `2x = x_r + x_s`.

At most `(ℓ-1)Q + 3Q < 4ℓQ <= |W_i'|` elements are excluded, so a suitable
`x_i ∈ W_i'` exists. The size hypothesis persists for step `i + 1`. As `F = -F`
and `0 ∉ F`, the set `C = {x_1,...,x_ℓ}` has the required properties. ∎

## 3. Sets with small defect

**Lemma 2.** Let `X` be large with `def(X) <= θ`. Then there is `X* ⊂ X` with
`|X*| >= |X|/2` such that `|u_Y - u_X|^2 <= 10θ` for every large `Y ⊂ X*`.

*Proof.* For `x ∈ X`,
`<v_x, u_X> = |X|^{-1} Σ_{y ∈ X} h(x-y) <= 1 + a/|X| <= 1 + θ`. The mean of
`<v_x, u_X>` over `x ∈ X` is `|u_X|^2 >= 1 - θ`. So the nonnegative numbers
`1 + θ - <v_x,u_X>` have mean at most `2θ`, and at most `2/5` of them exceed
`5θ`. Let `X* = {x ∈ X : <v_x,u_X> >= 1 - 4θ}`; then `|X*| >= 3|X|/5`. If
`Y ⊂ X*` is large, then `<u_Y,u_X> >= 1 - 4θ` by averaging, and
`|u_Y - u_X|^2 <= 2(1 + θ) - 2(1 - 4θ) = 10θ`. ∎

**Lemma 3.** Let `X` be large with `def(X) <= θ`. For `t ∈ G` let
`D(t) = |u_X - u_{X+t}|`. For `0 < ρ <= 0.9` the set `S = {t : D(t) <= ρ}` has
at most `3ρp + 1` elements.

*Proof.* By translation invariance `D(s + t) <= D(s) + D(t)`, so `D <= kρ` on
`kS`. Next, `Σ_t <u_X, u_{X+t}>` is the average over `x, y ∈ X` of
`Σ_t h(x - y - t) = a^2`. With (1.1) the mean of `D(t)^2` over `t ∈ G` is

    2|u_X|^2 - 2a^2/p >= 2(1 - θ) - 1.02 > 0.81.

So `D(t) > 0.9` for some `t`. Let `k = floor(0.9/ρ) >= 1`; then `k >= 0.45/ρ`
and `kρ <= 0.9`, hence `kS != G`. By Cauchy-Davenport, `k(|S| - 1) + 1 < p`, so
`|S| < p/k + 1 <= (20/9)ρp + 1`. ∎

## 4. Proof of the Claim

**Case 1: `def(Z) >= θ` for every `Z ⊂ G` with `|Z| >= Q_1`.** If
`|Y|, |Y'| >= Q_1`, then

    e(Y,Y') >= 1 - <u_Y,u_{Y'}> >= 1 - (|u_Y|^2 + |u_{Y'}|^2)/2 >= θ.

Lemma 1(a) applies with `W = G` and `Q = Q_1`, because `qp = 4ℓQ_1`.

**Case 2: there is `X ⊂ G` with `|X| >= Q_1` and `def(X) < θ`.** As
`Q_1 >= Q_2`, `X` is large. Take `X*` from Lemma 2 and `S` from Lemma 3 with
`ρ = 13 sqrt θ = 0.13/ℓ`. Then `|S| <= 0.39 p/ℓ + 1`. Choose
`t_1, ..., t_ℓ ∈ G` one after the other with `t_i ∉ t_r + S` for `r < i`. This
is possible, since at most `(ℓ-1)(0.39p/ℓ + 1) < 0.39p + ℓ < p` elements are
excluded. Then `|u_{X+t_i} - u_{X+t_r}| = D(t_i - t_r) > ρ` for `r < i`.

Let `W_i = X* + t_i`. Let `i != j`, `Y ⊂ W_i`, `Y' ⊂ W_j`, `|Y|, |Y'| >= Q_2`.
By Lemma 2 and translation invariance, `|u_Y - u_{X+t_i}| <= sqrt(10θ)` and
`|u_{Y'} - u_{X+t_j}| <= sqrt(10θ)`. So
`|u_Y - u_{Y'}| >= (13 - 2 sqrt 10) sqrt θ > 6 sqrt θ`, and (1.4) gives
`e(Y,Y') >= 18θ - θ > θ`. Lemma 1(b) applies with `Q = Q_2`, because
`q|W_i| >= qQ_1/2 >= 4ℓQ_2`. ∎

## 5. Proof of the theorem

Let `ℓ = floor((1/10) log p / log log p)`. The logarithmic form of (1.3) is

    (1/2) log p >= 2ℓ log(2·10^4 ℓ^2) + log(32·10^4 ℓ^5).

For `ℓ <= log p` the right side is at most
`4ℓ log log p + O(ℓ + log log p) <= (0.4 + o(1)) log p`. So (1.3),
`ℓ < p/10`, `ℓ >= 1` and `p >= 10^4` hold once `N` exceeds an absolute
constant. Take `C` from the Claim.

Let `I ⊂ G` be the set of residues of `1, ..., N`. Since
`Σ_{s ∈ G} |C ∩ (I + s)| = |C| N`, some `s` has
`|(C - s) ∩ I| >= ℓN/p > ℓ/8`. Let `B ⊂ {1,...,N}` be the set of integers whose
residues form `(C - s) ∩ I`. Then `|B| > ℓ/8 >= c log N / log log N`. An
equality `x + y = z + w` in `B` holds modulo `p`, and reduction is injective on
`{1,...,N}`, so `B` is a Sidon set because `C` is.

Let `b != b'` in `B`. The residue of `b - b'` is a difference of two distinct
elements of `C`, so it is not in `F`. Hence `b - b'` is not a difference of two
elements of `A`: a nonzero difference of `A` has its residue in `F`. So
`(A - A) ∩ (B - B) ⊂ {0}`, and `0` belongs to both sets. ∎

## 6. Consequence for problem 43

Let `f(N)` be the maximum size of a Sidon set in `{1,...,N}`. The first question of problem 43
asks whether `binom(|A|,2) + binom(|B|,2) <= binom(f(N),2) + O(1)` for Sidon sets
`A, B ⊂ {1,...,N}` with `(A - A) ∩ (B - B) = {0}`.

The negative answer to this question was already known. T. Tao observed (5 December 2025,
https://www.erdosproblems.com/forum/thread/42) that a positive answer to problem 42 gives it, by
taking `|A| = f(N)`. K. Barreto, *Sidon Difference Avoidance* (29 April 2026), Corollary 1.2,
states it, and it is recorded at https://www.erdosproblems.com/43. What the theorem above adds is
a rate of growth for the excess.

Apply the theorem to a Sidon set `A` with `|A| = f(N)`. For large `N` this gives Sidon sets
`A, B ⊂ {1,...,N}` with `(A - A) ∩ (B - B) = {0}` and

    binom(|A|,2) + binom(|B|,2) >= binom(f(N),2) + c' (log N / log log N)^2

for an absolute constant `c' > 0`.

## 7. Relation to earlier work

The input is the one used in the 2026 proofs of problem 42 (Harjas Sandhu with GPT 5.5 Pro, and
the discussion by T. Bloom, W. Sawin and T. Tao, at
https://www.erdosproblems.com/forum/thread/42): `h = 1_A * 1_{-A}` is positive definite and
differs from the indicator function of the forbidden differences only at `0`, and `Z/pZ` has no
nontrivial proper subgroups.

In a post of 29 April 2026 in that thread, T. Tao sketched the argument with the arithmetic
regularity lemma: the indicator function of the forbidden differences is modelled by a function
`0 <= f <= 1`, and the Cauchy-Davenport theorem shows that the set `{f >= 1 - ε}` is small. The
step in Lemma 3 above, where Cauchy-Davenport bounds the set of translations that almost preserve
`u_X`, is parallel to this, with no model function.

The thread describes compactness proofs. In a post of 29 April 2026 K. Barreto reports claims of
an effective version obtained with GPT: `N_0(M) <= exp(exp(C M^2 log 2M))` and
`|B| >> (log log N / log log log N)^{1/2}`; the problem page records the second bound. The document
linked for them (Overleaf) could not be opened. Sections 2-4 above use neither compactness nor a
regularity lemma.

In the thread (30 April 2026) Bloom announces a different Fourier route "which delivers good
bounds though I think", with ideas of Kelley-Meka and from Chowla's cosine problem. No write-up of it was found,
and its bound is not stated there. No statement of a bound as strong as the theorem above was found
in the searches that ended on 29 December 2026. The README lists the earlier work and what could
not be read.
