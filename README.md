# Erdős Problem #42: a Sidon set B of size c log N / log log N whose differences avoid those of A

For every nonempty Sidon set `A ⊆ {1, …, N}` with `N` large, there is a Sidon set `B ⊆ {1, …, N}`
with `(A − A) ∩ (B − B) = {0}` and `|B| ≥ c log N / log log N`. This repository contains a proof
and a Lean 4 formalization that can be checked with
[leanprover/comparator](https://github.com/leanprover/comparator).

Problem page: https://www.erdosproblems.com/42

## The problem

Let `M ≥ 1` and let `N` be sufficiently large in terms of `M`. Is it true that for every Sidon set
`A ⊂ {1, …, N}` there is another Sidon set `B ⊂ {1, …, N}` of size `M` such that
`(A − A) ∩ (B − B) = {0}`?

A *Sidon set* is a set in which `x + y = z + w` implies `{x, y} = {z, w}`. The set `A` must be
nonempty; for empty `A` the intersection is empty.

The answer is yes for every fixed `M`. This was known before our work; see below.

## Result

**Theorem.** There are absolute constants `c > 0` and `N₀` such that for every `N ≥ N₀` and every
nonempty Sidon set `A ⊆ {1, …, N}` there is a Sidon set `B ⊆ {1, …, N}` with

    (A − A) ∩ (B − B) = {0}   and   |B| ≥ c log N / log log N.

Logarithms are natural. Every subset of a Sidon set is a Sidon set, so the theorem gives the
statement of the problem for each fixed `M`, with a threshold `N₀(M) ≤ exp(C M log(2M))` for an
absolute constant `C`.

The proof is in [`proof.md`](proof.md). It works in `Z/pZ` with a prime `p` between `4N` and `8N`,
averages translates of the indicator function of `A`, and selects the points of `B` greedily. The
only external facts are Bertrand's postulate and the Cauchy–Davenport theorem. Section 6 of
`proof.md` gives a consequence for [problem #43](https://www.erdosproblems.com/43).

Status label: PROVEN. Here this means that the main theorem is checked by the Lean kernel and that
an AI referee confirmed the written proof. It does not mean human peer review.

## What is new and earlier work

**Ours:** the lower bound `|B| ≥ c log N / log log N`, uniform over all nonempty Sidon sets `A`
(and so the threshold `exp(C M log(2M))`); a proof that uses neither compactness nor a regularity
lemma; and the Lean formalization of this bound.

**Not ours:** the answer to the question for fixed `M`, and its first Lean proof.

Earlier results on this problem:

- **`M = 2` and `M = 3`:** D. Sedov, January 2026
  ([forum thread](https://www.erdosproblems.com/forum/thread/42)). Lean for `M = 3`:
  [Gusarich/erdos42](https://github.com/Gusarich/erdos42), which takes one theorem on sum-free sets
  (arXiv:1409.5661) as an axiom.
- **Every fixed `M`, no explicit threshold:** GPT 5.5 Pro, prompted by H. Sandhu, 27 April 2026;
  K. Barreto, [*Sidon Difference Avoidance*](https://drive.google.com/file/d/1xZQzwqvAZ2LK47rxQfHLzQKbKnZAuLzU/view),
  29 April 2026, Theorem 1.1; P. Chojecki,
  [*A Fourier-positive proof of Erdos Problem 42*](https://www.ulam.ai/research/erdos42-note.pdf),
  30 April 2026; N. Sothanaphan,
  [*A Compact Fourier-Compactness Proof of Erdős Problem 42*](https://drive.google.com/file/d/1dc-5n7NHDODwjp3on1n6e1LcBd2_IDXv/view),
  1 May 2026; H. Sandhu,
  [*A Compact Cayley Lemma and a Sidon Difference-Avoidance Theorem*](https://drive.google.com/file/d/137rQ5H1un2ZsKdq3WnAX_ZDhjyX78HZp/view),
  linked in the thread on 1 May 2026.
- **Lean, every fixed `M`:**
  [Shashi456/erdos-formalizations](https://github.com/Shashi456/erdos-formalizations),
  `Erdos/P42/CompactCayley/Proof.lean`, 10 May 2026. We read its statements; we did not rebuild it.
- **The closest earlier bound claimed for every nonempty Sidon set `A`:** `|B| ≥ c (log log N / log log log N)^{1/2}` for large `N`, stated by
  K. Barreto in an edit to a thread post of 29 April 2026 and recorded on the problem page. The same
  post gives the threshold `N₀(M) ≤ exp(exp(C M² log(2M)))`, described as "likely not sharp". We
  could not open the write-up linked for the bound (an Overleaf document). The bound proved here is
  larger.
- **An estimate:** in the thread (30 April 2026) T. Tao writes that the probability of avoiding
  `A − A` is "of the order of exp(−cM²) if N ≫ exp(CM²) perhaps, if I did the back of envelope
  calculations correctly". The estimate is for maximal Sidon sets `A` and comes without a proof. It
  would give `|B|` of order `(log N)^{1/2}`, which is larger than the previous bound and smaller than
  the one proved here.
- **An announced route:** in the thread (30 April 2026) T. Bloom mentions "an alternative Fourier
  route which delivers good bounds", "just a sketch at the moment". No bound is stated there and we
  found no write-up, so we cannot compare it with the theorem above.

The starting point is shared with the 2026 proofs: the function `1_A * 1_{−A}` is positive
definite and differs from the indicator function of the forbidden differences only at `0`, and
`Z/pZ` has no nontrivial proper subgroups.

Related: P. Erdős and R. Freud, *On disjoint sets of differences*, J. Number Theory 18 (1984),
99–109, [doi:10.1016/0022-314X(84)90046-5](https://doi.org/10.1016/0022-314X(84)90046-5), study
infinite sets `A`, `B` with `(A − A) ∩ (B − B) = {0}` and their densities. They do not treat a given
Sidon set `A` or ask for `B` to be a Sidon set.

The search for earlier work ended on 26 December 2026. It covered the problem page and its threads,
arXiv, GitHub and a local library. Besides the Overleaf document, we could not read two shared
ChatGPT transcripts linked in the thread, and we read only the statements of several of the GitHub
repositories. If you know of earlier work, please open an issue.

## Lean formalization

Lean v4.37.0, Mathlib v4.37.0. The project is [`Erdos42/Main.lean`](Erdos42/Main.lean). Main theorem:

```lean
theorem Erdos42.main : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℤ, A.Nonempty → A ⊆ Finset.Icc 1 (N : ℤ) → IsSidon A →
      ∃ B : Finset ℤ, B ⊆ Finset.Icc 1 (N : ℤ) ∧ IsSidon B ∧ (A - A) ∩ (B - B) = {0} ∧
        c * Real.log N / Real.log (Real.log N) ≤ (B.card : ℝ)
```

- **External hypotheses:** none. Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) and
  the Cauchy–Davenport theorem (`ZMod.cauchy_davenport`) are in Mathlib.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. There is no `sorry` in the project.
- **Not formalized:** the threshold `N₀(M) ≤ exp(C M log(2M))` and Section 6 of `proof.md`
  (problem #43).

To see exactly what is claimed, read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean). It imports only Mathlib,
restates the definition of a Sidon set, and states the theorem as
`Headline.sidon_avoiding_differences`, with `sorry` in place of the proof.
[`Solution.lean`](comparator/Headline/Solution.lean) proves the same statement from `Erdos42.main`.

Build, with [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get                 # Mathlib build cache
lake build                         # the project
comparator/check-conformance.sh    # Challenge and Solution, and the axiom audit
```

To run the comparator, which checks that the two statements agree, checks the axioms, and replays
the proof in the Lean kernel and in nanoda, follow
[`comparator/README.md`](comparator/README.md). The workflow
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml) does the same in CI.

## How this was produced and checked

- AI agents (Anthropic Claude models) wrote the proof, on 24 December 2026, during a sweep of the
  Erdős problems, and the Lean formalization, on 26 December 2026.
- An AI referee agent from the same model family checked the proof line by line. Its report is
  [`referee/0042-proof1.json`](referee/0042-proof1.json), with verdict `confirmed`. Paths that begin
  with `work/0042/` in the report refer to the root of this repository. The report says which
  sources that referee could not open; the later search is described above.
- There has been no human peer review.

Supporting programs, which are numerical checks and not part of the proof (run with
`uv run <file>`):

- `refproof1_check.py`: the referee's checks of the identities, lemmas and constants.
- `referee1_check.py`: a second set of checks of the same kind.
- `referee1_m3.py`: for small `N`, a SAT search for Sidon sets `A` that leave no `B` of size 3.

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for text and data, MIT for code. The Lean code is MIT.
