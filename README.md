# A quantitative form of Erdős Problem #42: Sidon sets with disjoint differences

For every nonempty Sidon set `A ⊆ {1, …, N}` with `N` large, there is a Sidon set `B ⊆ {1, …, N}`
with `(A − A) ∩ (B − B) = {0}` and `|B| ≥ c log N / log log N`. This repository contains a paper,
a Lean 4 formalization of this theorem, and a
[leanprover/comparator](https://github.com/leanprover/comparator) gate for it.

- **Paper:** [`paper/erdos-42.pdf`](paper/erdos-42.pdf)
  (source [`paper/erdos-42.tex`](paper/erdos-42.tex))
- **Problem page:** https://www.erdosproblems.com/42

## The problem

Let `M ≥ 1` and let `N` be sufficiently large in terms of `M`. Is it true that for every Sidon set
`A ⊂ {1, …, N}` there is another Sidon set `B ⊂ {1, …, N}` of size `M` such that
`(A − A) ∩ (B − B) = {0}`?

A *Sidon set* is a set in which `x + y = z + w` implies `{x, y} = {z, w}`. The set `A` must be
nonempty; for empty `A` the intersection is empty.

## Earlier and concurrent work

The answer to the question for fixed `M` is **yes, and this was known before this work**.

- **`M = 2` and `M = 3`:** D. Sedov, January 2026
  ([forum thread](https://www.erdosproblems.com/forum/thread/42)). Lean for `M = 3`:
  [Gusarich/erdos42](https://github.com/Gusarich/erdos42), which takes one theorem on sum-free sets
  (arXiv:1409.5661) as an axiom.
- **Fixed `M` when `|A| = o(√N)`:** S. Dutta,
  [*A subcase of Problem #42*](https://sayandutta314159.blogspot.com/2026/02/a-subcase-of-problem-42.html),
  16 February 2026 (a greedy argument).
- **Every fixed `M`, no explicit threshold:** GPT 5.5 Pro, prompted by H. Sandhu, 27 April 2026;
  K. Barreto, [*Sidon Difference Avoidance*](https://drive.google.com/file/d/1xZQzwqvAZ2LK47rxQfHLzQKbKnZAuLzU/view),
  29 April 2026, Theorem 1.1; P. Chojecki,
  [*A Fourier-positive proof of Erdős Problem 42*](https://www.ulam.ai/research/erdos42-note.pdf),
  30 April 2026; N. Sothanaphan,
  [*A Compact Fourier-Compactness Proof of Erdős Problem 42*](https://drive.google.com/file/d/1dc-5n7NHDODwjp3on1n6e1LcBd2_IDXv/view),
  1 May 2026; H. Sandhu,
  [*A Compact Cayley Lemma and a Sidon Difference-Avoidance Theorem*](https://drive.google.com/file/d/137rQ5H1un2ZsKdq3WnAX_ZDhjyX78HZp/view),
  linked in the thread on 1 May 2026. These use compactness arguments.
- **Lean, every fixed `M`:**
  [Shashi456/erdos-formalizations](https://github.com/Shashi456/erdos-formalizations)
  (`Erdos/P42/CompactCayley/Proof.lean`, May 2026) and
  [plby/lean-proofs](https://github.com/plby/lean-proofs) (`Erdos42.lean`). We read their
  statements; we did not rebuild them.

**The starting point is shared with those proofs.** The function `1_A * 1_{−A}` is positive
definite and differs from the indicator function of the forbidden differences only at `0`, and
`Z/pZ` has no nontrivial proper subgroups. In a
[thread post of 29 April 2026](https://www.erdosproblems.com/forum/thread/42), T. Tao sketched the
argument with the arithmetic regularity lemma and used the Cauchy–Davenport theorem to show that
the set where the model function is close to `1` is small. Our bound on the number of translations
that almost preserve an average (Lemma 5.2 of the paper) is parallel to that step, with no model
function.

**Bounds that grow with `N`:**

- **Claimed for every nonempty Sidon set `A`:** `|B| ≥ c (log log N / log log log N)^{1/2}` and a
  threshold `N₀(M) ≤ exp(exp(C M² log 2M))`, reported by K. Barreto in a thread post of
  29 April 2026 as output of GPT; the problem page records the bound on `|B|`. We could not open
  the linked write-up (an Overleaf document). The bound proved here is larger.
- **An estimate, not a proof:** on 30 April 2026 T. Tao wrote that the success probability of a
  random `B` is "of the order of exp(−cM²) if N ≫ exp(CM²) perhaps, if I did the back of envelope
  calculations correctly". The thread then records that the input used applies to Sidon sets of
  maximum size, not to arbitrary maximal ones.
- **An announced route:** on 30 April 2026 T. Bloom mentioned "an alternative Fourier route which
  delivers good bounds though I think", "just a sketch at the moment". No bound is stated there and
  we found no write-up, so we cannot compare it with the theorem here.

**[Problem #43](https://www.erdosproblems.com/43).** Its first question asks whether
`binom(|A|,2) + binom(|B|,2) ≤ binom(f(N),2) + O(1)` for Sidon sets `A, B` with disjoint nonzero
differences, where `f(N)` is the maximum size of a Sidon set in `{1, …, N}`. **The negative answer
was already known:** T. Tao observed on 5 December 2025 that it follows from a positive answer to
#42; Barreto's note states it (Corollary 1.2); the problem page records it; and
[plby/lean-proofs](https://github.com/plby/lean-proofs) (`Erdos43.lean`) formalizes it. A
[draft of B. Kim](https://drive.google.com/file/d/1Y4Z-qo5O2_29Yx7HeNGyn3P9KhELIS47/view)
(30 April 2026) and the repository
[palmentropyc/erdos-43](https://github.com/palmentropyc/erdos-43) (29 December 2026) treat upper
bounds and generalisations; neither gives a rate of growth for the excess, and the second lists an
effective lower bound for it as an open question.

**Related:** P. Erdős and R. Freud, *On disjoint sets of differences*, J. Number Theory 18 (1984),
99–109, [doi:10.1016/0022-314X(84)90046-5](https://doi.org/10.1016/0022-314X(84)90046-5), study
infinite sets `A`, `B` with `(A − A) ∩ (B − B) = {0}` and their densities.

The searches for earlier work ended on 29 December 2026. They found no statement of the three
results below. Limits: the Overleaf document above could not be opened; no write-up of Bloom's
route exists in the sources searched; MathSciNet was not reached and full-text search of viXra and
rxiv was blocked; of several repositories only statements were read; the shared ChatGPT transcripts
linked in the thread were searched by keyword, with no size bound for `B` found, and were not read
line by line. If you know of earlier work, please open an issue.

## What this repository adds

| Result | Statement | Label | Checked by |
|---|---|---|---|
| Theorem 1.1 | For `N ≥ N₀` and every nonempty Sidon `A ⊆ {1, …, N}` there is a Sidon `B ⊆ {1, …, N}` with `(A − A) ∩ (B − B) = {0}` and `\|B\| ≥ c log N / log log N` | PROVEN | Lean kernel and nanoda; AI referee |
| Corollary 1.2 | It is enough for `\|B\| = M` that `N ≥ exp(C M log 2M)` | PROVEN | AI referee; not formalized |
| Corollary 1.3 | With `\|A\| = f(N)`, the excess in problem #43 can be `≥ c' (log N / log log N)²` | PROVEN | AI referee; not formalized |

Here `c`, `c'`, `C`, `N₀` are absolute constants and logarithms are natural. PROVEN means proved and
checked by an adversarial audit as listed; it does not mean human peer review. The proof works in
`Z/pZ` with a prime `p` between `4N` and `8N` and uses neither compactness nor a regularity lemma.
The only external facts are Bertrand's postulate and the Cauchy–Davenport theorem.

**Not ours:** the answer for fixed `M`, its first Lean proofs, and the negative answer to the first
question of #43.

## Files

| Path | Contents |
|---|---|
| [`paper/`](paper/) | the paper, LaTeX source and PDF |
| [`proof.md`](proof.md) | the working text of the proof that the referee checked and the Lean files follow; Sections 6 and 7 (problem #43, earlier work) were revised after that check |
| [`Erdos42/Main.lean`](Erdos42/Main.lean) | the Lean formalization |
| [`comparator/`](comparator/) | statement-only challenge, solution, comparator configuration, axiom audit |
| [`referee/0042-proof1.json`](referee/0042-proof1.json) | the AI referee report on `proof.md` |
| [`refproof1_check.py`](refproof1_check.py) | the referee's numerical checks (not part of the proof) |

## Lean formalization

Lean v4.37.0, Mathlib v4.37.0. Main theorem:

```lean
theorem Erdos42.main : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℤ, A.Nonempty → A ⊆ Finset.Icc 1 (N : ℤ) → IsSidon A →
      ∃ B : Finset ℤ, B ⊆ Finset.Icc 1 (N : ℤ) ∧ IsSidon B ∧ (A - A) ∩ (B - B) = {0} ∧
        c * Real.log N / Real.log (Real.log N) ≤ (B.card : ℝ)
```

- **External hypotheses:** none. Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) and
  the Cauchy–Davenport theorem (`ZMod.cauchy_davenport`) are in Mathlib.
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound`. The project has no `sorry`; the one
  `sorry` in `comparator/Headline/Challenge.lean` is the statement to be proved.
- **Not formalized:** Corollaries 1.2 and 1.3, and the statements about earlier work.

To see exactly what is claimed, read
[`comparator/Headline/Challenge.lean`](comparator/Headline/Challenge.lean). It imports only Mathlib,
restates the definition of a Sidon set, and states the theorem as
`Headline.sidon_avoiding_differences`, with `sorry` in place of the proof.
[`Solution.lean`](comparator/Headline/Solution.lean) proves the same statement from `Erdos42.main`.

### Build and check

With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get                 # Mathlib build cache
lake build                         # the project
comparator/check-conformance.sh    # Challenge and Solution, and the axiom audit
```

To run the comparator, which checks that the two statements agree, checks the axioms, and replays
the proof in the Lean kernel and in nanoda, follow
[`comparator/README.md`](comparator/README.md). The workflow
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml) does the same in CI.

The numerical checks run with `uv run refproof1_check.py`, and the paper builds with
`cd paper && latexmk -pdf erdos-42.tex`.

## How this was produced and checked

This work was written by AI.

- An AI agent (Anthropic Claude Opus 5.6) wrote the proof on 24 December 2026.
- Another AI agent of the same model checked it line by line. Its report is
  [`referee/0042-proof1.json`](referee/0042-proof1.json), with verdict `confirmed`. Paths that begin
  with `work/0042/` in the report refer to the root of this repository. The report says which
  sources that referee could not open; the later searches are described above.
- AI agents (Claude Opus 5.6) wrote the Lean formalization on 26 December 2026.
- An AI agent (Claude Sonnet 5.6) wrote the paper on 29 December 2026 from the checked proof and
  the search records.
- On the same day a further AI agent (Claude Sonnet 5.6) audited the paper: the proofs, including
  those of the two corollaries, the statement of Theorem 1.1 against the Lean files, and the account
  of earlier work against its sources. It reported no error in a theorem or a proof. This is again a
  check by the same model family.
- No human has reviewed the proofs, and there has been no peer review.

## How to cite

DOI (all versions): [10.5281/zenodo.25783862](https://doi.org/10.5281/zenodo.25783862).

See [`CITATION.cff`](CITATION.cff). In BibTeX:

```bibtex
@misc{McKenna2026Erdos42,
  author       = {McKenna, Adam},
  title        = {A quantitative form of {E}rd{\H{o}}s {P}roblem 42: {S}idon sets with disjoint differences},
  year         = {2026},
  doi          = {10.5281/zenodo.25783862},
  howpublished = {\url{https://github.com/mysticflounder/erdos-42}},
  note         = {Version 1.0.0; paper and Lean formalization}
}
```

## Licence

See [`LICENSE`](LICENSE): CC BY 4.0 for the text, including the paper, and for data; MIT for code,
including all Lean code.
