/-
Copyright (c) 2026 mysticflounder. Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# Erdős problem 42, a quantitative form: challenge module (Mathlib only)

This file imports Mathlib only and states the headline theorem with a `sorry` proof. To see what
is claimed, read this file; no definition of the project is used. `IsSidon` is restated here.

`Solution.lean` in this directory imports the project, restates the same definition and the same
theorem, and proves it. The leanprover/comparator run checks that the two statements agree and
that the proof uses only the axioms listed in `config.json`.

Notation: `A - A` is the pointwise difference set in `ℤ`, `Real.log` is the natural logarithm, and
`{1, …, N}` is `Finset.Icc 1 (N : ℤ)`.
-/

open Finset
open scoped Pointwise

namespace Headline

/-- A finite set `S` in an additive structure is a *Sidon set* if `x + y = z + w` with
`x, y, z, w ∈ S` implies `{x, y} = {z, w}`, that is, `(x, y)` is `(z, w)` or `(w, z)`. -/
def IsSidon {G : Type*} [Add G] (S : Finset G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y = z + w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

/-- There are absolute constants `c > 0` and `N₀` such that for every `N ≥ N₀` and every nonempty
Sidon set `A ⊆ {1, …, N}` there is a Sidon set `B ⊆ {1, …, N}` with `(A - A) ∩ (B - B) = {0}` and
`|B| ≥ c log N / log log N`. -/
theorem sidon_avoiding_differences : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℤ, A.Nonempty → A ⊆ Finset.Icc 1 (N : ℤ) → IsSidon A →
      ∃ B : Finset ℤ, B ⊆ Finset.Icc 1 (N : ℤ) ∧ IsSidon B ∧ (A - A) ∩ (B - B) = {0} ∧
        c * Real.log N / Real.log (Real.log N) ≤ (B.card : ℝ) :=
  sorry

end Headline
