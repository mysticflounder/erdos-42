/-
Copyright (c) 2026 mysticflounder. Released under the MIT license as described in the file LICENSE.
-/
import Erdos42

/-!
# Erdős problem 42, a quantitative form: solution module

This file imports the project, restates the definition and the theorem of `Challenge.lean` with
the same names and the same text, and proves the theorem from `Erdos42.main`.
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
  Erdos42.main

end Headline
