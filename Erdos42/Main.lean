import Mathlib

/-!
# Erdős problem 42: a quantitative form

**Theorem** (`Erdos42.main`).  There are absolute constants `c > 0` and `N₀` such that for every
`N ≥ N₀` and every nonempty Sidon set `A ⊆ {1, …, N}` there is a Sidon set `B ⊆ {1, …, N}` with
`(A - A) ∩ (B - B) = {0}` and `|B| ≥ c log N / log log N`.

The statement has no external hypothesis: the two theorems cited by the informal proof are in
mathlib (Bertrand's postulate, `Nat.exists_prime_lt_and_le_two_mul`, and the Cauchy-Davenport
theorem, `ZMod.cauchy_davenport`).

STATUS: complete.  Every lemma is proved, there is no `sorry`, and `main` depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.

"Step" refers to the sections and equation numbers of the informal proof
`proof.md` at the root of this repository.
-/

namespace Erdos42

open Finset
open scoped Pointwise

/-! ## Definitions -/

/-- A finite set `S` in an additive structure is a *Sidon set* if `x + y = z + w` with
`x, y, z, w ∈ S` implies `{x, y} = {z, w}`, that is, `(x, y)` is `(z, w)` or `(w, z)`. -/
def IsSidon {G : Type*} [Add G] (S : Finset G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y = z + w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

section Cyclic

variable {p : ℕ}

/-- The set `F` of nonzero differences of `A` (Step 1). -/
def diffs (A : Finset (ZMod p)) : Finset (ZMod p) := (A - A).erase 0

/-- The vector `v_x(z) = 1_A(z + x)` (Step 1). -/
noncomputable def v (A : Finset (ZMod p)) (x : ZMod p) : EuclideanSpace ℝ (ZMod p) :=
  WithLp.toLp 2 (fun z => if z + x ∈ A then (1 : ℝ) else 0)

/-- The mean `u_X` of the vectors `v_x`, `x ∈ X` (Step 1).  It is `0` for empty `X`. -/
noncomputable def u (A X : Finset (ZMod p)) : EuclideanSpace ℝ (ZMod p) :=
  ((X.card : ℝ)⁻¹) • ∑ x ∈ X, v A x

/-- The proportion `e(X, Y)` of the pairs `(x, y) ∈ X × Y` with `x - y ∉ F` (Step 1).
It is `0` if `X` or `Y` is empty. -/
noncomputable def e (F X Y : Finset (ZMod p)) : ℝ :=
  (((X ×ˢ Y).filter (fun xy => xy.1 - xy.2 ∉ F)).card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

/-- The translate `X + t`. -/
def shift (X : Finset (ZMod p)) (t : ZMod p) : Finset (ZMod p) := X.image (· + t)

/-- The `k`-fold sumset `kS`, with `0S = {0}`. -/
def sumsetPow (S : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | k + 1 => sumsetPow S k + S

/-- `θ = 1 / (10⁴ ℓ²)` (Step 1). -/
noncomputable def theta (l : ℕ) : ℝ := 1 / (10 ^ 4 * (l : ℝ) ^ 2)

/-- `K = 10⁴ ℓ³` (Step 1). -/
noncomputable def bigK (l : ℕ) : ℝ := 10 ^ 4 * (l : ℝ) ^ 3

/-- `q = (θ/2)^ℓ` (Step 1). -/
noncomputable def qq (l : ℕ) : ℝ := (theta l / 2) ^ l

/-! ## Step 1: setup in `ZMod p` -/

/-- Step 1: `a < √p`. -/
lemma card_lt_sqrt {a : ℕ} (hp : 12 ≤ p) (ha : 2 * (a * (a - 1)) < p) :
    (a : ℝ) < Real.sqrt p := by
  rw [Real.lt_sqrt (by positivity)]
  have : a ^ 2 < p := by
    rcases a with _ | _ | n
    · simp; omega
    · simp; omega
    · simp only [Nat.add_sub_cancel] at ha
      nlinarith
  exact_mod_cast this

/-- Step 1, (1.1): `a² ≤ 0.51 p`. -/
lemma card_sq_le {a : ℕ} (hp : 10 ^ 4 ≤ p) (ha : 2 * (a * (a - 1)) < p) :
    (a : ℝ) ^ 2 ≤ (0.51 : ℝ) * p := by
  have h1 := card_lt_sqrt (by omega) ha
  have hpR : (10 : ℝ) ^ 4 ≤ p := by exact_mod_cast hp
  have h2 : (100 : ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
  have h3 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by positivity)
  have h4 : 2 * a ^ 2 < p + 2 * a := by
    rcases a with _ | n
    · simp; omega
    · simp only [Nat.add_sub_cancel] at ha
      nlinarith
  have h5 : 2 * (a : ℝ) ^ 2 < p + 2 * a := by exact_mod_cast h4
  nlinarith

variable [Fact p.Prime]

lemma v_apply (A : Finset (ZMod p)) (x z : ZMod p) :
    v A x z = if z + x ∈ A then (1 : ℝ) else 0 := rfl

/-- Step 1: `⟨v_x, v_y⟩ = h(x - y)`, where `h(0) = a` and `h = 1_F` elsewhere. -/
lemma inner_v {A : Finset (ZMod p)} (hA : IsSidon A) (x y : ZMod p) :
    inner ℝ (v A x) (v A y) =
      if x = y then (A.card : ℝ) else if x - y ∈ diffs A then 1 else 0 := by
  have h0 : inner ℝ (v A x) (v A y) =
      ((univ.filter (fun z : ZMod p => z + x ∈ A ∧ z + y ∈ A)).card : ℝ) := by
    rw [PiLp.inner_apply, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [v_apply]
    by_cases h1 : z + x ∈ A <;> by_cases h2 : z + y ∈ A <;> simp [h1, h2]
  rw [h0]
  split_ifs with hxy hF
  · subst hxy
    congr 1
    refine Finset.card_nbij' (fun z => z + x) (fun z => z - x) ?_ ?_ ?_ ?_ <;>
      intro z hz <;> simp_all
  · rw [diffs, Finset.mem_erase, Finset.mem_sub] at hF
    obtain ⟨_, a, ha, b, hb, hab⟩ := hF
    have : univ.filter (fun z : ZMod p => z + x ∈ A ∧ z + y ∈ A) = {a - x} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases hA _ h1 _ hb _ ha _ h2 (by linear_combination -hab) with h | h
        · rw [← h.1]; ring
        · exact absurd (by linear_combination h.1) hxy
      · rintro rfl
        refine ⟨by simpa using ha, ?_⟩
        have : a - x + y = b := by linear_combination hab
        rwa [this]
    rw [this]; simp
  · have : univ.filter (fun z : ZMod p => z + x ∈ A ∧ z + y ∈ A) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      apply hF
      rw [diffs, Finset.mem_erase, Finset.mem_sub]
      exact ⟨sub_ne_zero.mpr hxy, _, h1, _, h2, by ring⟩
    rw [this]; simp

lemma inner_u_left (A Y : Finset (ZMod p)) (w : EuclideanSpace ℝ (ZMod p)) :
    inner ℝ (u A Y) w = (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, inner ℝ (v A y) w := by
  rw [u, real_inner_smul_left, sum_inner]

/-- Step 1, (1.2). -/
lemma inner_u {A : Finset (ZMod p)} (hA : IsSidon A) {X Y : Finset (ZMod p)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    inner ℝ (u A X) (u A Y) =
      1 - e (diffs A) X Y + (A.card : ℝ) * ((X ∩ Y).card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) := by
  have hX' : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  have hY' : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_ne_zero
  have key : ∑ x ∈ X, ∑ y ∈ Y, inner ℝ (v A x) (v A y) =
      (X.card : ℝ) * Y.card -
        (((X ×ˢ Y).filter (fun xy => xy.1 - xy.2 ∉ diffs A)).card : ℝ) +
        A.card * ((X ∩ Y).card : ℝ) := by
    have h1 : ∀ x y : ZMod p, inner ℝ (v A x) (v A y) =
        1 - (if x - y ∉ diffs A then (1 : ℝ) else 0) + A.card * (if x = y then (1 : ℝ) else 0) := by
      intro x y
      rw [inner_v hA]
      by_cases hxy : x = y
      · subst hxy; simp [diffs]
      · by_cases hF : x - y ∈ diffs A <;> simp [hxy, hF]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      · simp
      · rw [Finset.card_filter, Finset.sum_product]; push_cast; rfl
    · simp_rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_ite_eq]
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [inner_u_left]
  have h2 : ∀ x ∈ X, inner ℝ (v A x) (u A Y) =
      (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, inner ℝ (v A x) (v A y) := by
    intro x _
    rw [u, real_inner_smul_right, inner_sum]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, key, e]
  field_simp

lemma inner_v_shift (A : Finset (ZMod p)) (x y t : ZMod p) :
    inner ℝ (v A (x + t)) (v A (y + t)) = inner ℝ (v A x) (v A y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun z => ?_
  simp only [v_apply, Equiv.coe_addRight]
  rw [show z + t + x = z + (x + t) by ring, show z + t + y = z + (y + t) by ring]

lemma card_shift (X : Finset (ZMod p)) (t : ZMod p) : (shift X t).card = X.card :=
  Finset.card_image_of_injective _ (add_left_injective t)

lemma u_shift (A X : Finset (ZMod p)) (t : ZMod p) :
    u A (shift X t) = ((X.card : ℝ)⁻¹) • ∑ x ∈ X, v A (x + t) := by
  rw [u, card_shift, shift, Finset.sum_image fun a _ b _ h => add_left_injective t h]

/-- Step 1: translations act by isometries. -/
lemma inner_u_shift (A X Y : Finset (ZMod p)) (t : ZMod p) :
    inner ℝ (u A (shift X t)) (u A (shift Y t)) = inner ℝ (u A X) (u A Y) := by
  rw [u_shift, u_shift, u, u]
  simp only [real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum, inner_v_shift]

lemma norm_u_shift (A X : Finset (ZMod p)) (t : ZMod p) : ‖u A (shift X t)‖ = ‖u A X‖ := by
  have := inner_u_shift A X X t
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

lemma norm_sub_shift (A X Y : Finset (ZMod p)) (t : ZMod p) :
    ‖u A (shift X t) - u A (shift Y t)‖ = ‖u A X - u A Y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_u_shift, norm_u_shift, norm_u_shift]

lemma shift_shift (X : Finset (ZMod p)) (s t : ZMod p) : shift (shift X s) t = shift X (s + t) := by
  rw [shift, shift, shift, Finset.image_image]
  exact Finset.image_congr fun x _ => add_assoc x s t

omit [Fact p.Prime] in
lemma e_nonneg (F X Y : Finset (ZMod p)) : 0 ≤ e F X Y := by unfold e; positivity

/-- Step 1: `|u_X|² ≤ 1 + a / |X|`. -/
lemma norm_u_sq_le {A : Finset (ZMod p)} (hA : IsSidon A) {X : Finset (ZMod p)}
    (hX : X.Nonempty) : ‖u A X‖ ^ 2 ≤ 1 + (A.card : ℝ) / (X.card : ℝ) := by
  have hX' : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  rw [← real_inner_self_eq_norm_sq, inner_u hA hX hX, Finset.inter_self,
    mul_div_mul_right _ _ hX']
  linarith [e_nonneg (diffs A) X X]

/-- `|u_X|² ≤ 1 + θ` for large `X`. -/
lemma norm_u_sq_le' {A : Finset (ZMod p)} (hA : IsSidon A) {θ : ℝ} {X : Finset (ZMod p)}
    (hX : X.Nonempty) (hXl : (A.card : ℝ) ≤ θ * (X.card : ℝ)) : ‖u A X‖ ^ 2 ≤ 1 + θ := by
  have hX' : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have := norm_u_sq_le hA hX
  have h2 : (A.card : ℝ) / X.card ≤ θ := by rwa [div_le_iff₀ hX']
  linarith

/-- Step 1: `e(X, Y) ≥ 1 - ⟨u_X, u_Y⟩`. -/
lemma one_sub_inner_le_e {A : Finset (ZMod p)} (hA : IsSidon A) {X Y : Finset (ZMod p)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    1 - inner ℝ (u A X) (u A Y) ≤ e (diffs A) X Y := by
  rw [inner_u hA hX hY]
  have : 0 ≤ (A.card : ℝ) * ((X ∩ Y).card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) := by positivity
  linarith

/-- Step 1, (1.4).  "Large" enters only through `a ≤ θ |X|` and `a ≤ θ |Y|`. -/
lemma e_ge {A : Finset (ZMod p)} (hA : IsSidon A) {θ : ℝ} {X Y : Finset (ZMod p)}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXl : (A.card : ℝ) ≤ θ * (X.card : ℝ)) (hYl : (A.card : ℝ) ≤ θ * (Y.card : ℝ)) :
    ‖u A X - u A Y‖ ^ 2 / 2 - θ ≤ e (diffs A) X Y := by
  have h1 := one_sub_inner_le_e hA hX hY
  have h2 := norm_u_sq_le' hA hX hXl
  have h3 := norm_u_sq_le' hA hY hYl
  rw [norm_sub_sq_real]
  linarith

/-! ## Step 2: greedy selection -/

lemma sidon_insert {C : Finset (ZMod p)} (hC : IsSidon C) {x : ZMod p}
    (h1 : ∀ r ∈ C, ∀ s ∈ C, ∀ t ∈ C, x + t ≠ r + s) (h2 : ∀ r ∈ C, ∀ s ∈ C, x + x ≠ r + s) :
    IsSidon (insert x C) := by
  have h0 : x ∉ C := fun h => h1 x h x h x h rfl
  intro a ha b hb c hc d hd h
  rw [Finset.mem_insert] at ha hb hc hd
  by_cases hac : a = c
  · subst hac; exact Or.inl ⟨rfl, add_left_cancel h⟩
  by_cases had : a = d
  · subst had; exact Or.inr ⟨rfl, by linear_combination h⟩
  have hbc : b ≠ c := by rintro rfl; exact had (by linear_combination h)
  have hbd : b ≠ d := by rintro rfl; exact hac (by linear_combination h)
  exfalso
  rcases ha with rfl | ha
  · replace hc := hc.resolve_left (Ne.symm hac)
    replace hd := hd.resolve_left (Ne.symm had)
    rcases hb with rfl | hb
    · exact h2 _ hc _ hd h
    · exact h1 _ hc _ hd _ hb h
  · rcases hb with rfl | hb
    · replace hc := hc.resolve_left (Ne.symm hbc)
      replace hd := hd.resolve_left (Ne.symm hbd)
      exact h1 _ hc _ hd _ ha (by linear_combination h)
    · rcases hc with rfl | hc
      · replace hd := hd.resolve_left (fun hh => ?_)
        · exact h1 _ ha _ hb _ hd h.symm
        · subst hh; exact h2 _ ha _ hb h.symm
      · rcases hd with rfl | hd
        · exact h1 _ ha _ hb _ hc (by linear_combination -h)
        · rcases hC a ha b hb c hc d hd h with h | h
          · exact hac h.1
          · exact had h.1

/-- Step 2: few vertices `x` of `Y` have small degree to `Y'`. -/
lemma card_bad_lt {F Y Y' : Finset (ZMod p)} {θ Q : ℝ} (hθ0 : 0 < θ) (hQ : 0 < Q)
    (hY' : 0 < (Y'.card : ℝ))
    (h : ∀ Z ⊆ Y, Q ≤ (Z.card : ℝ) → θ ≤ e F Z Y') :
    ((Y.filter (fun x => ((Y'.filter (fun y => x - y ∉ F)).card : ℝ) < θ / 2 * Y'.card)).card : ℝ)
      < Q := by
  set Z := Y.filter (fun x => ((Y'.filter (fun y => x - y ∉ F)).card : ℝ) < θ / 2 * Y'.card)
    with hZ
  by_contra hcon
  push Not at hcon
  have h1 := h Z (Finset.filter_subset _ _) hcon
  have hZ0 : 0 < (Z.card : ℝ) := hQ.trans_le hcon
  rw [e, le_div_iff₀ (by positivity)] at h1
  have h2 : (((Z ×ˢ Y').filter (fun xy => xy.1 - xy.2 ∉ F)).card : ℝ) ≤
      Z.card * (θ / 2 * Y'.card) := by
    have : ((Z ×ˢ Y').filter (fun xy => xy.1 - xy.2 ∉ F)).card =
        ∑ x ∈ Z, (Y'.filter (fun y => x - y ∉ F)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      simp_rw [Finset.card_filter]
    rw [this]
    push_cast
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [hZ, Finset.mem_filter] at hx
    exact hx.2.le
  have : 0 < θ * (Z.card * Y'.card) := by positivity
  nlinarith

/-- Step 2, Lemma 1, form (b).  Form (a) is the case where all `W i` are the same set. -/
lemma greedy (hp2 : p ≠ 2) {F : Finset (ZMod p)} (hFneg : ∀ t ∈ F, -t ∈ F) (hF0 : (0 : ZMod p) ∉ F)
    {l : ℕ} (hl : 1 ≤ l) {θ Q : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hQ : (l : ℝ) ^ 3 ≤ Q)
    (W : Fin l → Finset (ZMod p))
    (hW : ∀ i j, i ≠ j → ∀ Y ⊆ W i, ∀ Y' ⊆ W j,
      Q ≤ (Y.card : ℝ) → Q ≤ (Y'.card : ℝ) → θ ≤ e F Y Y')
    (hsize : ∀ i, 4 * (l : ℝ) * Q ≤ (θ / 2) ^ l * ((W i).card : ℝ)) :
    ∃ C : Finset (ZMod p), IsSidon C ∧ C.card = l ∧ ∀ x ∈ C, ∀ y ∈ C, x - y ∉ F := by
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hQ1 : 1 ≤ Q := (one_le_pow₀ hlR).trans hQ
  have hlQ : Q ≤ l * Q := by nlinarith
  have hneg : ∀ a b : ZMod p, a - b ∉ F → b - a ∉ F := by
    intro a b h h'
    exact h (by simpa using hFneg _ h')
  have main : ∀ i : ℕ, i ≤ l → ∃ C : Finset (ZMod p), IsSidon C ∧ C.card = i ∧
      (∀ x ∈ C, ∀ y ∈ C, x - y ∉ F) ∧ ∀ j : Fin l, i ≤ j.val →
        (θ / 2) ^ i * ((W j).card : ℝ) ≤ (((W j).filter (fun y => ∀ c ∈ C, y - c ∉ F)).card : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨∅, by simp [IsSidon], rfl, by simp, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨C, hC, hCi, hCF, hCW⟩ := ih (by omega)
      set W' : Fin l → Finset (ZMod p) := fun j => (W j).filter (fun y => ∀ c ∈ C, y - c ∉ F)
        with hW'
      have hbig : ∀ j : Fin l, i ≤ j.val → 4 * (l : ℝ) * Q ≤ (W' j).card := by
        intro j hj
        refine (hsize j).trans (le_trans ?_ (hCW j hj))
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      let i0 : Fin l := ⟨i, by omega⟩
      let Bad : Fin l → Finset (ZMod p) := fun j => (W' i0).filter
        (fun x => (((W' j).filter (fun y => x - y ∉ F)).card : ℝ) < θ / 2 * (W' j).card)
      have hBad : ∀ j : Fin l, i < j.val → ((Bad j).card : ℝ) < Q := by
        intro j hj
        have h4 := hbig j hj.le
        refine card_bad_lt hθ0 (by linarith) (by nlinarith) fun Z hZ hZQ => ?_
        refine hW i0 j ?_ Z (hZ.trans (Finset.filter_subset _ _)) _ (Finset.filter_subset _ _) hZQ
          (by nlinarith)
        intro h; rw [← h] at hj; exact lt_irrefl _ hj
      let E1 := (univ.filter (fun j : Fin l => i < j.val)).biUnion Bad
      let E2 := C + C - C
      let E3 := univ.filter (fun x : ZMod p => x + x ∈ C + C)
      have hE1 : (E1.card : ℝ) ≤ l * Q := by
        have h1 : (E1.card : ℝ) ≤ ∑ j ∈ univ.filter (fun j : Fin l => i < j.val), ((Bad j).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        refine h1.trans ((Finset.sum_le_card_nsmul _ _ Q fun j hj => ?_).trans ?_)
        · exact (hBad j (Finset.mem_filter.mp hj).2).le
        · rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have := Finset.card_filter_le (univ : Finset (Fin l)) (fun j => i < j.val)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
      have hCC : (C + C).card ≤ i * i := by
        simpa [hCi] using Finset.card_add_le (s := C) (t := C)
      have hE2' : E2.card ≤ l ^ 3 := by
        have h1 : E2.card ≤ (C + C).card * C.card := Finset.card_sub_le
        rw [hCi] at h1
        calc E2.card ≤ _ := h1
          _ ≤ i * i * i := Nat.mul_le_mul_right _ hCC
          _ = i ^ 3 := by ring
          _ ≤ l ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
        rw [ZMod.natCast_eq_zero_iff] at h'
        exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
      have hE3' : E3.card ≤ l ^ 3 := by
        have h1 : E3.card ≤ (C + C).card := by
          refine Finset.card_le_card_of_injOn (fun x => x + x) ?_ ?_
          · intro x hx
            exact (Finset.mem_filter.mp hx).2
          · intro x _ y _ hxy
            have : (2 : ZMod p) * (x - y) = 0 := by
              have hxy' : x + x = y + y := hxy
              linear_combination hxy'
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2ne)
        calc E3.card ≤ i * i := h1.trans hCC
          _ ≤ l * l := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ l ^ 3 := by nlinarith [Nat.mul_le_mul_left (l * l) hl]
      have hE2 : (E2.card : ℝ) ≤ Q := le_trans (by exact_mod_cast hE2') hQ
      have hE3 : (E3.card : ℝ) ≤ Q := le_trans (by exact_mod_cast hE3') hQ
      have hE : (E1 ∪ E2 ∪ E3).card < (W' i0).card := by
        have h1 : ((E1 ∪ E2 ∪ E3).card : ℝ) ≤ E1.card + E2.card + E3.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h2 := hbig i0 le_rfl
        have : ((E1 ∪ E2 ∪ E3).card : ℝ) < (W' i0).card := by linarith
        exact_mod_cast this
      obtain ⟨x, hxW, hxE⟩ := Finset.exists_mem_notMem_of_card_lt_card hE
      simp only [Finset.mem_union, not_or] at hxE
      obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hxE
      have hxC : ∀ c ∈ C, x - c ∉ F := (Finset.mem_filter.mp hxW).2
      have hs1 : ∀ r ∈ C, ∀ s ∈ C, ∀ t ∈ C, x + t ≠ r + s := by
        intro r hr s hs t ht h
        exact hx2 (Finset.mem_sub.mpr ⟨r + s, Finset.add_mem_add hr hs, t, ht,
          by linear_combination -h⟩)
      have hs2 : ∀ r ∈ C, ∀ s ∈ C, x + x ≠ r + s := by
        intro r hr s hs h
        exact hx3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ Finset.add_mem_add hr hs⟩)
      have hxnC : x ∉ C := fun h => hs1 x h x h x h rfl
      refine ⟨insert x C, sidon_insert hC hs1 hs2, by rw [Finset.card_insert_of_notMem hxnC, hCi],
        ?_, ?_⟩
      · intro a ha b hb
        rw [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · simpa using hF0
        · exact hxC _ hb
        · exact hneg _ _ (hxC _ ha)
        · exact hCF _ ha _ hb
      · intro j hj
        have hxB : x ∉ Bad j := fun h => hx1 (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, h⟩)
        have h1 : θ / 2 * (W' j).card ≤ ((W' j).filter (fun y => x - y ∉ F)).card := by
          by_contra hcon
          exact hxB (Finset.mem_filter.mpr ⟨hxW, not_le.mp hcon⟩)
        have h2 : (W' j).filter (fun y => x - y ∉ F) ⊆
            (W j).filter (fun y => ∀ c ∈ insert x C, y - c ∉ F) := by
          intro y hy
          rw [Finset.mem_filter, Finset.mem_filter] at hy
          refine Finset.mem_filter.mpr ⟨hy.1.1, fun c hc => ?_⟩
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact hneg _ _ hy.2
          · exact hy.1.2 c hc
        have h3 : (((W' j).filter (fun y => x - y ∉ F)).card : ℝ) ≤
            ((W j).filter (fun y => ∀ c ∈ insert x C, y - c ∉ F)).card := by
          exact_mod_cast Finset.card_le_card h2
        refine le_trans ?_ (h1.trans h3)
        rw [pow_succ']
        have := mul_le_mul_of_nonneg_left (hCW j (by omega)) (show 0 ≤ θ / 2 by positivity)
        linarith
  obtain ⟨C, h1, h2, h3, _⟩ := main l le_rfl
  exact ⟨C, h1, h2, h3⟩

/-! ## Step 3: sets with small defect -/

/-- Step 3, Lemma 2. -/
lemma small_defect_subset {A : Finset (ZMod p)} (hA : IsSidon A) {θ : ℝ} (hθ : 0 < θ)
    {X : Finset (ZMod p)} (hX : X.Nonempty) (hXl : (A.card : ℝ) ≤ θ * (X.card : ℝ))
    (hdef : 1 - ‖u A X‖ ^ 2 ≤ θ) :
    ∃ X' ⊆ X, (X.card : ℝ) / 2 ≤ (X'.card : ℝ) ∧
      ∀ Y ⊆ X', Y.Nonempty → (A.card : ℝ) ≤ θ * (Y.card : ℝ) →
        ‖u A Y - u A X‖ ^ 2 ≤ 10 * θ := by
  have hX0 : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  set g : ZMod p → ℝ := fun x => inner ℝ (v A x) (u A X) with hg
  have hle : ∀ x, g x ≤ 1 + θ := by
    intro x
    have hvx : v A x = u A {x} := by simp [u]
    have h1 : g x = inner ℝ (u A {x}) (u A X) := by rw [hg, ← hvx]
    rw [h1, inner_u hA (Finset.singleton_nonempty x) hX, Finset.card_singleton]
    have h2 := e_nonneg (diffs A) {x} X
    have h3 : ((({x} ∩ X : Finset (ZMod p)).card : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.card_singleton x).le
    have h4 : (A.card : ℝ) * ((({x} ∩ X : Finset (ZMod p)).card : ℕ) : ℝ) /
        (((1 : ℕ) : ℝ) * X.card) ≤ θ := by
      rw [div_le_iff₀ (by simpa using hX0)]
      have : (0 : ℝ) ≤ A.card := by positivity
      push_cast
      nlinarith
    linarith
  have hsum : ∑ x ∈ X, g x = X.card * ‖u A X‖ ^ 2 := by
    have h1 := inner_u_left A X (u A X)
    rw [real_inner_self_eq_norm_sq] at h1
    rw [h1]; field_simp; rfl
  set B := X.filter (fun x => ¬ (1 - 4 * θ ≤ g x)) with hB
  have hBcard : 5 * (B.card : ℝ) ≤ 2 * X.card := by
    have h1 : (B.card : ℝ) * (5 * θ) ≤ ∑ x ∈ B, (1 + θ - g x) := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
      have := (Finset.mem_filter.mp hx).2
      linarith
    have h2 : ∑ x ∈ B, (1 + θ - g x) ≤ ∑ x ∈ X, (1 + θ - g x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => by linarith [hle x]
    have h3 : ∑ x ∈ X, (1 + θ - g x) = X.card * (1 + θ - ‖u A X‖ ^ 2) := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul]; ring
    have h4 : (X.card : ℝ) * (1 + θ - ‖u A X‖ ^ 2) ≤ X.card * (2 * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hX0.le
    have h5 : θ * (5 * (B.card : ℝ)) ≤ θ * (2 * X.card) := by linarith
    exact le_of_mul_le_mul_left h5 hθ
  refine ⟨X.filter (fun x => 1 - 4 * θ ≤ g x), Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 : ((X.filter (fun x => 1 - 4 * θ ≤ g x)).card : ℝ) + B.card = X.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := X) (fun x => 1 - 4 * θ ≤ g x)
    linarith
  · intro Y hY hYne hYl
    have hY0 : (0 : ℝ) < Y.card := by exact_mod_cast hYne.card_pos
    have h1 : 1 - 4 * θ ≤ inner ℝ (u A Y) (u A X) := by
      rw [inner_u_left, ← div_eq_inv_mul, le_div_iff₀ hY0, mul_comm, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun x hx => (Finset.mem_filter.mp (hY hx)).2
    have h2 := norm_u_sq_le' hA hYne hYl
    have h3 := norm_u_sq_le' hA hX hXl
    rw [norm_sub_sq_real]
    linarith

/-- External facts, second item: the iterated Cauchy-Davenport bound
`|kS| ≥ min(p, k(|S| - 1) + 1)`. -/
lemma card_sumsetPow {S : Finset (ZMod p)} (hS : S.Nonempty) (k : ℕ) :
    min p (k * (S.card - 1) + 1) ≤ (sumsetPow S k).card := by
  induction k with
  | zero => simp [sumsetPow]
  | succ k ih =>
    have hne : (sumsetPow S k).Nonempty := by
      rw [← Finset.card_pos]
      have : 0 < p := (Fact.out : p.Prime).pos
      omega
    have h1 := ZMod.cauchy_davenport (Fact.out : p.Prime) hne hS
    have h2 := hS.card_pos
    rw [sumsetPow, Nat.succ_mul]
    omega

/-- Step 3: the sum over `t` of `⟨u_X, u_{X+t}⟩` is `a²`. -/
lemma sum_inner_shift (A : Finset (ZMod p)) {X : Finset (ZMod p)} (hX : X.Nonempty) :
    ∑ t : ZMod p, inner ℝ (u A X) (u A (shift X t)) = (A.card : ℝ) ^ 2 := by
  have hX0 : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  have hc : ∀ x : ZMod p, ∑ z : ZMod p, (if z + x ∈ A then (1 : ℝ) else 0) = A.card := by
    intro x
    rw [Fintype.sum_equiv (Equiv.addRight x) (fun z => if z + x ∈ A then (1 : ℝ) else 0)
      (fun z => if z ∈ A then (1 : ℝ) else 0) (fun z => rfl)]
    simp
  have hvv : ∀ x y : ZMod p, ∑ t : ZMod p, inner ℝ (v A x) (v A (y + t)) = (A.card : ℝ) ^ 2 := by
    intro x y
    simp_rw [PiLp.inner_apply]
    rw [Finset.sum_comm]
    have : ∀ z : ZMod p, ∑ t : ZMod p, inner ℝ (v A x z) (v A (y + t) z) =
        (if z + x ∈ A then (1 : ℝ) else 0) * A.card := by
      intro z
      rw [← hc (z + y), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [v_apply, v_apply, show z + (y + t) = t + (z + y) by ring]
      simp [mul_comm]
    simp_rw [this]
    rw [← Finset.sum_mul, hc, sq]
  have h1 : ∀ t : ZMod p, inner ℝ (u A X) (u A (shift X t)) =
      (X.card : ℝ)⁻¹ * ((X.card : ℝ)⁻¹ * ∑ x ∈ X, ∑ y ∈ X, inner ℝ (v A x) (v A (y + t))) := by
    intro t
    rw [inner_u_left, u_shift]
    simp_rw [real_inner_smul_right, inner_sum]
    rw [← Finset.mul_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ x ∈ X, ∑ t : ZMod p, ∑ y ∈ X, inner ℝ (v A x) (v A (y + t)) =
      X.card * (A.card : ℝ) ^ 2 := by
    intro x _
    rw [Finset.sum_comm]
    simp_rw [hvv]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Step 3, Lemma 3.  The hypothesis `a² ≤ 0.51 p` is (1.1), and `θ ≤ 10⁻⁴` holds for the `θ` of
Step 1. -/
lemma card_almost_periods {A : Finset (ZMod p)} (hA2 : (A.card : ℝ) ^ 2 ≤ (0.51 : ℝ) * p)
    {θ : ℝ} (hθ : θ ≤ 1 / 10 ^ 4) {X : Finset (ZMod p)} (hX : X.Nonempty)
    (hdef : 1 - ‖u A X‖ ^ 2 ≤ θ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ (0.9 : ℝ)) :
    ((univ.filter (fun t : ZMod p => ‖u A X - u A (shift X t)‖ ≤ ρ)).card : ℝ) ≤
      3 * ρ * p + 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set D : ZMod p → ℝ := fun t => ‖u A X - u A (shift X t)‖ with hD
  set S := univ.filter (fun t : ZMod p => D t ≤ ρ) with hS
  have hD0 : D 0 = 0 := by
    have : shift X 0 = X := by rw [shift]; simp_rw [add_zero]; exact Finset.image_id
    simp only [hD, this, sub_self, norm_zero]
  have hadd : ∀ s t, D (s + t) ≤ D s + D t := by
    intro s t
    have h1 : ‖u A (shift X t) - u A (shift X (s + t))‖ = D s := by
      rw [← shift_shift, norm_sub_shift]
    have h2 := norm_sub_le_norm_sub_add_norm_sub (u A X) (u A (shift X t)) (u A (shift X (s + t)))
    rw [h1] at h2
    linarith
  have hk : ∀ k : ℕ, ∀ t ∈ sumsetPow S k, D t ≤ k * ρ := by
    intro k
    induction k with
    | zero => intro t ht; rw [sumsetPow, Finset.mem_singleton] at ht; rw [ht, hD0]; simp
    | succ k ih =>
      intro t ht
      rw [sumsetPow, Finset.mem_add] at ht
      obtain ⟨y, hy, z, hz, rfl⟩ := ht
      have h1 := ih y hy
      have h2 : D z ≤ ρ := (Finset.mem_filter.mp hz).2
      have h3 := hadd y z
      push_cast
      linarith
  obtain ⟨t0, ht0⟩ : ∃ t, (0.9 : ℝ) < D t := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ t : ZMod p, D t ^ 2 ≤ p * (0.81 : ℝ) := by
      have := Finset.sum_le_card_nsmul univ (fun t => D t ^ 2) (0.81 : ℝ) fun t _ => by
        have h0 : 0 ≤ D t := norm_nonneg _
        have := hcon t
        nlinarith
      rwa [Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
    have h2 : ∑ t : ZMod p, D t ^ 2 = p * (2 * ‖u A X‖ ^ 2) - 2 * (A.card : ℝ) ^ 2 := by
      have : ∀ t, D t ^ 2 = 2 * ‖u A X‖ ^ 2 - 2 * inner ℝ (u A X) (u A (shift X t)) := by
        intro t
        rw [hD]
        simp only
        rw [norm_sub_sq_real, norm_u_shift]; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, sum_inner_shift A hX,
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have h3 : (p : ℝ) * (2 * (1 - 1 / 10 ^ 4)) ≤ p * (2 * ‖u A X‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hp0.le
    norm_num at h3
    linarith
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hD0]; exact hρ0.le⟩⟩
  set k := ⌊(0.9 : ℝ) / ρ⌋₊ with hkdef
  have hy1 : 1 ≤ (0.9 : ℝ) / ρ := by rwa [le_div_iff₀ hρ0, one_mul]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_floor_iff _).mpr hy1
  have hk2 : (0.9 : ℝ) / ρ < k + 1 := Nat.lt_floor_add_one _
  have hk3 : (k : ℝ) ≤ 0.9 / ρ := Nat.floor_le (by positivity)
  rw [le_div_iff₀ hρ0] at hk3
  rw [div_lt_iff₀ hρ0] at hk2
  have hlt : (sumsetPow S k).card < p := by
    have h1 : t0 ∉ sumsetPow S k := fun h => by linarith [hk k t0 h]
    have h2 := (Finset.card_lt_univ_of_notMem h1)
    rwa [ZMod.card] at h2
  have hCD := card_sumsetPow hSne k
  have h4 : k * (S.card - 1) < p := by omega
  have h5 : (k : ℝ) * ((S.card : ℝ) - 1) < p := by
    have h6 : ((k * (S.card - 1) : ℕ) : ℝ) < p := by exact_mod_cast h4
    rwa [Nat.cast_mul, Nat.cast_sub hSne.card_pos, Nat.cast_one] at h6
  have h6 : (0 : ℝ) ≤ (S.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ S.card := by exact_mod_cast hSne.card_pos
    linarith
  have h7 : (0.45 : ℝ) ≤ k * ρ := by nlinarith
  have h8 : (0.45 : ℝ) * ((S.card : ℝ) - 1) ≤ ρ * p := by
    calc (0.45 : ℝ) * ((S.card : ℝ) - 1) ≤ (k * ρ) * ((S.card : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right h7 h6
      _ = ρ * (k * ((S.card : ℝ) - 1)) := by ring
      _ ≤ ρ * p := mul_le_mul_of_nonneg_left h5.le hρ0.le
  have h9 : 0 < ρ * p := by positivity
  linarith

/-! ## Step 4: the Claim -/

/-- Step 4: greedy choice of the translations `t_i`. -/
lemma choose_translations (S : Finset (ZMod p)) (n : ℕ) (h : n * S.card < p) :
    ∃ t : ℕ → ZMod p, ∀ i < n, ∀ r < i, t i - t r ∉ S := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨t, ht⟩ := ih (by omega)
    have hE : ((Finset.range n).biUnion fun r => S.image (· + t r)).card
        < (univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      have h1 := Finset.card_biUnion_le_card_mul (Finset.range n)
        (fun r => S.image (· + t r)) S.card fun r _ => Finset.card_image_le
      rw [Finset.card_range] at h1
      omega
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hE
    refine ⟨Function.update t n x, fun i hi r hr => ?_⟩
    rw [Function.update_of_ne (by omega : r ≠ n)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Function.update_of_ne hi.ne]; exact ht i hi r hr
    · rw [Function.update_self]
      intro hS
      exact hx (Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr,
        Finset.mem_image.mpr ⟨_, hS, by ring⟩⟩)

/-- Step 4: the Claim of Step 1.  The last hypothesis is (1.3). -/
lemma claim {A : Finset (ZMod p)} (hne : A.Nonempty) (hA : IsSidon A)
    (hcard : 2 * (A.card * (A.card - 1)) < p) (hp : 10 ^ 4 ≤ p) {l : ℕ} (hl : 1 ≤ l)
    (hlp : 10 * l < p) (h13 : 32 * (l : ℝ) ^ 2 * bigK l ≤ qq l ^ 2 * Real.sqrt p) :
    ∃ C : Finset (ZMod p), IsSidon C ∧ C.card = l ∧ ∀ x ∈ C, ∀ y ∈ C, x - y ∉ diffs A := by
  have hL : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hL0 : (0 : ℝ) < l := by linarith
  have ha1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hne.card_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : p ≠ 2 := by omega
  have hsq := card_sq_le hp hcard
  have hsqrt := card_lt_sqrt (by omega) hcard
  have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  set a : ℝ := (A.card : ℝ) with ha
  set w : ℝ := 1 / (100 * l) with hw
  have hw0 : 0 < w := by positivity
  have hwl : w * l = 1 / 100 := by rw [hw]; field_simp
  have hw1 : w ≤ 1 / 100 := by nlinarith
  set θ := theta l with hθ
  have hθw : θ = w ^ 2 := by rw [hθ, theta, hw]; field_simp; norm_num
  have hθ0 : 0 < θ := by rw [hθw]; positivity
  have hθ1 : θ ≤ 1 / 10 ^ 4 := by rw [hθw]; nlinarith
  have hKθ : θ * bigK l = l := by rw [hθ, theta, bigK]; field_simp
  set K := bigK l with hK
  have hK3 : (l : ℝ) ^ 3 ≤ K := by
    rw [hK, bigK]
    have : (0 : ℝ) ≤ (l : ℝ) ^ 3 := by positivity
    linarith
  have hl3 : (1 : ℝ) ≤ (l : ℝ) ^ 3 := one_le_pow₀ hL
  have hK0 : 0 < K := by linarith
  set q := qq l with hq
  have hqdef : q = (θ / 2) ^ l := rfl
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hq1 : q ≤ 1 := by rw [hqdef]; exact pow_le_one₀ (by positivity) (by linarith)
  set Q1 := q * p / (4 * l) with hQ1
  set Q2 := K * a with hQ2
  have h4Q1 : 4 * l * Q1 = q * p := by rw [hQ1]; field_simp
  have hQ10 : 0 < Q1 := by positivity
  have hQ20 : 0 < Q2 := by positivity
  have hQ23 : (l : ℝ) ^ 3 ≤ Q2 := by nlinarith
  have hmain : 4 * l * Q2 ≤ q * (Q1 / 2) := by
    have h1 : 32 * (l : ℝ) ^ 2 * K * a ≤ q ^ 2 * p := by
      calc 32 * (l : ℝ) ^ 2 * K * a ≤ 32 * (l : ℝ) ^ 2 * K * Real.sqrt p :=
            mul_le_mul_of_nonneg_left hsqrt.le (by positivity)
        _ ≤ (q ^ 2 * Real.sqrt p) * Real.sqrt p :=
            mul_le_mul_of_nonneg_right h13 (Real.sqrt_nonneg _)
        _ = q ^ 2 * p := by rw [mul_assoc, hss]
    have h2 : q ^ 2 * p = q * (4 * l * Q1) := by rw [h4Q1]; ring
    have h3 : (8 * (l : ℝ)) * (4 * l * Q2) ≤ (8 * (l : ℝ)) * (q * (Q1 / 2)) := by
      rw [hQ2]; linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hQ12 : Q2 ≤ Q1 := by nlinarith [mul_le_mul_of_nonneg_right hq1 hQ10.le]
  have hlarge : ∀ X : Finset (ZMod p), Q2 ≤ X.card → a ≤ θ * X.card := by
    intro X hX
    calc a ≤ l * a := by nlinarith
      _ = θ * Q2 := by rw [hQ2, ← mul_assoc, hKθ]
      _ ≤ θ * X.card := mul_le_mul_of_nonneg_left hX hθ0.le
  have hnonempty : ∀ X : Finset (ZMod p), Q2 ≤ X.card → X.Nonempty := by
    intro X hX
    have : (0 : ℝ) < X.card := hQ20.trans_le hX
    exact Finset.card_pos.mp (by exact_mod_cast this)
  have hFneg : ∀ t ∈ diffs A, -t ∈ diffs A := by
    intro t ht
    rw [diffs, Finset.mem_erase, Finset.mem_sub] at ht ⊢
    obtain ⟨h0, x, hx, y, hy, rfl⟩ := ht
    exact ⟨neg_ne_zero.mpr h0, y, hy, x, hx, by ring⟩
  have hF0 : (0 : ZMod p) ∉ diffs A := by simp [diffs]
  by_cases hcase : ∀ Z : Finset (ZMod p), Q1 ≤ Z.card → θ ≤ 1 - ‖u A Z‖ ^ 2
  · -- Case 1
    refine greedy hp2 hFneg hF0 hl hθ0 (by linarith) (hQ23.trans hQ12) (fun _ => univ) ?_ ?_
    · intro i j _ Y _ Y' _ hY hY'
      have h1 := one_sub_inner_le_e hA (hnonempty Y (hQ12.trans hY)) (hnonempty Y' (hQ12.trans hY'))
      have h2 := hcase Y hY
      have h3 := hcase Y' hY'
      have h4 := norm_sub_sq_real (u A Y) (u A Y')
      have h5 := sq_nonneg ‖u A Y - u A Y'‖
      linarith
    · intro _
      rw [Finset.card_univ, ZMod.card, h4Q1, hqdef]
  · -- Case 2
    push Not at hcase
    obtain ⟨X, hXQ, hXdef⟩ := hcase
    have hXne := hnonempty X (hQ12.trans hXQ)
    have hdef : 1 - ‖u A X‖ ^ 2 ≤ θ := hXdef.le
    obtain ⟨X', _, hX'card, hX'⟩ :=
      small_defect_subset hA hθ0 hXne (hlarge X (hQ12.trans hXQ)) hdef
    have hSc := card_almost_periods hsq hθ1 hXne hdef (ρ := 13 * w) (by positivity) (by linarith)
    set S := univ.filter (fun t : ZMod p => ‖u A X - u A (shift X t)‖ ≤ 13 * w) with hS
    have hlS : l * S.card < p := by
      have h1 : (l : ℝ) * S.card ≤ l * (3 * (13 * w) * p + 1) :=
        mul_le_mul_of_nonneg_left hSc hL0.le
      have h2 : (l : ℝ) * (3 * (13 * w) * p + 1) = 39 * (w * l) * p + l := by ring
      have h3 : 10 * (l : ℝ) < p := by exact_mod_cast hlp
      rw [hwl] at h2
      have : (l : ℝ) * S.card < p := by linarith
      exact_mod_cast this
    obtain ⟨t, ht⟩ := choose_translations S l hlS
    have hsep1 : ∀ i < l, ∀ r < i, 13 * w < ‖u A (shift X (t r)) - u A (shift X (t i))‖ := by
      intro i hi r hr
      have h1 := ht i hi r hr
      rw [hS, Finset.mem_filter, not_and, not_le] at h1
      have h2 := h1 (Finset.mem_univ _)
      rwa [← norm_sub_shift A X _ (t r), shift_shift, sub_add_cancel] at h2
    have hsep : ∀ i j : Fin l, i ≠ j →
        13 * w < ‖u A (shift X (t i)) - u A (shift X (t j))‖ := by
      intro i j hij
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : i.val ≠ j.val) with h | h
      · exact hsep1 j j.2 i h
      · rw [norm_sub_rev]; exact hsep1 i i.2 j h
    have hnear : ∀ (s : ZMod p), ∀ Y ⊆ shift X' s, Q2 ≤ Y.card →
        ‖u A Y - u A (shift X s)‖ ≤ 3.2 * w := by
      intro s Y hY hYQ
      have h1 : shift Y (-s) ⊆ X' := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hY hy)
        simpa using hx
      have h2 : shift (shift Y (-s)) s = Y := by
        rw [shift_shift, neg_add_cancel]; simp [shift]
      have h3 : Q2 ≤ (shift Y (-s)).card := by rwa [card_shift]
      have h4 := hX' _ h1 (hnonempty _ h3) (hlarge _ h3)
      rw [← norm_sub_shift A _ _ s, h2, hθw] at h4
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [sq_nonneg w]
    refine greedy hp2 hFneg hF0 hl hθ0 (by linarith) hQ23 (fun i => shift X' (t i)) ?_ ?_
    · intro i j hij Y hY Y' hY' hYQ hYQ'
      have h1 := e_ge hA (hnonempty Y hYQ) (hnonempty Y' hYQ') (hlarge Y hYQ) (hlarge Y' hYQ')
      have h2 := hnear _ Y hY hYQ
      have h3 := hnear _ Y' hY' hYQ'
      have h4 := hsep i j hij
      have h5 := norm_sub_le_norm_sub_add_norm_sub (u A (shift X (t i))) (u A Y)
        (u A (shift X (t j)))
      have h6 := norm_sub_le_norm_sub_add_norm_sub (u A Y) (u A Y') (u A (shift X (t j)))
      rw [norm_sub_rev (u A (shift X (t i))) (u A Y)] at h5
      have h7 : 6 * w ≤ ‖u A Y - u A Y'‖ := by linarith
      have h8 : (6 * w) ^ 2 ≤ ‖u A Y - u A Y'‖ ^ 2 := pow_le_pow_left₀ (by positivity) h7 2
      have h9 : (6 * w) ^ 2 = 36 * θ := by rw [hθw]; ring
      rw [h9] at h8
      linarith
    · intro i
      rw [card_shift]
      refine hmain.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) hq0.le

/-! ## Transfer between `{1, …, N}` and `ZMod p` (Steps 1 and 5) -/

/-- Reduction modulo `p` is injective on short ranges. -/
lemma cast_inj_of_lt (p : ℕ) {m n : ℤ} (h1 : m - n < p) (h2 : n - m < p)
    (h : (m : ZMod p) = (n : ZMod p)) : m = n := by
  have h3 : ((m - n : ℤ) : ZMod p) = 0 := by push_cast; rw [h, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
  have := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.mpr ⟨by linarith, h1⟩)
  linarith

/-- Step 1, first paragraph: reduction modulo `p` of a Sidon set in `{1, …, N}`, `4N < p`. -/
lemma reduce {N : ℕ} (hNp : 4 * N < p) {A : Finset ℤ} (hAN : A ⊆ Finset.Icc 1 (N : ℤ))
    (hA : IsSidon A) :
    IsSidon (A.image (Int.cast : ℤ → ZMod p)) ∧
      (A.image (Int.cast : ℤ → ZMod p)).card = A.card ∧ 2 * (A.card * (A.card - 1)) < p := by
  have hb : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (hAN hx)
  have hNp' : 4 * (N : ℤ) < p := by exact_mod_cast hNp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy z hz w hw h
    rw [Finset.mem_image] at hx hy hz hw
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨z, hz, rfl⟩ := hz
    obtain ⟨w, hw, rfl⟩ := hw
    have h1 := hb x hx
    have h2 := hb y hy
    have h3 := hb z hz
    have h4 := hb w hw
    have h5 : x + y = z + w := cast_inj_of_lt p (by linarith) (by linarith) (by exact_mod_cast h)
    rcases hA x hx y hy z hz w hw h5 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨by rw [h], by rw [h']⟩
    · exact Or.inr ⟨by rw [h], by rw [h']⟩
  · refine Finset.card_image_of_injOn fun x hx y hy h => ?_
    have h1 := hb x hx
    have h2 := hb y hy
    exact cast_inj_of_lt p (by linarith) (by linarith) h
  · have h1 : A.offDiag.card ≤ (Finset.Icc (1 - (N : ℤ)) (N - 1)).card := by
      refine Finset.card_le_card_of_injOn (fun xy => xy.1 - xy.2) ?_ ?_
      · intro xy hxy
        obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hxy
        have h1 := hb _ hx
        have h2 := hb _ hy
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩)
      · intro xy hxy zw hzw h
        obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
        obtain ⟨hz, hw, _⟩ := Finset.mem_offDiag.mp hzw
        have h' : xy.1 - xy.2 = zw.1 - zw.2 := h
        rcases hA _ hx _ hw _ hz _ hy (by linarith) with h | h
        · exact Prod.ext h.1 h.2.symm
        · exact absurd h.1 hne
    rw [Finset.offDiag_card, Int.card_Icc] at h1
    have h2 : A.card * (A.card - 1) = A.card * A.card - A.card := by
      rw [Nat.mul_sub, mul_one]
    have := (Fact.out : p.Prime).pos
    omega

/-- Step 5, last two paragraphs: some translate of `C` meets the residues of `1, …, N` in at least
`|C| N / p` points, and these are the residues of the required set `B`. -/
lemma pull_back {N : ℕ} (hNp : 4 * N < p) {A : Finset ℤ} (hne : A.Nonempty)
    (hAN : A ⊆ Finset.Icc 1 (N : ℤ)) {C : Finset (ZMod p)} (hCne : C.Nonempty) (hC : IsSidon C)
    (hCF : ∀ x ∈ C, ∀ y ∈ C, x - y ∉ diffs (A.image (Int.cast : ℤ → ZMod p))) :
    ∃ B : Finset ℤ, B ⊆ Finset.Icc 1 (N : ℤ) ∧ IsSidon B ∧ (A - A) ∩ (B - B) = {0} ∧
      C.card * N ≤ p * B.card := by
  have hNp' : 4 * (N : ℤ) < p := by exact_mod_cast hNp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let B : ZMod p → Finset ℤ := fun s => (Finset.Icc 1 (N : ℤ)).filter (fun n => (n : ZMod p) + s ∈ C)
  have hsum : ∑ s : ZMod p, (B s).card = C.card * N := by
    simp_rw [B, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ n : ℤ, ∑ s : ZMod p, (if (n : ZMod p) + s ∈ C then 1 else 0) = C.card := by
      intro n
      rw [Fintype.sum_equiv (Equiv.addLeft (n : ZMod p)) (fun s => if (n : ZMod p) + s ∈ C then 1 else 0)
        (fun z => if z ∈ C then 1 else 0) (fun z => rfl)]
      simp
    simp_rw [this]
    simp [mul_comm]
  obtain ⟨s, hs⟩ : ∃ s, C.card * N ≤ p * (B s).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ s : ZMod p, p * (B s).card < ∑ _s : ZMod p, C.card * N :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hcon s
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at h1
    exact lt_irrefl _ h1
  have hb : ∀ x ∈ B s, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  have hbC : ∀ x ∈ B s, (x : ZMod p) + s ∈ C := fun x hx => (Finset.mem_filter.mp hx).2
  have hN1 : 1 ≤ N := by
    obtain ⟨x, hx⟩ := hne
    have := Finset.mem_Icc.mp (hAN hx)
    omega
  have hBne : (B s).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : 0 < C.card * N := Nat.mul_pos hCne.card_pos hN1
    exact Nat.pos_of_mul_pos_left (h1.trans_le hs)
  refine ⟨B s, Finset.filter_subset _ _, ?_, ?_, hs⟩
  · intro x hx y hy z hz w hw h
    have h1 := hb x hx
    have h2 := hb y hy
    have h3 := hb z hz
    have h4 := hb w hw
    have h5 : ((x : ZMod p) + s) + (y + s) = (z + s) + (w + s) := by
      have : ((x + y : ℤ) : ZMod p) = ((z + w : ℤ) : ZMod p) := by rw [h]
      push_cast at this
      linear_combination this
    rcases hC _ (hbC x hx) _ (hbC y hy) _ (hbC z hz) _ (hbC w hw) h5 with ⟨h, h'⟩ | ⟨h, h'⟩
    · left
      exact ⟨cast_inj_of_lt p (by linarith) (by linarith) (add_right_cancel h),
        cast_inj_of_lt p (by linarith) (by linarith) (add_right_cancel h')⟩
    · right
      exact ⟨cast_inj_of_lt p (by linarith) (by linarith) (add_right_cancel h),
        cast_inj_of_lt p (by linarith) (by linarith) (add_right_cancel h')⟩
  · ext d
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.mp h1
      obtain ⟨z, hz, w, hw, h⟩ := Finset.mem_sub.mp h2
      by_contra h0
      apply hCF _ (hbC z hz) _ (hbC w hw)
      rw [diffs, Finset.mem_erase, Finset.mem_sub]
      have h3 : ((z : ZMod p) + s) - (w + s) = (x : ZMod p) - y := by
        have : ((z - w : ℤ) : ZMod p) = ((x - y : ℤ) : ZMod p) := by rw [h]
        push_cast at this
        linear_combination this
      rw [h3]
      refine ⟨fun h4 => h0 ?_, _, Finset.mem_image_of_mem _ hx, _, Finset.mem_image_of_mem _ hy, rfl⟩
      have hx' := Finset.mem_Icc.mp (hAN hx)
      have hy' := Finset.mem_Icc.mp (hAN hy)
      exact sub_eq_zero.mpr
        (cast_inj_of_lt p (by linarith) (by linarith) (sub_eq_zero.mp h4))
    · rintro rfl
      obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hy⟩ := hBne
      exact ⟨Finset.mem_sub.mpr ⟨x, hx, x, hx, sub_self _⟩,
        Finset.mem_sub.mpr ⟨y, hy, y, hy, sub_self _⟩⟩

end Cyclic

/-! ## Step 5: choice of `ℓ` -/

/-- Step 5: `ℓ = ⌊(1/10) log p / log log p⌋`. -/
noncomputable def ell (p : ℕ) : ℕ := ⌊(1 / 10 : ℝ) * Real.log p / Real.log (Real.log p)⌋₊

lemma tendsto_log_nat : Filter.Tendsto (fun p : ℕ => Real.log p) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `C log log p ≤ log p` for all large `p`. -/
lemma eventually_loglog_le {C : ℝ} (hC : 0 < C) :
    ∀ᶠ p : ℕ in Filter.atTop, C * Real.log (Real.log p) ≤ Real.log p := by
  have h1 := Real.isLittleO_log_id_atTop.bound (inv_pos.mpr hC)
  filter_upwards [tendsto_log_nat.eventually h1, tendsto_log_nat.eventually_ge_atTop 1]
    with p hp hp1
  rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log p)] at hp
  have h2 := (le_abs_self _).trans hp
  rwa [← div_eq_inv_mul, le_div_iff₀ hC, mul_comm] at h2

/-- Step 5, first paragraph: the conditions of the Claim hold for all large `p`. -/
lemma ell_conditions : ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
    10 ^ 4 ≤ p ∧ 1 ≤ ell p ∧ 10 * ell p < p ∧
      32 * (ell p : ℝ) ^ 2 * bigK (ell p) ≤ qq (ell p) ^ 2 * Real.sqrt p := by
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, Real.exp c = 2 * 10 ^ 4 := ⟨_, Real.exp_log (by norm_num)⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, Real.exp c = 32 * 10 ^ 4 := ⟨_, Real.exp_log (by norm_num)⟩
  have hM := (Real.tendsto_log_atTop.comp tendsto_log_nat).eventually_ge_atTop
  rw [← Filter.eventually_atTop]
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 4), hM 1, hM (10 * c₁),
    hM c₂, eventually_loglog_le (show (0 : ℝ) < 75 by norm_num)]
    with p hp hM1 hM2 hM3 hx
  simp only [Function.comp] at hM1 hM2 hM3
  have hp0 : (0 : ℝ) < p := by
    have : 0 < p := by omega
    exact_mod_cast this
  set x := Real.log p with hxdef
  set M := Real.log x with hMdef
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < M := by linarith
  have hy : (1 / 10 : ℝ) * x / M * M = x / 10 := by field_simp
  have hy1 : 1 ≤ (1 / 10 : ℝ) * x / M := by rw [le_div_iff₀ hM0]; linarith
  have hl1 : 1 ≤ ell p := (Nat.one_le_floor_iff _).mpr hy1
  have hly : (ell p : ℝ) ≤ (1 / 10 : ℝ) * x / M := Nat.floor_le (by linarith)
  have hlM : (ell p : ℝ) * M ≤ x / 10 := by
    rw [← hy]; exact mul_le_mul_of_nonneg_right hly hM0.le
  have hL : (1 : ℝ) ≤ ell p := by exact_mod_cast hl1
  have hlx : 10 * (ell p : ℝ) ≤ x := by nlinarith
  refine ⟨hp, hl1, ?_, ?_⟩
  · have h1 := Real.log_le_sub_one_of_pos hp0
    have : 10 * (ell p : ℝ) < p := by linarith
    exact_mod_cast this
  · set L : ℝ := (ell p : ℝ) with hLdef
    have hL0 : 0 < L := by linarith
    have hlogL : Real.log L ≤ M := Real.log_le_log hL0 (by linarith)
    have hθ : theta (ell p) / 2 = Real.exp (-(c₁ + 2 * Real.log L)) := by
      rw [Real.exp_neg, Real.exp_add, hc₁, mul_comm (2 : ℝ) (Real.log L),
        Real.exp_mul, Real.exp_log hL0, theta, ← hLdef]
      rw [Real.rpow_two]
      field_simp
    have hq : qq (ell p) ^ 2 = Real.exp (-(2 * L * (c₁ + 2 * Real.log L))) := by
      rw [qq, hθ, ← pow_mul, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      rw [← hLdef]; ring
    have hs : Real.sqrt p = Real.exp (x / 2) := by
      rw [Real.exp_half, hxdef, Real.exp_log hp0]
    have hlhs : 32 * L ^ 2 * bigK (ell p) = Real.exp (c₂ + 5 * Real.log L) := by
      rw [Real.exp_add, hc₂, mul_comm (5 : ℝ) (Real.log L), Real.exp_mul,
        Real.exp_log hL0, bigK, ← hLdef]
      have : L ^ (5 : ℝ) = L ^ (5 : ℕ) := by exact_mod_cast Real.rpow_natCast L 5
      rw [this]; ring
    rw [hlhs, hq, hs, ← Real.exp_add, Real.exp_le_exp]
    have h1 : 2 * L * (c₁ + 2 * Real.log L) ≤ 2 * L * (2.1 * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 2 * L * (2.1 * M) = 4.2 * (L * M) := by ring
    linarith

/-- Step 5, second paragraph: `ℓ / 8 ≥ c log N / log log N`. -/
lemma ell_lower : ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ N p : ℕ, N₁ ≤ N → 4 * N < p → p ≤ 8 * N →
    c * Real.log N / Real.log (Real.log N) ≤ (ell p : ℝ) / 8 := by
  refine ⟨1 / 320, by norm_num, ?_⟩
  have h : ∀ᶠ N : ℕ in Filter.atTop, ∀ p : ℕ, 4 * N < p → p ≤ 8 * N →
      (1 / 320 : ℝ) * Real.log N / Real.log (Real.log N) ≤ (ell p : ℝ) / 8 := by
    filter_upwards [Filter.eventually_ge_atTop 8, tendsto_log_nat.eventually_ge_atTop 2,
      eventually_loglog_le (show (0 : ℝ) < 20 by norm_num)] with N hN hX hXM p hp1 hp2
    have hN0 : (0 : ℝ) < N := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hNp : (N : ℝ) ≤ p := by
      have : N ≤ p := by omega
      exact_mod_cast this
    have hpN : (p : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : p ≤ N ^ 2 := by nlinarith
      exact_mod_cast this
    have hx1 : Real.log N ≤ Real.log p := Real.log_le_log hN0 hNp
    have hx2 : Real.log p ≤ 2 * Real.log N := by
      have := Real.log_le_log (hN0.trans_le hNp) hpN
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    set X := Real.log N with hXdef
    set x := Real.log p with hxdef
    have hM0 : 0 < Real.log X := Real.log_pos (by linarith)
    have hm0 : 0 < Real.log x := Real.log_pos (by linarith)
    have hM : Real.log x ≤ 2 * Real.log X := by
      have h1 := Real.log_le_log (by linarith : 0 < x) hx2
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX
      linarith
    have hy : X / (20 * Real.log X) ≤ (1 / 10 : ℝ) * x / Real.log x := by
      rw [div_le_div_iff₀ (by positivity) hm0]
      calc X * Real.log x ≤ x * (2 * Real.log X) :=
            mul_le_mul hx1 hM hm0.le (by linarith)
        _ = 1 / 10 * x * (20 * Real.log X) := by ring
    have hy1 : 1 ≤ X / (20 * Real.log X) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h1 : (1 : ℝ) ≤ ell p := by
      exact_mod_cast (Nat.one_le_floor_iff _).mpr (hy1.trans hy)
    have h2 : (1 / 10 : ℝ) * x / Real.log x < ell p + 1 := Nat.lt_floor_add_one _
    have h3 : (1 / 320 : ℝ) * X / Real.log X = X / (20 * Real.log X) / 16 := by
      field_simp; norm_num
    rw [h3]
    linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h
  exact ⟨N₁, fun N p hN => hN₁ N hN p⟩

/-! ## Main theorem -/

/-- **Quantitative form of Erdős problem 42.**  There are absolute constants `c > 0` and `N₀` such
that for every `N ≥ N₀` and every nonempty Sidon set `A ⊆ {1, …, N}` there is a Sidon set
`B ⊆ {1, …, N}` with `(A - A) ∩ (B - B) = {0}` and `|B| ≥ c log N / log log N`.  The sets are sets
of integers, so `A - A` and `B - B` are the usual difference sets. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℤ, A.Nonempty → A ⊆ Finset.Icc 1 (N : ℤ) → IsSidon A →
      ∃ B : Finset ℤ, B ⊆ Finset.Icc 1 (N : ℤ) ∧ IsSidon B ∧ (A - A) ∩ (B - B) = {0} ∧
        c * Real.log N / Real.log (Real.log N) ≤ (B.card : ℝ) := by
  obtain ⟨P₀, hP⟩ := ell_conditions
  obtain ⟨c, hc, N₁, hN₁⟩ := ell_lower
  refine ⟨c, hc, max (max P₀ N₁) 1, fun N hN A hne hAN hA => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNP, hNN⟩, hN1⟩ := hN
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * N) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h4, hl, hlp, h13⟩ := hP p (by omega)
  obtain ⟨hS, hcard, hsmall⟩ := reduce hlt hAN hA
  obtain ⟨C, hC, hCl, hCF⟩ := claim (hne.image _) hS (by rw [hcard]; exact hsmall) h4 hl hlp h13
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hBN, hB, hAB, hcount⟩ := pull_back hlt hne hAN hCne hC hCF
  refine ⟨B, hBN, hB, hAB, (hN₁ N p hNN hlt (by omega)).trans ?_⟩
  have h8 : ell p * N ≤ 8 * B.card * N := by
    rw [← hCl]
    calc C.card * N ≤ p * B.card := hcount
      _ ≤ (2 * (4 * N)) * B.card := Nat.mul_le_mul_right _ hle
      _ = 8 * B.card * N := by ring
  have h9 : ell p ≤ 8 * B.card := Nat.le_of_mul_le_mul_right h8 (by omega)
  have h10 : (ell p : ℝ) ≤ 8 * (B.card : ℝ) := by exact_mod_cast h9
  linarith

end Erdos42
