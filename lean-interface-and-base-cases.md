# Lean 4 Interface, Structural Lemmas, and Base Cases (`EfxBase.lean`)

## Artifact & Verification Summary

- **File path**: `EfxBase.lean`
The compiler report below concerns the original file. This excerpt omits a separately supplied lemma and the two results that use it.
- **Toolchain**: Lean `4.34.0` (`commit 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`) + Mathlib at `.`
- **Check command**: `lake --dir=. env lean EfxBase.lean`
- **Compiler output**: exit code `0`, empty stdout/stderr (zero errors, zero warnings)
- **Axiom audit** (`#print axioms` on every public theorem): every theorem depends strictly on `[propext, Classical.choice, Quot.sound]` — **zero `sorry`**, **zero custom axioms**.

## Exported Declarations (`namespace DiscoMath`)

### Core Interface

1. **`DiscoMath.util`**
   ```lean
   def util {k : ℕ} (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ) (i j : Fin k) : ℝ :=
     (c j : ℝ) + (if j = a then x i else 0) + (if j = b then y i else 0)
   ```

2. **`DiscoMath.IsEFX`**
   ```lean
   def IsEFX {k : ℕ} (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ) : Prop :=
     ∀ i j : Fin k,
       (0 < c j → util x y a b c i j - 1 ≤ util x y a b c i i) ∧
       (j = a → util x y a b c i j - x i ≤ util x y a b c i i) ∧
       (j = b → util x y a b c i j - y i ≤ util x y a b c i i)
   ```

3. **`DiscoMath.ValidAlloc`**
   ```lean
   def ValidAlloc {k : ℕ} (n : ℕ) (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ) : Prop :=
     (∑ i, c i) = n ∧
     (a = b → (∀ i, x i ≤ 1) ∨ (∀ i, y i ≤ 1)) ∧
     IsEFX x y a b c
   ```

4. **`DiscoMath.validAlloc_iff_target`** (proved by `Iff.rfl` — definitionally identical to the target existential body)
   ```lean
   theorem validAlloc_iff_target {k : ℕ} (n : ℕ) (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ) :
       ValidAlloc n x y a b c ↔
         ((∑ i, c i) = n ∧
          (a = b → (∀ i, x i ≤ 1) ∨ (∀ i, y i ≤ 1)) ∧
          let u := fun i j : Fin k =>
            (c j : ℝ) + (if j = a then x i else 0) + (if j = b then y i else 0)
          ∀ i j : Fin k,
            (0 < c j → u i j - 1 ≤ u i i) ∧
            (j = a → u i j - x i ≤ u i i) ∧
            (j = b → u i j - y i ≤ u i i))
   ```

5. **`DiscoMath.util_nonneg`**
   - Hypotheses: `hx : ∀ i, 0 ≤ x i`, `hy : ∀ i, 0 ≤ y i`
   - Type: `0 ≤ util x y a b c i j`

### Symmetry & Relabeling Invariance

6. **`DiscoMath.util_swap_xy`**
   - Type: `util y x b a c i j = util x y a b c i j`

7. **`DiscoMath.isEFX_swap_xy`**
   - Hypotheses: `h : IsEFX x y a b c`
   - Type: `IsEFX y x b a c`

8. **`DiscoMath.validAlloc_swap_xy`**
   - Hypotheses: `h : ValidAlloc n x y a b c`
   - Type: `ValidAlloc n y x b a c`

9. **`DiscoMath.util_permute`**
   - Type: `util (x ∘ σ) (y ∘ σ) (σ.symm a) (σ.symm b) (c ∘ σ) i j = util x y a b c (σ i) (σ j)`

10. **`DiscoMath.isEFX_permute`**
    - Hypotheses: `σ : Equiv.Perm (Fin k)`, `h : IsEFX x y a b c`
    - Type: `IsEFX (x ∘ σ) (y ∘ σ) (σ.symm a) (σ.symm b) (c ∘ σ)`

11. **`DiscoMath.validAlloc_permute`**
    - Hypotheses: `σ : Equiv.Perm (Fin k)`, `h : ValidAlloc n x y a b c`
    - Type: `ValidAlloc n (x ∘ σ) (y ∘ σ) (σ.symm a) (σ.symm b) (c ∘ σ)`

12. **`DiscoMath.validAlloc_of_permute`**
    - Hypotheses: `σ : Equiv.Perm (Fin k)`, `h : ValidAlloc n (x ∘ σ) (y ∘ σ) a b c`
    - Type: `ValidAlloc n x y (σ a) (σ b) (c ∘ σ.symm)`

### Simplified `IsEFX` Characterizations (`a ≠ b` and `a = b`)

13. **`DiscoMath.isEFX_iff_ne`**
    - Hypotheses: `hab : a ≠ b`
    - Type:
      ```lean
      IsEFX x y a b c ↔
        ∀ i : Fin k,
          (0 < c a → (c a : ℝ) + x i - 1 ≤ util x y a b c i i) ∧
          ((c a : ℝ) ≤ util x y a b c i i) ∧
          (0 < c b → (c b : ℝ) + y i - 1 ≤ util x y a b c i i) ∧
          ((c b : ℝ) ≤ util x y a b c i i) ∧
          (∀ j : Fin k, j ≠ a → j ≠ b → 0 < c j → (c j : ℝ) - 1 ≤ util x y a b c i i)
      ```

14. **`DiscoMath.isEFX_iff_eq`**
    - Hypotheses: none
    - Type:
      ```lean
      IsEFX x y a a c ↔
        ∀ i : Fin k,
          (0 < c a → (c a : ℝ) + x i + y i - 1 ≤ util x y a a c i i) ∧
          ((c a : ℝ) + y i ≤ util x y a a c i i) ∧
          ((c a : ℝ) + x i ≤ util x y a a c i i) ∧
          (∀ j : Fin k, j ≠ a → 0 < c j → (c j : ℝ) - 1 ≤ util x y a a c i i)
      ```

### Explicit Base Cases (`n = 0` and `k = 2`)

15. **`DiscoMath.exists_valid_n_zero`** (**PROVED** for all `k ≥ 2`)
    - Hypotheses: `hk : 2 ≤ k`, `x y : Fin k → ℝ`, `hx : ∀ i, 0 ≤ x i`, `hy : ∀ i, 0 ≤ y i`
    - Type: `∃ (a b : Fin k) (c : Fin k → ℕ), ValidAlloc 0 x y a b c`
    - Construction: `a = ⟨0, _⟩`, `b = ⟨1, _⟩` (`a ≠ b`), `c = fun _ => 0`.

16. **`DiscoMath.exists_valid_k_two`** (**PROVED** for all `n : ℕ`, `x y : Fin 2 → ℝ`)
    - Hypotheses: `n : ℕ`, `x y : Fin 2 → ℝ`, `hx : ∀ i, 0 ≤ x i`, `hy : ∀ i, 0 ≤ y i`
    - Type: `∃ (a b : Fin 2) (c : Fin 2 → ℕ), ValidAlloc n x y a b c`
    - Proof structure:
      - If some player `i` satisfies `1 ≤ x i ∧ 1 ≤ y i`: cut-and-choose by player `i` with `a ≠ b` (choosing `c0` via `Nat.find` so `-1 ≤ (c0 + x i) - ((n - c0) + y i) ≤ 1`, or boundary `0`/`n`).
      - If `∀ i, x i ≤ 1` (or symmetrically `∀ i, y i ≤ 1`): cut-and-choose by player `0` allowing `a = b`, splitting on `y 0 ≤ 1` (parity split) vs `1 < y 0` (either `c = ![0, n]` when `n ≤ y 0`, or minimal `c0` with `n - y 0 ≤ 2 * c0` and a single threshold `δ ≤ 1 + x 0` deciding between `(a = 1, b = 0, c = ![c0, n - c0])` and `(a = 0, b = 0, c = ![c0 - 1, n - c0 + 1])`).
      - Otherwise players have opposite strict preferences (`x 0 ≤ 1 < y 0` and `y 1 ≤ 1 < x 1`, or swapped): give `y` to player `0`, `x` to player `1`, and `c = ![n / 2, n - n / 2]`.

### Reusable Arrival-Step Machinery

18. **`DiscoMath.isEFX_add_one_iff`**
    - Hypotheses: `hx : ∀ i, 0 ≤ x i`, `hy : ∀ i, 0 ≤ y i`, `hefx : IsEFX x y a b c`, `r : Fin k`
    - Type:
      ```lean
      let c' := fun j : Fin k => c j + if j = r then 1 else 0
      IsEFX x y a b c' ↔
        (∀ i : Fin k, i ≠ r → util x y a b c i r ≤ util x y a b c i i) ∧
        (r = a → ∀ i : Fin k, i ≠ r →
          1 ≤ x i + (util x y a b c i i - util x y a b c i r)) ∧
        (r = b → ∀ i : Fin k, i ≠ r →
          1 ≤ y i + (util x y a b c i i - util x y a b c i r))
      ```

19. **`DiscoMath.validAlloc_permute_bundles`**
    - Hypotheses: `hvalid : ValidAlloc m x y a b c`, `p : Equiv.Perm (Fin k)`, `hweak : ∀ i, util x y a b c i i ≤ util x y a b c i (p i)`
    - Type: `ValidAlloc m x y (p.symm a) (p.symm b) (fun j => c (p j))`

## Base cases and independent lemmas (`EfxBase.lean`)

```lean
import Mathlib
open scoped BigOperators

namespace DiscoMath

/-- Person `i`'s valuation of person `j`'s bundle under allocation `(a, b, c)`. -/
def util {k : ℕ} (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ) (i j : Fin k) : ℝ :=
  (c j : ℝ) + (if j = a then x i else 0) + (if j = b then y i else 0)

/-- The exact 3-clause EFX condition from the target statement. -/
def IsEFX {k : ℕ} (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ) : Prop :=
  ∀ i j : Fin k,
    (0 < c j → util x y a b c i j - 1 ≤ util x y a b c i i) ∧
    (j = a → util x y a b c i j - x i ≤ util x y a b c i i) ∧
    (j = b → util x y a b c i j - y i ≤ util x y a b c i i)

/-- The exact feasibility + EFX predicate inside the target existential. -/
def ValidAlloc {k : ℕ} (n : ℕ) (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ) : Prop :=
  (∑ i, c i) = n ∧
  (a = b → (∀ i, x i ≤ 1) ∨ (∀ i, y i ≤ 1)) ∧
  IsEFX x y a b c

/-- Exact equivalence between `ValidAlloc` and the raw target body. -/
theorem validAlloc_iff_target {k : ℕ} (n : ℕ) (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ) :
    ValidAlloc n x y a b c ↔
      ((∑ i, c i) = n ∧
       (a = b → (∀ i, x i ≤ 1) ∨ (∀ i, y i ≤ 1)) ∧
       let u := fun i j : Fin k =>
         (c j : ℝ) + (if j = a then x i else 0) + (if j = b then y i else 0)
       ∀ i j : Fin k,
         (0 < c j → u i j - 1 ≤ u i i) ∧
         (j = a → u i j - x i ≤ u i i) ∧
         (j = b → u i j - y i ≤ u i i)) :=
  Iff.rfl

theorem util_nonneg {k : ℕ} {x y : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (a b : Fin k) (c : Fin k → ℕ) (i j : Fin k) :
    0 ≤ util x y a b c i j := by
  unfold util
  have hc : (0 : ℝ) ≤ (c j : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ if j = a then x i else 0 := by split_ifs <;> [exact hx i; exact le_rfl]
  have h2 : (0 : ℝ) ≤ if j = b then y i else 0 := by split_ifs <;> [exact hy i; exact le_rfl]
  linarith

/-! ### Symmetry in `(x, y)` -/

theorem util_swap_xy {k : ℕ} (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ) (i j : Fin k) :
    util y x b a c i j = util x y a b c i j := by
  unfold util
  ring

theorem isEFX_swap_xy {k : ℕ} {x y : Fin k → ℝ} {a b : Fin k} {c : Fin k → ℕ}
    (h : IsEFX x y a b c) : IsEFX y x b a c := by
  intro i j
  have hij := h i j
  simp only [util_swap_xy]
  exact ⟨hij.1, hij.2.2, hij.2.1⟩

theorem validAlloc_swap_xy {k : ℕ} {n : ℕ} {x y : Fin k → ℝ} {a b : Fin k} {c : Fin k → ℕ}
    (h : ValidAlloc n x y a b c) : ValidAlloc n y x b a c := by
  refine ⟨h.1, ?_, isEFX_swap_xy h.2.2⟩
  intro hba
  exact (h.2.1 hba.symm).symm

/-! ### Permutation / relabeling invariance on `Fin k` -/

theorem util_permute {k : ℕ} (x y : Fin k → ℝ) (a b : Fin k) (c : Fin k → ℕ)
    (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    util (x ∘ σ) (y ∘ σ) (σ.symm a) (σ.symm b) (c ∘ σ) i j = util x y a b c (σ i) (σ j) := by
  unfold util
  simp [Function.comp_apply, Equiv.eq_symm_apply]

theorem isEFX_permute {k : ℕ} {x y : Fin k → ℝ} {a b : Fin k} {c : Fin k → ℕ}
    (σ : Equiv.Perm (Fin k)) (h : IsEFX x y a b c) :
    IsEFX (x ∘ σ) (y ∘ σ) (σ.symm a) (σ.symm b) (c ∘ σ) := by
  intro i j
  have hij := h (σ i) (σ j)
  simp only [util_permute, Function.comp_apply, Equiv.eq_symm_apply]
  exact hij

theorem validAlloc_permute {k : ℕ} {n : ℕ} {x y : Fin k → ℝ} {a b : Fin k} {c : Fin k → ℕ}
    (σ : Equiv.Perm (Fin k)) (h : ValidAlloc n x y a b c) :
    ValidAlloc n (x ∘ σ) (y ∘ σ) (σ.symm a) (σ.symm b) (c ∘ σ) := by
  refine ⟨?_, ?_, isEFX_permute σ h.2.2⟩
  · simpa [Function.comp_apply] using (Equiv.sum_comp σ c).trans h.1
  · intro hab
    have hab' : a = b := σ.symm.injective hab
    rcases h.2.1 hab' with hx | hy
    · exact Or.inl (fun i => hx (σ i))
    · exact Or.inr (fun i => hy (σ i))

/-- Inverse direction of relabeling: transport a valid allocation for `(x ∘ σ, y ∘ σ)` back to `(x, y)`. -/
theorem validAlloc_of_permute {k : ℕ} {n : ℕ} {x y : Fin k → ℝ} {a b : Fin k} {c : Fin k → ℕ}
    (σ : Equiv.Perm (Fin k)) (h : ValidAlloc n (x ∘ σ) (y ∘ σ) a b c) :
    ValidAlloc n x y (σ a) (σ b) (c ∘ σ.symm) := by
  have h' := validAlloc_permute σ.symm h
  have hx : (x ∘ σ) ∘ σ.symm = x := by ext i; simp
  have hy : (y ∘ σ) ∘ σ.symm = y := by ext i; simp
  simpa [hx, hy] using h'

/-! ### Simplified characterizations of `IsEFX` for `a ≠ b` and `a = b` -/

theorem isEFX_iff_ne {k : ℕ} {x y : Fin k → ℝ} {a b : Fin k} {c : Fin k → ℕ}
    (hab : a ≠ b) :
    IsEFX x y a b c ↔
      ∀ i : Fin k,
        (0 < c a → (c a : ℝ) + x i - 1 ≤ util x y a b c i i) ∧
        ((c a : ℝ) ≤ util x y a b c i i) ∧
        (0 < c b → (c b : ℝ) + y i - 1 ≤ util x y a b c i i) ∧
        ((c b : ℝ) ≤ util x y a b c i i) ∧
        (∀ j : Fin k, j ≠ a → j ≠ b → 0 < c j → (c j : ℝ) - 1 ≤ util x y a b c i i) := by
  constructor
  · intro h i
    have ha := h i a
    have hb := h i b
    have hua : util x y a b c i a = (c a : ℝ) + x i := by simp [util, hab]
    have hub : util x y a b c i b = (c b : ℝ) + y i := by simp [util, hab.symm]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hca; have := ha.1 hca; rw [hua] at this; linarith
    · have := ha.2.1 rfl; rw [hua] at this; linarith
    · intro hcb; have := hb.1 hcb; rw [hub] at this; linarith
    · have := hb.2.2 rfl; rw [hub] at this; linarith
    · intro j hja hjb hcj
      have hj := (h i j).1 hcj
      have huj : util x y a b c i j = (c j : ℝ) := by simp [util, hja, hjb]
      rw [huj] at hj
      exact hj
  · intro h i j
    rcases h i with ⟨ha1, ha2, hb1, hb2, ho⟩
    by_cases hja : j = a
    · subst hja
      have hua : util x y j b c i j = (c j : ℝ) + x i := by simp [util, hab]
      refine ⟨?_, ?_, fun h => absurd h hab⟩
      · intro hc; rw [hua]; exact ha1 hc
      · intro _; rw [hua]; linarith
    · by_cases hjb : j = b
      · subst hjb
        have hub : util x y a j c i j = (c j : ℝ) + y i := by simp [util, hab.symm]
        refine ⟨?_, fun h => absurd h hja, ?_⟩
        · intro hc; rw [hub]; exact hb1 hc
        · intro _; rw [hub]; linarith
      · have huj : util x y a b c i j = (c j : ℝ) := by simp [util, hja, hjb]
        refine ⟨?_, fun h => absurd h hja, fun h => absurd h hjb⟩
        · intro hc; rw [huj]; exact ho j hja hjb hc

theorem isEFX_iff_eq {k : ℕ} {x y : Fin k → ℝ} {a : Fin k} {c : Fin k → ℕ} :
    IsEFX x y a a c ↔
      ∀ i : Fin k,
        (0 < c a → (c a : ℝ) + x i + y i - 1 ≤ util x y a a c i i) ∧
        ((c a : ℝ) + y i ≤ util x y a a c i i) ∧
        ((c a : ℝ) + x i ≤ util x y a a c i i) ∧
        (∀ j : Fin k, j ≠ a → 0 < c j → (c j : ℝ) - 1 ≤ util x y a a c i i) := by
  constructor
  · intro h i
    have ha := h i a
    have hua : util x y a a c i a = (c a : ℝ) + x i + y i := by simp [util]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hca; have := ha.1 hca; rw [hua] at this; linarith
    · have := ha.2.1 rfl; rw [hua] at this; linarith
    · have := ha.2.2 rfl; rw [hua] at this; linarith
    · intro j hja hcj
      have hj := (h i j).1 hcj
      have huj : util x y a a c i j = (c j : ℝ) := by simp [util, hja]
      rw [huj] at hj
      exact hj
  · intro h i j
    rcases h i with ⟨ha1, ha2, ha3, ho⟩
    by_cases hja : j = a
    · subst hja
      have hua : util x y j j c i j = (c j : ℝ) + x i + y i := by simp [util]
      refine ⟨?_, ?_, ?_⟩
      · intro hc; rw [hua]; exact ha1 hc
      · intro _; rw [hua]; linarith
      · intro _; rw [hua]; linarith
    · have huj : util x y a a c i j = (c j : ℝ) := by simp [util, hja]
      refine ⟨?_, fun h => absurd h hja, fun h => absurd h hja⟩
      · intro hc; rw [huj]; exact ho j hja hc

/-! ### Explicit Base Case `n = 0` -/

theorem exists_valid_n_zero {k : ℕ} (hk : 2 ≤ k)
    (x y : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∃ (a b : Fin k) (c : Fin k → ℕ), ValidAlloc 0 x y a b c := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  refine ⟨a, b, fun _ => 0, ?_, fun h => absurd h hab, ?_⟩
  · simp
  · rw [isEFX_iff_ne hab]
    intro i
    have hu : 0 ≤ util x y a b (fun _ => 0) i i := util_nonneg hx hy a b (fun _ => 0) i i
    refine ⟨fun h => absurd h (by omega), by simpa using hu,
      fun h => absurd h (by omega), by simpa using hu,
      fun _ _ _ h => absurd h (by omega)⟩

/-! ### Explicit Base Case `k = 2` -/

section BaseCaseK2

/-- Cut-and-choose helper for `k = 2`: if `(a, b, c)` is mutually EFX for player `0`
(whether player `0` receives bundle `0` or bundle `1`), then letting player `1` pick
her preferred bundle yields a `ValidAlloc`. -/
private theorem k2_cut_and_choose {n : ℕ} {x y : Fin 2 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (a b : Fin 2) (c : Fin 2 → ℕ)
    (hsum : (∑ i, c i) = n)
    (hab : a = b → (∀ i, x i ≤ 1) ∨ (∀ i, y i ≤ 1))
    (hefx0_01 :
      (0 < c 1 → util x y a b c 0 1 - 1 ≤ util x y a b c 0 0) ∧
      (1 = a → util x y a b c 0 1 - x 0 ≤ util x y a b c 0 0) ∧
      (1 = b → util x y a b c 0 1 - y 0 ≤ util x y a b c 0 0))
    (hefx0_10 :
      (0 < c 0 → util x y a b c 0 0 - 1 ≤ util x y a b c 0 1) ∧
      (0 = a → util x y a b c 0 0 - x 0 ≤ util x y a b c 0 1) ∧
      (0 = b → util x y a b c 0 0 - y 0 ≤ util x y a b c 0 1)) :
    ∃ (a' b' : Fin 2) (c' : Fin 2 → ℕ), ValidAlloc n x y a' b' c' := by
  have self_ok : ∀ (a' b' : Fin 2) (c' : Fin 2 → ℕ) (i : Fin 2),
      (0 < c' i → util x y a' b' c' i i - 1 ≤ util x y a' b' c' i i) ∧
      (i = a' → util x y a' b' c' i i - x i ≤ util x y a' b' c' i i) ∧
      (i = b' → util x y a' b' c' i i - y i ≤ util x y a' b' c' i i) := by
    intro a' b' c' i
    exact ⟨fun _ => by linarith, fun _ => by linarith [hx i], fun _ => by linarith [hy i]⟩
  by_cases h1 : util x y a b c 1 0 ≤ util x y a b c 1 1
  · refine ⟨a, b, c, hsum, hab, ?_⟩
    unfold IsEFX
    rw [Fin.forall_fin_two]
    constructor
    · rw [Fin.forall_fin_two]
      exact ⟨self_ok a b c 0, hefx0_01⟩
    · rw [Fin.forall_fin_two]
      exact ⟨⟨fun _ => by linarith, fun _ => by linarith [hx 1], fun _ => by linarith [hy 1]⟩,
        self_ok a b c 1⟩
  · push Not at h1
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let a' := σ a
    let b' := σ b
    let c' := c ∘ σ
    have hσ0 : σ 0 = 1 := Equiv.swap_apply_left 0 1
    have hσ1 : σ 1 = 0 := Equiv.swap_apply_right 0 1
    have hσ_inv : ∀ u v : Fin 2, (u = σ v) ↔ (σ u = v) := by
      intro u v
      constructor <;> (intro h; subst h; simp [σ])
    have hutil : ∀ i j : Fin 2, util x y a' b' c' i j = util x y a b c i (σ j) := by
      intro i j
      unfold util
      simp [c', Function.comp_apply, a', b', hσ_inv]
    refine ⟨a', b', c', ?_, ?_, ?_⟩
    · simpa [c', Function.comp_apply] using (Equiv.sum_comp σ c).trans hsum
    · intro h
      exact hab (σ.injective h)
    · unfold IsEFX
      rw [Fin.forall_fin_two]
      constructor
      · rw [Fin.forall_fin_two]
        refine ⟨self_ok a' b' c' 0, ?_⟩
        have ha_eq : ((1 : Fin 2) = a') ↔ ((0 : Fin 2) = a) := by
          simpa [hσ1] using (hσ_inv 1 a)
        have hb_eq : ((1 : Fin 2) = b') ↔ ((0 : Fin 2) = b) := by
          simpa [hσ1] using (hσ_inv 1 b)
        have hc1 : c' 1 = c 0 := by simp [c', Function.comp_apply, hσ1]
        rw [hutil 0 1, hutil 0 0, hσ0, hσ1, hc1, ha_eq, hb_eq]
        exact hefx0_10
      · rw [Fin.forall_fin_two]
        refine ⟨?_, self_ok a' b' c' 1⟩
        rw [hutil 1 0, hutil 1 1, hσ0, hσ1]
        exact ⟨fun _ => by linarith, fun _ => by linarith [hx 1], fun _ => by linarith [hy 1]⟩

/-- When player 0 values both gifts at least 1, player 0 has a mutually EFX 2-partition with `a ≠ b`. -/
private theorem k2_case_both_ge_one (n : ℕ) {x y : Fin 2 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hx0 : 1 ≤ x 0) (hy0 : 1 ≤ y 0) :
    ∃ (a b : Fin 2) (c : Fin 2 → ℕ), ValidAlloc n x y a b c := by
  have hcut : ∃ c0 : ℕ, c0 ≤ n ∧
      (0 < n - c0 → ((n - c0 : ℕ) : ℝ) + y 0 - 1 ≤ (c0 : ℝ) + x 0) ∧
      (((n - c0 : ℕ) : ℝ) ≤ (c0 : ℝ) + x 0) ∧
      (0 < c0 → (c0 : ℝ) + x 0 - 1 ≤ ((n - c0 : ℕ) : ℝ) + y 0) ∧
      ((c0 : ℝ) ≤ ((n - c0 : ℕ) : ℝ) + y 0) := by
    by_cases hlow : -1 ≤ x 0 - y 0 - (n : ℝ)
    · refine ⟨0, Nat.zero_le n, ?_, ?_, fun h => absurd h (by omega), ?_⟩
      · intro _; simp only [Nat.sub_zero, Nat.cast_zero, zero_add]; linarith
      · simp only [Nat.sub_zero, Nat.cast_zero, zero_add]; linarith
      · simp only [Nat.sub_zero, Nat.cast_zero]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · push Not at hlow
      by_cases hhigh : (n : ℝ) + x 0 - y 0 ≤ 1
      · refine ⟨n, le_rfl, fun h => absurd h (by omega), ?_, ?_, ?_⟩
        · simp only [Nat.sub_self, Nat.cast_zero]; linarith [Nat.cast_nonneg (α := ℝ) n]
        · intro _; simp only [Nat.sub_self, Nat.cast_zero, zero_add]; linarith
        · simp only [Nat.sub_self, Nat.cast_zero, zero_add]; linarith
      · push Not at hhigh
        have hex : ∃ m : ℕ, -1 ≤ 2 * (m : ℝ) + x 0 - y 0 - (n : ℝ) :=
          ⟨n, by linarith⟩
        classical
        let c0 := Nat.find hex
        have hc0_spec : -1 ≤ 2 * (c0 : ℝ) + x 0 - y 0 - (n : ℝ) := Nat.find_spec hex
        have hc0_le : c0 ≤ n := Nat.find_min' hex (by linarith)
        have hc0_pos : 0 < c0 := by
          by_contra h0
          have hc00 : c0 = 0 := by omega
          rw [hc00] at hc0_spec
          simp at hc0_spec
          linarith
        have hprev : ¬ (-1 ≤ 2 * ((c0 - 1 : ℕ) : ℝ) + x 0 - y 0 - (n : ℝ)) :=
          Nat.find_min hex (by omega)
        push Not at hprev
        have hcast_prev : ((c0 - 1 : ℕ) : ℝ) = (c0 : ℝ) - 1 := by
          rw [Nat.cast_sub hc0_pos]; simp
        rw [hcast_prev] at hprev
        have hcast_sub : ((n - c0 : ℕ) : ℝ) = (n : ℝ) - (c0 : ℝ) := Nat.cast_sub hc0_le
        refine ⟨c0, hc0_le, ?_, ?_, ?_, ?_⟩
        · intro _; rw [hcast_sub]; linarith
        · rw [hcast_sub]; linarith
        · intro _; rw [hcast_sub]; linarith
        · rw [hcast_sub]; linarith
  rcases hcut with ⟨c0, hc0_le, h1, h2, h3, h4⟩
  let c : Fin 2 → ℕ := ![c0, n - c0]
  have hsum : (∑ i : Fin 2, c i) = n := by
    simp [c, Fin.sum_univ_two]
    omega
  have hu00 : util x y 0 1 c 0 0 = (c0 : ℝ) + x 0 := by simp [util, c]
  have hu01 : util x y 0 1 c 0 1 = ((n - c0 : ℕ) : ℝ) + y 0 := by simp [util, c]
  refine k2_cut_and_choose hx hy 0 1 c hsum (fun h => absurd h (by decide)) ?_ ?_
  · rw [hu00, hu01]
    exact ⟨fun hc => h1 (by simpa [c] using hc), fun h => absurd h (by decide), fun _ => by linarith⟩
  · rw [hu00, hu01]
    exact ⟨fun hc => h3 (by simpa [c] using hc), fun _ => by linarith, fun h => absurd h (by decide)⟩

/-- When `∀ i, x i ≤ 1`, player 0 has a mutually EFX 2-partition (possibly with `a = b`). -/
private theorem k2_case_all_x_le_one (n : ℕ) {x y : Fin 2 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxle : ∀ i, x i ≤ 1) :
    ∃ (a b : Fin 2) (c : Fin 2 → ℕ), ValidAlloc n x y a b c := by
  have hallow : (∀ i, x i ≤ 1) ∨ (∀ i, y i ≤ 1) := Or.inl hxle
  by_cases hy0 : y 0 ≤ 1
  · by_cases heven : n % 2 = 0
    · let c : Fin 2 → ℕ := ![n / 2, n / 2]
      have hsum : (∑ i : Fin 2, c i) = n := by
        simp [c, Fin.sum_univ_two]
        omega
      have hu00 : util x y 0 1 c 0 0 = ((n / 2 : ℕ) : ℝ) + x 0 := by simp [util, c]
      have hu01 : util x y 0 1 c 0 1 = ((n / 2 : ℕ) : ℝ) + y 0 := by simp [util, c]
      refine k2_cut_and_choose hx hy 0 1 c hsum (fun _ => hallow) ?_ ?_
      · rw [hu00, hu01]
        exact ⟨fun _ => by linarith [hx 0, hy0], fun h => absurd h (by decide),
          fun _ => by linarith [hx 0]⟩
      · rw [hu00, hu01]
        exact ⟨fun _ => by linarith [hxle 0, hy 0], fun _ => by linarith [hy 0],
          fun h => absurd h (by decide)⟩
    · let c : Fin 2 → ℕ := ![n / 2, n / 2 + 1]
      have hsum : (∑ i : Fin 2, c i) = n := by
        simp [c, Fin.sum_univ_two]
        omega
      have hu00 : util x y 0 0 c 0 0 = ((n / 2 : ℕ) : ℝ) + x 0 + y 0 := by simp [util, c]
      have hu01 : util x y 0 0 c 0 1 = ((n / 2 : ℕ) : ℝ) + 1 := by simp [util, c]
      refine k2_cut_and_choose hx hy 0 0 c hsum (fun _ => hallow) ?_ ?_
      · rw [hu00, hu01]
        exact ⟨fun _ => by linarith [hx 0, hy 0], fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
      · rw [hu00, hu01]
        exact ⟨fun _ => by linarith [hxle 0, hy0], fun _ => by linarith [hy0],
          fun _ => by linarith [hxle 0]⟩
  · push Not at hy0
    by_cases hny : (n : ℝ) ≤ y 0
    · let c : Fin 2 → ℕ := ![0, n]
      have hsum : (∑ i : Fin 2, c i) = n := by simp [c, Fin.sum_univ_two]
      have hu00 : util x y 1 0 c 0 0 = y 0 := by simp [util, c]
      have hu01 : util x y 1 0 c 0 1 = (n : ℝ) + x 0 := by simp [util, c]
      refine k2_cut_and_choose hx hy 1 0 c hsum (fun _ => hallow) ?_ ?_
      · rw [hu00, hu01]
        exact ⟨fun _ => by linarith [hxle 0], fun _ => by linarith, fun h => absurd h (by decide)⟩
      · rw [hu00, hu01]
        exact ⟨fun hc => by simp [c] at hc, fun h => absurd h (by decide),
          fun _ => by linarith [Nat.cast_nonneg (α := ℝ) n, hx 0]⟩
    · push Not at hny
      have hex : ∃ m : ℕ, (n : ℝ) - y 0 ≤ 2 * (m : ℝ) := ⟨n, by linarith [hy 0]⟩
      classical
      let c0 := Nat.find hex
      have hc0_spec : (n : ℝ) - y 0 ≤ 2 * (c0 : ℝ) := Nat.find_spec hex
      have hc0_le : c0 ≤ n := Nat.find_min' hex (by linarith [hy 0])
      have hc0_pos : 0 < c0 := by
        by_contra h0
        have hc00 : c0 = 0 := by omega
        rw [hc00] at hc0_spec
        simp at hc0_spec
        linarith
      have hprev : ¬ ((n : ℝ) - y 0 ≤ 2 * ((c0 - 1 : ℕ) : ℝ)) := Nat.find_min hex (by omega)
      push Not at hprev
      have hcast_prev : ((c0 - 1 : ℕ) : ℝ) = (c0 : ℝ) - 1 := by
        rw [Nat.cast_sub hc0_pos]; simp
      rw [hcast_prev] at hprev
      have h2c0_le : 2 * c0 ≤ n := by
        have hlt' : ((2 * c0 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hnat : 2 * c0 < n + 1 := Nat.cast_lt.mp hlt'
        omega
      have hcast_sub : ((n - c0 : ℕ) : ℝ) = (n : ℝ) - (c0 : ℝ) := Nat.cast_sub hc0_le
      have hc0_le_sub : (c0 : ℝ) ≤ ((n - c0 : ℕ) : ℝ) := by
        rw [hcast_sub]
        have : (2 * c0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2c0_le
        linarith
      by_cases hdelta : (c0 : ℝ) + y 0 - ((n - c0 : ℕ) : ℝ) ≤ 1 + x 0
      · let c : Fin 2 → ℕ := ![c0, n - c0]
        have hsum : (∑ i : Fin 2, c i) = n := by
          simp [c, Fin.sum_univ_two]; omega
        have hu00 : util x y 1 0 c 0 0 = (c0 : ℝ) + y 0 := by simp [util, c]
        have hu01 : util x y 1 0 c 0 1 = ((n - c0 : ℕ) : ℝ) + x 0 := by simp [util, c]
        refine k2_cut_and_choose hx hy 1 0 c hsum (fun _ => hallow) ?_ ?_
        · rw [hu00, hu01, hcast_sub]
          exact ⟨fun _ => by linarith [hxle 0], fun _ => by linarith, fun h => absurd h (by decide)⟩
        · rw [hu00, hu01]
          exact ⟨fun _ => by linarith, fun h => absurd h (by decide), fun _ => by linarith [hx 0]⟩
      · push Not at hdelta
        let c : Fin 2 → ℕ := ![c0 - 1, n - c0 + 1]
        have hsum : (∑ i : Fin 2, c i) = n := by
          simp [c, Fin.sum_univ_two]; omega
        have hu00 : util x y 0 0 c 0 0 = ((c0 - 1 : ℕ) : ℝ) + x 0 + y 0 := by simp [util, c]
        have hu01 : util x y 0 0 c 0 1 = ((n - c0 : ℕ) : ℝ) + 1 := by simp [util, c]
        refine k2_cut_and_choose hx hy 0 0 c hsum (fun _ => hallow) ?_ ?_
        · rw [hu00, hu01, hcast_prev]
          exact ⟨fun _ => by linarith [hx 0], fun h => absurd h (by decide),
            fun h => absurd h (by decide)⟩
        · rw [hu00, hu01, hcast_prev]
          refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
          · rw [hcast_sub]; linarith [hxle 0]
          · rw [hcast_sub]; linarith
          · linarith [hxle 0]

/-- Direct allocation when player 0 prefers `y` (`x 0 ≤ 1 < y 0`) and player 1 prefers `x`
(`y 1 ≤ 1 < x 1`). -/
private theorem k2_case_opposite (n : ℕ) {x y : Fin 2 → ℝ}
    (hx0 : x 0 ≤ 1) (hy0 : 1 < y 0) (hx1 : 1 < x 1) (hy1 : y 1 ≤ 1) :
    ∃ (a b : Fin 2) (c : Fin 2 → ℕ), ValidAlloc n x y a b c := by
  let c0 : ℕ := n / 2
  let c1 : ℕ := n - n / 2
  let c : Fin 2 → ℕ := ![c0, c1]
  have hc_sum : c0 + c1 = n := by omega
  have hc_le1 : c0 ≤ c1 := by omega
  have hc_le2 : c1 ≤ c0 + 1 := by omega
  have hc_le1R : (c0 : ℝ) ≤ (c1 : ℝ) := by exact_mod_cast hc_le1
  have hc_le2R : (c1 : ℝ) ≤ (c0 : ℝ) + 1 := by exact_mod_cast hc_le2
  have hu00 : util x y 1 0 c 0 0 = (c0 : ℝ) + y 0 := by simp [util, c]
  have hu01 : util x y 1 0 c 0 1 = (c1 : ℝ) + x 0 := by simp [util, c]
  have hu10 : util x y 1 0 c 1 0 = (c0 : ℝ) + y 1 := by simp [util, c]
  have hu11 : util x y 1 0 c 1 1 = (c1 : ℝ) + x 1 := by simp [util, c]
  refine ⟨1, 0, c, ?_, fun h => absurd h (by decide), ?_⟩
  · simp [c, Fin.sum_univ_two, hc_sum]
  · unfold IsEFX
    rw [Fin.forall_fin_two]
    constructor
    · rw [Fin.forall_fin_two]
      refine ⟨⟨fun _ => by linarith, fun h => absurd h (by decide), fun _ => by linarith⟩, ?_⟩
      rw [hu00, hu01]
      exact ⟨fun _ => by linarith, fun _ => by linarith, fun h => absurd h (by decide)⟩
    · rw [Fin.forall_fin_two]
      refine ⟨?_, ⟨fun _ => by linarith, fun _ => by linarith, fun h => absurd h (by decide)⟩⟩
      rw [hu10, hu11]
      exact ⟨fun _ => by linarith, fun h => absurd h (by decide), fun _ => by linarith⟩

end BaseCaseK2

theorem exists_valid_k_two (n : ℕ) (x y : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∃ (a b : Fin 2) (c : Fin 2 → ℕ), ValidAlloc n x y a b c := by
  by_cases h0 : 1 ≤ x 0 ∧ 1 ≤ y 0
  · exact k2_case_both_ge_one n hx hy h0.1 h0.2
  · by_cases h1 : 1 ≤ x 1 ∧ 1 ≤ y 1
    · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hx' : ∀ i, 0 ≤ (x ∘ σ) i := fun i => hx (σ i)
      have hy' : ∀ i, 0 ≤ (y ∘ σ) i := fun i => hy (σ i)
      have h1x : 1 ≤ (x ∘ σ) 0 := by simpa [σ] using h1.1
      have h1y : 1 ≤ (y ∘ σ) 0 := by simpa [σ] using h1.2
      obtain ⟨a, b, c, hvalid⟩ := k2_case_both_ge_one n hx' hy' h1x h1y
      exact ⟨σ a, σ b, c ∘ σ.symm, validAlloc_of_permute σ hvalid⟩
    · by_cases hxall : ∀ i, x i ≤ 1
      · exact k2_case_all_x_le_one n hx hy hxall
      · by_cases hyall : ∀ i, y i ≤ 1
        · obtain ⟨a, b, c, hvalid⟩ := k2_case_all_x_le_one n hy hx hyall
          exact ⟨b, a, c, validAlloc_swap_xy hvalid⟩
        · by_cases hx0 : x 0 ≤ 1
          · have hx1 : 1 < x 1 := by
              by_contra hle; push Not at hle
              exact hxall (Fin.forall_fin_two.mpr ⟨hx0, hle⟩)
            have hy1 : y 1 ≤ 1 := by
              by_contra hgt; push Not at hgt
              exact h1 ⟨hx1.le, hgt.le⟩
            have hy0 : 1 < y 0 := by
              by_contra hle; push Not at hle
              exact hyall (Fin.forall_fin_two.mpr ⟨hle, hy1⟩)
            exact k2_case_opposite n hx0 hy0 hx1 hy1
          · push Not at hx0
            have hy0 : y 0 ≤ 1 := by
              by_contra hgt; push Not at hgt
              exact h0 ⟨hx0.le, hgt.le⟩
            have hy1 : 1 < y 1 := by
              by_contra hle; push Not at hle
              exact hyall (Fin.forall_fin_two.mpr ⟨hy0, hle⟩)
            have hx1 : x 1 ≤ 1 := by
              by_contra hgt; push Not at hgt
              exact h1 ⟨hgt.le, hy1.le⟩
            obtain ⟨a, b, c, hvalid⟩ := k2_case_opposite n hy0 hx0 hy1 hx1
            exact ⟨b, a, c, validAlloc_swap_xy hvalid⟩

/-- Exact threshold for adding one ordinary good to recipient `r` in an existing EFX allocation. -/
theorem isEFX_add_one_iff {k : ℕ} {x y : Fin k → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {a b : Fin k} {c : Fin k → ℕ}
    (hefx : IsEFX x y a b c) (r : Fin k) :
    let c' := fun j : Fin k => c j + if j = r then 1 else 0
    IsEFX x y a b c' ↔
      (∀ i : Fin k, i ≠ r → util x y a b c i r ≤ util x y a b c i i) ∧
      (r = a → ∀ i : Fin k, i ≠ r →
        1 ≤ x i + (util x y a b c i i - util x y a b c i r)) ∧
      (r = b → ∀ i : Fin k, i ≠ r →
        1 ≤ y i + (util x y a b c i i - util x y a b c i r)) := by
  intro c'
  have hu' : ∀ i j : Fin k,
      util x y a b c' i j = util x y a b c i j + (if j = r then 1 else 0) := by
    intro i j
    unfold util
    dsimp only [c']
    split_ifs <;> push_cast <;> ring
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hir
      have hcr : 0 < c' r := by simp [c']
      have h1 := (h i r).1 hcr
      rw [hu' i r, hu' i i, ite_eq_left rfl, ite_eq_right hir] at h1
      linarith
    · intro hra i hir
      have h2 := (h i r).2.1 hra
      rw [hu' i r, hu' i i, ite_eq_left rfl, ite_eq_right hir] at h2
      linarith
    · intro hrb i hir
      have h3 := (h i r).2.2 hrb
      rw [hu' i r, hu' i i, ite_eq_left rfl, ite_eq_right hir] at h3
      linarith
  · rintro ⟨hunenv, hxa, hyb⟩ i j
    rw [hu' i j, hu' i i]
    by_cases hij : i = j
    · subst hij
      exact ⟨fun _ => by linarith, fun _ => by linarith [hx i], fun _ => by linarith [hy i]⟩
    · by_cases hjr : j = r
      · subst hjr
        rw [ite_eq_left rfl, ite_eq_right hij]
        refine ⟨?_, ?_, ?_⟩
        · intro _; linarith [hunenv i hij]
        · intro hra; linarith [hxa hra i hij]
        · intro hrb; linarith [hyb hrb i hij]
      · rw [ite_eq_right hjr]
        have hstep : (0 : ℝ) ≤ if i = r then 1 else 0 := by split_ifs <;> norm_num
        have hcj : 0 < c' j → 0 < c j := by
          dsimp [c']; rw [ite_eq_right hjr]; omega
        have hold := hefx i j
        exact ⟨fun hc => by linarith [hold.1 (hcj hc)],
               fun ha => by linarith [hold.2.1 ha],
               fun hb => by linarith [hold.2.2 hb]⟩

/-- Permuting bundles by `p` (so agent `i` receives old bundle `p i`) preserves `ValidAlloc`
whenever everyone weakly improves. -/
theorem validAlloc_permute_bundles {k : ℕ} {m : ℕ} {x y : Fin k → ℝ}
    {a b : Fin k} {c : Fin k → ℕ}
    (hvalid : ValidAlloc m x y a b c)
    (p : Equiv.Perm (Fin k))
    (hweak : ∀ i : Fin k, util x y a b c i i ≤ util x y a b c i (p i)) :
    ValidAlloc m x y (p.symm a) (p.symm b) (fun j => c (p j)) := by
  have hu : ∀ i j : Fin k,
      util x y (p.symm a) (p.symm b) (fun l => c (p l)) i j = util x y a b c i (p j) := by
    intro i j
    unfold util
    simp [Equiv.eq_symm_apply]
  refine ⟨?_, ?_, ?_⟩
  · simpa using (Equiv.sum_comp p c).trans hvalid.1
  · intro h
    exact hvalid.2.1 (p.symm.injective h)
  · intro i j
    have hold := hvalid.2.2 i (p j)
    simp only [hu, Equiv.eq_symm_apply]
    exact ⟨fun hc => (hold.1 hc).trans (hweak i),
           fun ha => (hold.2.1 ha).trans (hweak i),
           fun hb => (hold.2.2 hb).trans (hweak i)⟩

end DiscoMath

```
