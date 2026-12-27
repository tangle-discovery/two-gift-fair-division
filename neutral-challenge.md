# Neutral Adversarial Challenge: EFX₀ with n Identical Goods and Two Special Gifts

## 1. Verdict & Epistemic Status

**Verdict: NO COUNTEREXAMPLE FOUND — the proposition strongly resists breaking across exact complete hyperplane-arrangement exhaustion, large-scale randomized/targeted sweeps, and minimax adversarial optimization.**

We separate strictly what is **proved**, **exhaustively verified**, **empirically tested**, and **unresolved**:

- **Proved rigorously here**:
  1. The target proposition holds for **$n = 0$** (all $k \ge 2$) and more generally whenever **$k \ge 3$ and $n \le k - 2$** (using $a \ne b$, $c_a = c_b = 0$).
  2. For every fixed $(k, n)$, the feasible valuation set $P(a, b, c) \subseteq \mathbb{R}_{\ge 0}^{2k}$ of each allocation $(a, b, c)$ is a **closed convex polyhedron** whose defining linear inequalities **only couple $(x_i, y_i)$ of a single agent $i$** (never linking two different agents' valuations), and outside $\{a, b\}$ any EFX₀ allocation must satisfy $\max_{i \notin \{a,b\}} c_i - \min_{i \notin \{a,b\}} c_i \le 1$. Consequently, covering every open cell tuple of the finite 2D hyperplane arrangement in $\mathbb{R}_{>0}^2$ is a **complete, zero-blind-spot decision procedure** for all $(x, y) \in \mathbb{R}_{\ge 0}^{2k}$ (including all zero-valued and boundary profiles, by closedness of $\bigcup P(a,b,c)$).
  3. **Sharpness of the $a = b$ disjunction (`(∀ i, x i ≤ 1) ∨ (∀ i, y i ≤ 1)`)**:
     - Forcing $a \ne b$ fails not only when all $x_i, y_i < 1$ (e.g. $k=2, n=1$ or $k=3, n=2$ with $x=y=0$), **but also when $\forall i, x_i < 1$ and $y_i$ is arbitrarily large** in the open gap $y_i \in (m - 1 + x_i, m)$ for any integer $m \ge 2$ (e.g. $k=2, n=2$ or $k=3, n=4$ with $x_i = 1/2, y_i = 7/4$). Thus the disjunction $\lor$ cannot be weakened to a conjunction $\land$.
     - Conversely, forcing $a = b$ whenever allowed fails even when $\forall i, x_i \le 1 \land y_i \le 1$ (e.g. $k=3, n=1, x=(1,1,1), y=(0,0,0)$) and at $k=2, n=1, x=(0,0), y=(2,2)$.
  4. **Exact counterexamples** refute seven natural naive allocation rules / reductions (Section 6), all verified in exact `Fraction` arithmetic.
- **Exhaustively verified (zero blind spots over all of $\mathbb{R}_{\ge 0}^{2k}$ via complete cell arrangement with `eps = 0.0` / closedness)**:
  - Domain 1 ($\max x > 1 \land \max y > 1$, $a \ne b$ forced): $k=2$ ($n \le 9$), $k=3$ ($n \le 9$), $k=4$ ($n \le 6$), $k=5$ ($n \le 3$) — **105,532,175** cell-tuples checked, 0 counterexamples.
  - Domain 2 ($\forall i, x_i \le 1$, $y_i \ge 0$, $a = b$ allowed; symmetric to $\forall i, y_i \le 1$): $k=2$ ($n \le 10$), $k=3$ ($n \le 10$), $k=4$ ($n \le 8$), $k=5$ ($n \le 5$) — **563,821** cell-tuples checked, 0 counterexamples.
- **Empirically tested (0 counterexamples)**:
  - **1,523,600** randomized, discrete-grid, targeted adversarial, and large-$n$ instances up to $k = 15$ and $n = 200$.
  - **~6.2 million** minimax violation evaluations via multi-start hill climbing and simulated annealing ($k \in \{2,\dots,7\}$, $n \le 29$), hitting a hard ceiling at $\max V(x,y) = 0.000000$.
- **Unresolved (outside scope of neutral challenge)**: A complete formal proof for arbitrary $(k, n)$ (and its Lean 4 formalization).

---

## 2. Exact Target Statement & Structural Reduction

Exact Lean proposition under challenge:
```lean
∀ k n : ℕ, 2 ≤ k →
  ∀ x y : Fin k → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
  ∃ (a b : Fin k) (c : Fin k → ℕ),
    (∑ i, c i) = n ∧
    (a = b → (∀ i, x i ≤ 1) ∨ (∀ i, y i ≤ 1)) ∧
    let u := fun i j : Fin k =>
      (c j : ℝ) + (if j = a then x i else 0) + (if j = b then y i else 0)
    ∀ i j : Fin k,
      (0 < c j → u i j - 1 ≤ u i i) ∧
      (j = a → u i j - x i ≤ u i i) ∧
      (j = b → u i j - y i ≤ u i i)
```

### Exact Algebraic Characterization of EFX₀ for Fixed `(a, b, c)`

Because `u i i - 1 ≤ u i i`, `u i i - x i ≤ u i i`, and `u i i - y i ≤ u i i` always hold (as `x i, y i ≥ 0`), only pairs $i \ne j$ are non-trivial.

**Case 1: $a \ne b$** (let $r = k - 2$).
- For $i, j \notin \{a, b\}$ ($r \ge 2$): $0 < c_j \implies c_j - 1 \le c_i$. Hence **every** EFX₀ allocation satisfies $\max_{i \notin \{a,b\}} c_i - \min_{i \notin \{a,b\}} c_i \le 1$. Writing $S = n - c_a - c_b = q r + t$ with $0 \le t < r$, all $c_i$ ($i \notin \{a,b\}$) lie in $\{q, q+1\}$ with exactly $t$ agents receiving $q+1$, and $M := \max_{i \notin \{a,b\}} c_i = q + \mathbf{1}_{t>0}$.
- Between $a$ and $b$:
  - $c_b \le c_a + x_a$ (observer $a$ removes gift $b$, even if $y_a = 0$),
  - $c_b > 0 \implies c_b - 1 + y_a \le c_a + x_a$ (observer $a$ removes an ordinary good from $b$),
  - $c_a \le c_b + y_b$ (observer $b$ removes gift $a$, even if $x_b = 0$),
  - $c_a > 0 \implies c_a - 1 + x_b \le c_b + y_b$ (observer $b$ removes an ordinary good from $a$).
- From $a, b$ to $j \notin \{a, b\}$ (when $r \ge 1$):
  - $M > 0 \implies M - 1 \le c_a + x_a$ and $M - 1 \le c_b + y_b$.
- From $i \notin \{a, b\}$ to $a, b$ (when $r \ge 1$):
  - $c_i \ge L_i := \max\!\bigl(c_a,\; c_b,\; \mathbf{1}_{c_a > 0}(c_a - 1 + x_i),\; \mathbf{1}_{c_b > 0}(c_b - 1 + y_i)\bigr)$.
  - An assignment of $\{q, q+1\}$ to the $r$ non-gift agents exists iff $\forall i \notin \{a,b\},\; L_i \le M$ and $\#\{i \notin \{a,b\} : L_i > q\} \le t$.

**Case 2: $a = b$** (allowed iff $(\forall i, x_i \le 1) \lor (\forall i, y_i \le 1)$; let $r = k - 1$).
- Writing $S = n - c_a = q r + t$ ($0 \le t < r$) and $M = q + \mathbf{1}_{t>0}$:
  - $M > 0 \implies M - 1 \le c_a + x_a + y_a$,
  - For each $i \ne a$: $c_i \ge L_i := \max\!\bigl(c_a + x_i,\; c_a + y_i,\; \mathbf{1}_{c_a > 0}(c_a - 1 + x_i + y_i)\bigr)$,
  - Feasible iff $\forall i \ne a,\; L_i \le M$ and $\#\{i \ne a : L_i > q\} \le t$.

### Why Complete Cell Enumeration Has Zero Blind Spots

Inspect every inequality above: **every single constraint involves $(x_i, y_i)$ for only one agent $i$**, with coefficients in $\{-1, 0, 1\}$ and integer right-hand sides bounded in absolute value by $n + 1$:
- For $a \ne b$ (Domain 1: $\max x > 1 \land \max y > 1$): the 2D hyperplane arrangement in $\mathbb{R}_{>0}^2$ consists only of vertical lines $x = 1,\dots,n+1$, horizontal lines $y = 1,\dots,n+1$, and diagonal lines $x - y = -(n+1),\dots,n+1$. (Above $x > n+1$ or $y > n+1$, all single-coordinate bounds are constant, leaving only the $x - y$ strip.)
- For Domain 2 ($\forall i, x_i \le 1$, $y_i \ge 0$, both $a \ne b$ and $a = b$ allowed): the 2D arrangement in $(0,1) \times (0,\infty)$ consists only of $y = 1,\dots,n+1$, $y - x = 0,\dots,n+1$, and $x + y = 1,\dots,n+1$ ($4(n+1) + 2$ open 2D cells).
- Since each $P(a, b, c)$ is **closed** (all EFX₀ inequalities are non-strict $\le$), the finite union $U = \bigcup P(a, b, c)$ is **closed**. Because Domain 1 lies in the closure of its open cell-tuples in $\mathbb{R}_{>0}^{2k}$ and Domain 2 is the closure of $(0,1)^k \times (0,\infty)^k$, checking one interior point of every unordered $k$-multiset of open 2D cells **mathematically decides** the proposition on all of $\mathbb{R}_{\ge 0}^{2k}$ (including all $x_i = 0$, $y_i = 0$, and integer/boundary profiles).

---

## 3. Explicit Analysis of Base Cases (`n = 0`, `k = 2`) and General `k ≥ 3`

### 3.1 Explicit Treatment of `n = 0` (All `k ≥ 2`)
For $n = 0$, $c \equiv 0$ is forced. Choose any distinct $a \ne b \in \mathrm{Fin}\ k$ (possible since $k \ge 2$). Then:
- `∑ i, c i = 0`, and `a = b → ...` holds vacuously since $a \ne b$.
- `0 < c j` is vacuous for all $j$.
- For $j = a$: $u(i, a) - x_i = 0 \le u(i, i)$ (since $x_i, y_i \ge 0$).
- For $j = b$: $u(i, b) - y_i = 0 \le u(i, i)$.

Notice this works **unconditionally** even when $x_i = 0$ or $y_i = 0$, and extends directly to **$k \ge 3$ and $n \le k - 2$**: pick any $a \ne b$, set $c_a = c_b = 0$, and give $1$ ordinary good to $n$ distinct agents in $\mathrm{Fin}\ k \setminus \{a, b\}$ and $0$ to the rest. Then $M \le 1 \implies M - 1 \le 0 \le u(i, i)$, and every gift-removal clause is $0 \le u(i, i)$.

### 3.2 Explicit Treatment of `k = 2` (All `n ≥ 0`)
For $k = 2$ and $n \ge 1$, the two domains behave sharply differently:

1. **Domain 1 ($\max(x_0, x_1) > 1$ and $\max(y_0, y_1) > 1$; $a \ne b$ forced)**:
   For $(a, b) = (0, 1)$ and $c = (c_0, n - c_0)$:
   - $c_0 = 0$ works iff $n \le x_0$ and $n - 1 + y_0 \le x_0$.
   - $c_0 = n$ works iff $n \le y_1$ and $n - 1 + x_1 \le y_1$.
   - $1 \le c_0 \le n - 1$ works iff the integer $c_0$ lies in
     $$\left[\max\!\left(\frac{n - x_0}{2},\; \frac{n - 1 + y_0 - x_0}{2}\right),\; \min\!\left(\frac{n + y_1}{2},\; \frac{n + 1 + y_1 - x_1}{2}\right)\right].$$
   Symmetrically for $(a, b) = (1, 0)$.
   - **Tightness**: Across all open cells of Domain 1 for $n = 1, 2, 3, 4, 5$, the global minimum number of valid allocations is **strictly 1** (out of $2(n+1)$ total allocations); see Section 5.
   - **Why the $x < 1$ gap closes at $x = 1$**: For symmetric $(x, y)$ at $k = 2, n = 2$, $(a=0, b=1, c=(1,1))$ fails iff $y > 1 + x$, while $(a=0, b=1, c=(2,0))$ fails iff $y < \max(2, 1 + x)$. The unsolvable gap $1 + x < y < \max(2, 1 + x)$ is nonempty **if and only if $x < 1$**! More generally, for any integer $m \ge 2$ at $n = m$, $x < 1$ opens the unsolvable gap $m - 1 + x < y < m$ for $a \ne b$, which closes identically at $x = 1$.

2. **Domain 2 (WLOG $x_0, x_1 \le 1$, $y_0, y_1 \ge 0$; $a = b$ allowed)**:
   **Both** $a = b$ and $a \ne b$ are strictly necessary!
   - **$a \ne b$ alone fails**: At $k = 2, n = 1, x = y = (0, 0)$ (all 4 allocations with $a \ne b$ fail) and at $k = 2, n = 2, x = (1/2, 1/2), y = (7/4, 7/4)$ (all 6 allocations with $a \ne b$ fail; only $a = b$ with $c = (0, 2)$ or $(2, 0)$ works).
   - **$a = b$ alone fails**: At $k = 2, n = 1, x = (0, 0), y = (2, 2)$, every $a = b$ allocation fails (for $a = b = 0, c = (0, 1)$, observer $1$ removes `gift_a` worth $0$ from agent $0$: $u(1, 0) - 0 = 2 > 1 = u(1, 1)$; for $c = (1, 0)$, observer $1$ removes an ordinary good: $u(1, 0) - 1 = 2 > 0 = u(1, 1)$). Only $a \ne b$ works: $(0, 1, (1, 0))$ and $(1, 0, (0, 1))$.

### 3.3 General `k ≥ 3` and General `n`
For $k \ge 3$:
- The exact same $x < 1$ obstruction generalizes to $n = m(k - 1)$ with $x_i < 1$ and $y_i \in (m - 1 + x_i, m)$ (e.g. $k = 3, n = 4, x_i = 1/2, y_i = 7/4$, where all 90 allocations with $a \ne b$ fail and only $a = b$ with $c = (0, 2, 2)$ up to permutation works).
- For $n \equiv k - 1 \pmod k$ with all $x_i, y_i < 1$, all $a \ne b$ allocations fail because $|c_a - c_b| < 1 \implies c_a = c_b$ (from EFX₀ removal of gifts $a$ and $b$), forcing $c_a = c_b \le q$ and $M = q + 2 > c_a + x_a + 1$ (e.g. $k=3, n=2$ and $k=3, n=5$).
- In Domain 1 ($\max x > 1 \land \max y > 1$), the core tension for $k \ge 3$ is between:
  - the **zero-gift EFX₀ floor** $c_i \ge \max(c_a, c_b)$ and $c_b - c_a \le x_a$, $c_a - c_b \le y_b$ (no $+1$ slack!),
  - the **ordinary-removal ceiling** $c_a - 1 + x_i \le c_i$ and $c_b - 1 + y_i \le c_i$ (which turns ON discontinuously when $c_a$ or $c_b$ goes from $0$ to $1$),
  - the **between-gift constraints** $c_b - 1 + y_a \le c_a + x_a$ and $c_a - 1 + x_b \le c_b + y_b$,
  - and the **combinatorial capacity** $\#\{i \notin \{a,b\} : L_i > q\} \le t$.

---

## 4. Parameter Space & Computational Verification Summary

The following local scripts were reported but are absent from this distribution (`search1.py`, `adversarial_opt.py`, `exact_cells.py`, `heavy_search.py`, `deep_challenge.py`, `tight_and_naive.py`, `check_structural.py`, `find_gems.py`, `final_verify.py`).

### 4.1 Solver Cross-Check (Exact `Fraction` vs Fast Exact vs Numba)
- `search1.py::cross_check()`: Compared brute-force enumeration over all compositions of $n$ and all $(a, b)$ using exact `fractions.Fraction` against both `fast_solve_exact_frac` (with assertion re-checking every returned solution against the raw Lean definition) and `fast_has_solution_numba` across $k \in \{2, 3, 4\}$, $n \in \{0, \dots, 6\}$, 20 instances each (**420 instances**): **100% exact agreement**.

### 4.2 Complete Zero-Blind-Spot Hyperplane-Arrangement Verification (`exact_cells.py`, `deep_challenge.py`)

| Domain | $k$ | $n$ range | 2D cells (max $n$) | Total cell-tuples checked | Tolerance | Counterexamples |
| :--- | :---: | :---: | :---: | ---: | :---: | :---: |
| Domain 1 ($\max x > 1 \land \max y > 1$, $a \ne b$ forced) | 2 | $0 \dots 9$ | 352 | 165,671 | `0.0` ($n\le 6$), `1e-9` ($n\le 9$) | **0** |
| Domain 1 ($\max x > 1 \land \max y > 1$, $a \ne b$ forced) | 3 | $0 \dots 9$ | 352 | 15,369,508 | `0.0` ($n\le 6$), `1e-9` ($n\le 9$) | **0** |
| Domain 1 ($\max x > 1 \land \max y > 1$, $a \ne b$ forced) | 4 | $0 \dots 6$ | 184 | 72,081,826 | `0.0` (exact) | **0** |
| Domain 1 ($\max x > 1 \land \max y > 1$, $a \ne b$ forced) | 5 | $0 \dots 3$ | 70 | 17,915,170 | `0.0` (exact) | **0** |
| **Domain 1 Subtotal** | | | | **105,532,175** | | **0** |
| Domain 2 ($\forall i, x_i \le 1$, $y_i \ge 0$, $a = b$ allowed) | 2 | $0 \dots 10$ | 46 | 4,741 | `1e-9` | **0** |
| Domain 2 ($\forall i, x_i \le 1$, $y_i \ge 0$, $a = b$ allowed) | 3 | $0 \dots 10$ | 46 | 59,796 | `1e-9` | **0** |
| Domain 2 ($\forall i, x_i \le 1$, $y_i \ge 0$, $a = b$ allowed) | 4 | $0 \dots 8$ | 38 | 253,842 | `1e-9` | **0** |
| Domain 2 ($\forall i, x_i \le 1$, $y_i \ge 0$, $a = b$ allowed) | 5 | $0 \dots 5$ | 26 | 245,442 | `0.0` (exact) | **0** |
| **Domain 2 Subtotal** | | | | **563,821** | | **0** |
| **Grand Total Exact Arrangement Cells** | | | | **106,095,996** | | **0** |

*(Note: In every open cell interior point used, the Euclidean distance to every hyperplane is $\ge 0.1$, so both `eps = 0.0` and `eps = 1e-9` are exact for interior feasibility.)*

### 4.3 Randomized, Grid, Targeted Adversarial & Large-$n$ Sweeps

| Script | $k$ values | $n$ values | Valuations tested | Instances | Counterexamples |
| :--- | :--- | :--- | :--- | ---: | :---: |
| `search1.py` | $2, 3, 4, 5$ | $0\dots 3k+3,\ 5k,\ 5k+1,\ 6k-1$ | 15-point rich discrete grid ($0$ to $50$); uniform $[0,3]$, $[0,n+2]$; sparse zeros + log-uniform; near-$1$; same-agent peak | 700,000 | **0** |
| `heavy_search.py` | $5, 6, 7, 8$ | $0\dots 2k+2,\ 3k\pm 1,\ 3k,\ 5k-1,\ 5k,\ 8k+2$ (up to $66$) | 6 distributions including near-integer $\pm 0.01$, sparse zeros, same-agent peak, $x \le 1$ boundary | 592,000 | **0** |
| `deep_challenge.py` | $2, 3, 4, 5, 6, 8, 10, 12, 15$ | $0\dots 200$ across all critical residues $n \bmod k$ | 8 targeted adversarial families: anti-correlated near-integers, $s$-cluster + dummies, single dominant $1+\varepsilon$, two clusters, $x<1$ gap pushed across $1+\varepsilon$, sparse $1$–$3$ nonzeros, 3-tier hierarchy, exact $x_i=1$ vs $1.0001$ boundary | 207,600 | **0** |
| `tight_and_naive.py` | $3, 4, 5, 6$ | $30, 50, 100$ | Large-$n$ stress test scaled at $n/k$, $[0, n+2]$, $\pm 0.01$ near-integers, dominant agent, $x \le 1$ gap | 24,000 | **0** |
| **Total Random/Targeted** | | | | **1,523,600** | **0** |

### 4.4 Gradient-Free Minimax Optimization of $V(x,y) = \min_{(a,b,c)} \max_{\text{ineq}} (\mathrm{LHS} - \mathrm{RHS})$
- `adversarial_opt.py` (multi-start Gaussian/coordinate hill climbing): $k \in \{2,3,4,5\}$, $n \in [1, 3k+2] \cup \{4k, 4k+1, 5k-1\}$ in Domain 1 (80 restarts $\times$ 600 steps) and Domain 2 (60 restarts $\times$ 500 steps). **Result: $\max V = +0.000000$ across every $(k, n)$** (30.41s).
- `heavy_search.py` (multi-start simulated annealing accepting uphill/downhill escapes from $V = 0$ plateaus): $k \in \{3,4,5,6,7\}$, $n$ up to $29$, both Domain 1 and Domain 2. **Result: $\max V = +0.000000$ across every $(k, n)$** (24.14s).

### 4.5 Mapping the Exact Region Where $a \ne b$ Fails (`heavy_search.py`)
Running `explore_diff_failure_region` (20,000 samples per $(k,n)$) confirmed empirically that every $a \ne b$ failure had $\min(\max x, \max y) < 1$ (max observed across all failures: $0.9991$), with failures occurring **both** at $n \equiv k - 1 \pmod k$ (when $\max x < 1 \land \max y < 1$) **and** at $n = m(k - 1)$ for $m \ge 2$ even when $\max y$ is arbitrarily large (e.g. $k=2, n=5$: $\max y = 4.9999$ while $\max x = 0.9998$; $k=3, n=6$: $\max y = 2.8442$ while $\max x = 0.3710$; $k=4, n=6$: $\max x = 1.9440$ while $\min(\max x,\max y) = 0.5810$).

---

## 5. Hardest / Tightest Surviving Instances (Exact `Fraction` Verified)

Using `min_sols_all_cells_k2_d1` and `min_sols_all_cells_k3_d1` (`final_verify.py`), we computed the **exact global minimum number of valid allocations** over all open cells of Domain 1:

| $n$ | Global min valid allocs ($k=2$, Domain 1) | Global min valid allocs ($k=3$, Domain 1) |
| :---: | :---: | :---: |
| 0 | $2 / 2$ | $6 / 6$ |
| 1 | **$1 / 4$** | $6 / 18$ |
| 2 | **$1 / 6$** | **$2 / 36$** |
| 3 | **$1 / 8$** | **$3 / 60$** |
| 4 | **$1 / 10$** | **$2 / 90$** |
| 5 | **$1 / 12$** | **$2 / 126$** |

Concrete exact-rational tightest surviving instances (all verified via `brute_force_solve_exact`):

1. **Unique solution ($1 / 4$) at $k = 2, n = 1$ (Domain 1)**:
   $x = (0, 3/2)$, $y = (3/4, 2)$.
   **Only valid allocation**: $(a = 0, b = 1, c = (1, 0))$. All other 3 allocations fail (including both allocations of the unique max-weight matching $(1, 0)$).
2. **Unique solution ($1 / 6$) at $k = 2, n = 2$ (Domain 1)**:
   $x = (7/4, 2)$, $y = (1/4, 2)$.
   **Only valid allocation**: $(a = 0, b = 1, c = (1, 1))$, where $u(0,0) = 11/4$, $u(0,1)-1 = 1/4 \le 11/4$, $u(1,1) = 3$, $u(1,0)-1 = 2 \le 3$. Every other $(a,b,c)$ fails.
3. **Unique solution ($1 / 14$) at $k = 2, n = 6$ (Domain 1)**:
   $x = (0, 4)$, $y = (5/4, 9/2)$.
   **Only valid allocation**: $(a = 1, b = 0, c = (3, 3))$, out of all 14 allocations! Even $(a = 0, b = 1)$ fails for all 7 choices of $c$.
4. **Minimal $2 / 36$ surviving instance at $k = 3, n = 2$ (Domain 1, single dominant agent)**:
   $x = (0, 0, 5/2)$, $y = (3/4, 0, 3)$.
   **Only 2 valid allocations**: $(0, 2, (1, 1, 0))$ and $(1, 2, (1, 1, 0))$. Agent $2$ MUST receive her preferred gift $b$ with $c_2 = 0$, while agents $0, 1$ split the 2 ordinary goods $(1, 1)$ and either receives gift $a$.
5. **Minimal $2 / 90$ surviving instance at $k = 3, n = 4$ (Domain 1, forced less-preferred gift!)**:
   $x = (4, 7/4, 5/4)$, $y = (7/2, 1/4, 0)$.
   **Only 2 valid allocations**: $(1, 0, (1, 1, 2))$ and $(2, 0, (1, 2, 1))$. Here agent $0$ strictly prefers gift $a$ ($4 > 7/2$) and uniquely maximizes both $x$ and $y$, **yet agent $0$ is forced to receive her less-preferred gift $b$** with $c_0 = 1$!
6. **Minimal $3 / 240$ surviving instance at $k = 4, n = 3$ (Domain 1)**:
   $x = (3/4, 1/4, 7/4, 1/4)$, $y = (1/4, 3/4, 5/4, 1/4)$.
   **Only 3 valid allocations**: $(2, 0, (1,1,0,1))$, $(2, 1, (1,1,0,1))$, $(2, 3, (1,1,0,1))$.
7. **Sharp phase transition at $x = 1$ ($k = 2, n = 2$)**:
   - $x = (1 - \varepsilon, 1 - \varepsilon)$, $y = (2 - \varepsilon/2, 2 - \varepsilon/2)$ ($\varepsilon > 0$): **0 valid allocations with $a \ne b$**; only $a = b$ works ($c = (0, 2)$ or $(2, 0)$).
   - $x = (1 + \varepsilon, 1 + \varepsilon)$, $y = (2 - \varepsilon/2, 2 - \varepsilon/2)$: $a = b$ is **forbidden**, and $(a=0, b=1, c=(1,1))$ immediately becomes valid because $u(0,1) - 1 = 2 - \varepsilon/2 \le 2 + \varepsilon = u(0,0)$.

---

## 6. Concrete Failed Naive Allocations (Exact `Fraction` Audits)

Every failure below was audited with exact `Fraction` arithmetic directly against the Lean EFX₀ clauses in `final_verify.py`.

### Failure 1 — Naive Equal / Balanced Split of Ordinary Goods First ($\max c - \min c \le 1$)
- **Instance**: $k = 3$, $n = 3$, $x = (3, 3, 3)$, $y = (3, 3, 3)$ ($a \ne b$ forced).
- **Naive allocation**: Balanced ordinary split $c = (1, 1, 1)$ with **any** $a \ne b$, e.g. $(a = 0, b = 1, c = (1, 1, 1))$. (All 6 balanced allocations fail.)
- **Exact violation**: Observer $i = 2$, target $j = 0$, **removed item: one ordinary good** ($c_0 = 1 > 0$).
  $$u(2, 0) - 1 = (1 + 3) - 1 = 3 > 1 = u(2, 2) \quad (\text{excess } = 2).$$
- **Valid allocation**: $(a = 0, b = 1, c = (0, 0, 3))$ (unbalanced ordinary goods; all 6 valid allocations give all 3 ordinary goods to the non-gift agent).

### Failure 2 — Naive Max-Weight Gift Matching $(a, b) \in \arg\max_{a \ne b} (x_a + y_b)$
- **Instance 2a ($k = 2, n = 1$)**: $x = (0, 3/2)$, $y = (3/4, 2)$ ($a \ne b$ forced).
  Unique $\arg\max_{a \ne b}(x_a + y_b)$ is $(a = 1, b = 0)$ with sum $3/2 + 3/4 = 9/4 > 2 = x_0 + y_1$.
  **Every $c$ fails for $(a = 1, b = 0)$**:
  - $c = (0, 1)$: Observer $i = 0$, target $j = 1$, **removed item: gift $a$ (worth $x_0 = 0$)**.
    $$u(0, 1) - x_0 = (1 + 0) - 0 = 1 > \frac{3}{4} = u(0, 0) \quad (\text{excess } = \tfrac{1}{4}).$$
  - $c = (1, 0)$: Observer $i = 1$, target $j = 0$, **removed item: one ordinary good** ($c_0 = 1 > 0$).
    $$u(1, 0) - 1 = (1 + 2) - 1 = 2 > \frac{3}{2} = u(1, 1) \quad (\text{excess } = \tfrac{1}{2}).$$
  - **Unique valid allocation**: $(a = 0, b = 1, c = (1, 0))$.
- **Instance 2b ($k = 3, n = 2$)**: $x = (0, 0, 5/2)$, $y = (3/4, 0, 3)$ ($a \ne b$ forced).
  Unique $\arg\max_{a \ne b}(x_a + y_b)$ is $(a = 2, b = 0)$ with sum $13/4 > 3$. **All 6 choices of $c$ fail**:
  - $c = (0, 0, 2)$: $i = 0, j = 2$, remove **ordinary good**: $1 > 3/4$.
  - $c = (0, 1, 1)$: $i = 0, j = 2$, remove **gift $a$** ($x_0 = 0$): $1 > 3/4$.
  - $c = (0, 2, 0)$: $i = 0, j = 1$, remove **ordinary good**: $1 > 3/4$.
  - $c = (1, 0, 1)$: $i = 1, j = 0$, remove **gift $b$** ($y_1 = 0$): $1 > 0$.
  - $c = (1, 1, 0)$: $i = 2, j = 0$, remove **ordinary good**: $3 > 5/2$.
  - $c = (2, 0, 0)$: $i = 1, j = 0$, remove **ordinary good**: $1 > 0$.
  - **Valid allocations**: $(0, 2, (1, 1, 0))$ and $(1, 2, (1, 1, 0))$.

### Failure 3 — Naive Greedy "Shared Top Agent Gets Preferred Gift" & Truncated Matching $\arg\max(\max(x_a, 1) + \max(y_b, 1))$
- **Instance 3a (refutes shared-max preferred gift; $k = 2, n = 2$)**: $x = (3, 5/2)$, $y = (5/2, 1/2)$ ($a \ne b$ forced).
  Agent $0$ uniquely maximizes both $x$ and $y$ and strictly prefers gift $a$ ($3 > 5/2$). Assigning $(a = 0, b = 1)$ fails for **all 3 choices of $c$**:
  - $c = (0, 2)$: $i = 0, j = 1$, remove **ordinary good**: $u(0,1) - 1 = 7/2 > 3 = u(0,0)$ (excess $1/2$).
  - $c = (1, 1)$: $i = 1, j = 0$, remove **ordinary good**: $u(1,0) - 1 = 5/2 > 3/2 = u(1,1)$ (excess $1$).
  - $c = (2, 0)$: $i = 1, j = 0$, remove **ordinary good**: $u(1,0) - 1 = 7/2 > 1/2 = u(1,1)$ (excess $3$).
  - **Valid allocations**: $(1, 0, (1, 1))$ and $(1, 0, (2, 0))$ (agent $0$ must take her less-preferred gift $b$).
- **Instance 3b (refutes truncated matching $\arg\max(\max(x_a,1)+\max(y_b,1))$; $k = 2, n = 6$)**: $x = (0, 4)$, $y = (5/4, 9/2)$ ($a \ne b$ forced).
  The unique maximizer of $\max(x_a, 1) + \max(y_b, 1)$ is $(a = 0, b = 1)$ with score $1 + 9/2 = 11/2 > 21/4 = 4 + 5/4$. **All 7 choices of $c$ fail for $(0, 1)$**:
  - $c_0 \in \{0, 1, 2, 3\}$: $i = 0, j = 1$, remove **ordinary good**: at $c = (3, 3)$, $u(0,1) - 1 = 13/4 > 3 = u(0,0)$ (excess $1/4$).
  - $c_0 \in \{4, 5, 6\}$: $i = 1, j = 0$, remove **ordinary good**: at $c = (4, 2)$, $u(1,0) - 1 = 7 > 13/2 = u(1,1)$ (excess $1/2$).
  - **Unique valid allocation**: $(1, 0, (3, 3))$.

### Failure 4 — Naive Iterative Arrival Using `beforeArrival` + `insertThreshold`
This directly illustrates the caveat in `commission.md` (*"It does not say that simply handing the next item to that recipient preserves fairness"*):
- **Instance 4a (gifts-first, `beforeArrival` uniquely fails! $k = 2, n = 1$)**: $x = (3/2, 0)$, $y = (2, 3/4)$ ($a \ne b$ forced).
  - At $n = 0$, start with the EFX₀ allocation giving the two gifts to the two agents.
  - `beforeArrival` maximizes total utility $\sum_i w(i, p(i))$: it **uniquely** selects the matching giving gift $a$ to agent $0$ ($3/2$) and gift $b$ to agent $1$ ($3/4$) (total welfare $9/4 > 2$).
  - The **unique** unenvied recipient is $r = 0$ (since $0$ envies $1$: $2 > 3/2$, while $1$ does not envy $0$: $0 \le 3/4$).
  - Handing the arriving ordinary good (value $1$) to $r = 0$ yields $(a = 0, b = 1, c = (1, 0))$.
  - **Exact violation**: Observer $i = 1$, target $j = 0$, **removed item: gift $a$ (worth $x_1 = 0$)**.
    $$u(1, 0) - x_1 = (1 + 0) - 0 = 1 > \frac{3}{4} = u(1, 1) \quad (\text{excess } = \tfrac{1}{4}).$$
    In terms of `insertThreshold`, the new ordinary good ($v = 1$) violates $v \le w(1, \text{gift } a) + (\text{total}(1,1) - \text{total}(1,0)) = 0 + 3/4 = 3/4$.
  - **Unique valid allocation for $n = 1$**: $(a = 1, b = 0, c = (0, 1))$ — requiring a **strictly welfare-suboptimal** permutation of the gifts before arrival!
- **Instance 4b (gifts-first, unenvied recipient tie-break fails; $k = 3, n = 1$)**: $x = (2, 0, 0)$, $y = (3, 0, 0)$.
  After `beforeArrival` at $n = 0$: agent $0$ holds gift $b$ (value $3$), agent $1$ holds gift $a$ (value $0$), agent $2$ holds $\emptyset$ (value $0$). Agent $1$ **is** unenvied ($\text{total}(i, 1) \le \text{total}(i, i)$ for all $i$: $2 \le 3$, $0 \le 0$, $0 \le 0$), yet handing the ordinary good to $r = 1$ yields $(a = 1, b = 0, c = (0, 1, 0))$, which fails for observer $i = 2$, target $j = 1$, **removed item: gift $a$ (worth $x_2 = 0$)**: $u(2, 1) - 0 = 1 > 0 = u(2, 2)$ (excess $1$). One must pick the empty-bundle unenvied recipient $r = 2$: $(1, 0, (0, 0, 1))$.
- **Instance 4c (ordinary-first + unenvied gift arrival)**: $k = 3, n = 3, x = y = (3, 3, 3)$. Starting from the EFX₀ balanced allocation $c = (1, 1, 1)$ (every agent unenvied, utility $1$), handing gift $a$ to unenvied agent $0$ immediately fails `insertThreshold` ($3 > 1 + 0$) and handing gift $b$ to agent $1$ yields $(0, 1, (1, 1, 1))$, which fails for $i = 2, j = 0$, removed **ordinary good** ($3 > 1$).

### Failure 5 — Naive Uniform Layer Shift $c_j \mapsto c_j + 1$ ($n \mapsto n + k$)
- **Instance**: $k = 3$, $x = (2, 2, 2)$, $y = (2, 2, 2)$.
- At $n = 0$, $(a = 0, b = 1, c = (0, 0, 0))$ is EFX₀.
- Shifting $c_j \mapsto c_j + 1$ gives $(a = 0, b = 1, c = (1, 1, 1))$ at $n = 3$, activating the previously vacuous $0 < c_0$ clause.
- **Exact violation**: Observer $i = 2$, target $j = 0$, **removed item: one ordinary good** ($c_0 = 1 > 0$).
  $$u(2, 0) - 1 = (1 + 2) - 1 = 2 > 1 = u(2, 2) \quad (\text{excess } = 1).$$
- **Valid allocation at $n = 3$**: $(a = 0, b = 1, c = (0, 0, 3))$. *(Note: Shifting $c_j \mapsto c_j + 1$ preserves EFX₀ ONLY when the starting allocation already has $c_a > 0$ and $c_b > 0$, or when $x_i, y_i$ satisfy the newly activated $c_a = 1, c_b = 1$ bounds.)*

### Failure 6 — Naive Rule Always Separating the Gifts ($a \ne b$)
- **Instance 6a (zero-valued gifts; $k = 3, n = 2$)**: $x = (0, 0, 0)$, $y = (0, 0, 0)$. **All 36 allocations with $a \ne b$ fail**; e.g. for $a = 0, b = 1$:
  - $c = (0, 0, 2)$: $i = 0, j = 2$, remove **ordinary good**: $1 > 0$.
  - $c = (0, 1, 1)$: $i = 0, j = 1$, remove **gift $b$** ($y_0 = 0$): $1 > 0$.
  - $c = (1, 1, 0)$: $i = 2, j = 0$, remove **gift $a$** ($x_2 = 0$): $1 > 0$.
  - $c = (2, 0, 0)$: $i = 1, j = 0$, remove **ordinary good**: $1 > 0$.
  - **Valid**: $(0, 0, (0, 1, 1))$ (and cyclic permutations).
- **Instance 6b ($x < 1$ with large $y > 1$ gap; $k = 2, n = 2$)**: $x = (1/2, 1/2)$, $y = (7/4, 7/4)$. **All 6 allocations with $a \ne b$ fail**; for $a = 0, b = 1$:
  - $c = (0, 2)$: $i = 0, j = 1$, remove **ordinary good**: $11/4 > 1/2$ (excess $9/4$).
  - $c = (1, 1)$: $i = 0, j = 1$, remove **ordinary good**: $7/4 > 3/2$ (excess $1/4$).
  - $c = (2, 0)$: $i = 1, j = 0$, remove **gift $a$** ($x_1 = 1/2$): $2 > 7/4$ (excess $1/4$).
  - **Valid**: $(0, 0, (0, 2))$ and $(1, 1, (2, 0))$.
- **Instance 6c ($x < 1$ with large $y > 1$ gap; $k = 3, n = 4$)**: $x = (1/2, 1/2, 1/2)$, $y = (7/4, 7/4, 7/4)$. **All 90 allocations with $a \ne b$ fail** (e.g. $(0, 1, (1, 1, 2))$ fails at $i = 0, j = 1$, removed **ordinary good**: $7/4 > 3/2$; $(0, 1, (2, 0, 2))$ fails at $i = 1, j = 0$, removed **gift $a$**: $2 > 7/4$). Only $a = b$ works: $(0, 0, (0, 2, 2))$ (and permutations).

### Failure 7 — Naive Rule Always Bundling the Gifts ($a = b$) Whenever Allowed
- **Instance 7a ($k = 3, n = 1$)**: $x = (1, 1, 1)$, $y = (0, 0, 0)$ ($a = b$ allowed since both $x \le 1$ and $y \le 1$).
  **All 9 allocations with $a = b$ fail**; for $a = b = 0$:
  - $c = (0, 0, 1)$: Observer $i = 1$, target $j = 0$, **removed item: gift $b$ (worth $y_1 = 0$)**: $u(1, 0) - 0 = 1 > 0 = u(1, 1)$ (excess $1$).
  - $c = (1, 0, 0)$: Observer $i = 1$, target $j = 0$, **removed item: one ordinary good**: $u(1, 0) - 1 = 1 > 0 = u(1, 1)$ (excess $1$).
  - **Valid**: $(0, 1, (0, 0, 1))$ (all 6 valid allocations have $a \ne b$).
- **Instance 7b ($k = 2, n = 1$)**: $x = (0, 0)$, $y = (2, 2)$ ($a = b$ allowed since $x \le 1$).
  **All 4 allocations with $a = b$ fail** (for $a = b = 0, c = (0, 1)$: observer $i = 1$, target $j = 0$, removed **gift $a$** worth $0$: $2 > 1$). Only $a \ne b$ works: $(0, 1, (1, 0))$ and $(1, 0, (0, 1))$.

---

## 7. Empirical Structural Observations (Unproved — Leads for Proof Construction)

While trying to break the proposition, two striking empirical invariants survived every test without a single violation (recorded strictly as **unproved observations**):

1. **Distinct global maximizers (`check_structural.py`)**: Across **1,080,000** randomized trials in Domain 1 ($k \in \{2, 3, 4, 5\}$, $n \in \{1,\dots,10\}$), whenever $\arg\max_i x_i$ and $\arg\max_i y_i$ were distinct, setting $(a, b) = (\arg\max x_i, \arg\max y_i)$ had **0 failures** (i.e. always admitted a valid $c$). All Domain-1 gift-selection traps occurred exclusively when the **same** agent $m$ maximized both $x$ and $y$!
2. **$n$-independent gift pair in Domain 1**: Across **210,000** Domain-1 profiles ($k \in \{2, 3, 4\}$ across diverse distributions including zeros, near-$1$, and single-peak), every single profile $(x, y)$ admitted at least one fixed pair $(a, b)$ ($a \ne b$) that worked simultaneously for **every** $n \in \{1, \dots, 12, 15, 20\}$ (0 exceptions found).

---

## 8. Local Verification Scripts

The following search scripts were described but are unavailable.
- `search1.py` — Exact `Fraction` verifier, brute-force enumerator, fast exact solver, Numba solver, 420-instance cross-check, 700,000-instance search.
- `adversarial_opt.py` — Exact minimax violation `min_violation_numba` and multi-start hill climbing over Domains 1 & 2.
- `exact_cells.py` — Complete 2D hyperplane-arrangement cell generator and exhaustive verification for $k = 2, 3, 4$.
- `heavy_search.py` — Large random sweep ($k=5\dots 8$), simulated annealing ($k=3\dots 7$), and mapping of the $a \ne b$ failure region.
- `deep_challenge.py` — Exact `eps = 0.0` cell exhaustion ($k=2\dots 5$), 8 targeted adversarial families ($k$ up to $15$, $n$ up to $200$), and max-weight matching failure tests.
- `tight_and_naive.py`, `check_structural.py`, `find_gems.py`, `final_verify.py` — Large-$n$ stress test ($n = 30, 50, 100$), global minimum solution counts, exact `Fraction` audits of all tightest instances and 7 failed naive allocation rules.
