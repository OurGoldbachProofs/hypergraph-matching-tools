# Hypergraph Matching Tools (`Lean 4.36.0`)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org/)

Hypergraph matching polynomials, zero-free complex polydiscs, Fuss–Catalan / Marchenko–Pastur hypermatching pressure, and Sidorenko-free bipartite subgraph combinatorics formalized in Lean 4 (`v4.36.0`).

超图匹配多项式、无零点复多圆盘、Fuss–Catalan / Marchenko–Pastur 超匹配压强与无 Sidorenko 假设二部子图组合工具集（Lean `v4.36.0` 形式化）。

---

## Verified Lean 4.36.0 Modules / 已验证模块

All modules below depend solely on `import Mathlib`, use zero `open`, zero `sorry`, zero `Float`, and zero custom axioms (`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`), and compile cleanly under `-DwarningAsError=true`.

以下模块均仅依赖 `import Mathlib`，零 `open`、零 `sorry`、零 `Float`、零自定义公理（`#print axioms` 严格包含于 `[propext, Classical.choice, Quot.sound]`），并在 `-DwarningAsError=true` 下零警告通过。

| Module | Theorems | Core Results / 核心结论 |
| --- | --- | --- |
| [`HypergraphTools/BipartiteCommonNeighborhood.lean`](HypergraphTools/BipartiteCommonNeighborhood.lean) | `bipartite_common_neighborhood_marginal`, `bipartite_subgraph_lower_bound` | Exact Radon–Nikodym common-neighborhood marginalization on finite additive groups $`G`$, yielding the Sidorenko-free bipartite subgraph density lower bound $`(2s)^{-s} / (4C)`$ under an $`L^2`$ common-neighborhood bound $`C > 0`$. |
| [`HypergraphTools/MatchingPressureAndPolydisc.lean`](HypergraphTools/MatchingPressureAndPolydisc.lean) | `heilmann_lieb_cell_root_moments`, `marchenko_pastur_pressure_saddle_and_fluctuation`, `gauss_falling_factorial_splitting`, `hypergraph_exponent_margin_gt_deg_sub_one`, `damping_operator_hasDerivAt` | Complete-bipartite Heilmann–Lieb inverse-root moments and variance; Marchenko–Pastur matching pressure saddle $`\xi(z) = z(1/2 - \xi(z))^2`$ and $`z P_0'(z) = \xi(z)`$; Gauss falling-factorial splitting $`(N)_{aj} = a^{aj}\prod_{l<a}((N-l)/a)_j`$; degree margin $`M - 1 < (N - l)/a`$; Rolle damping operator derivative. |
| [`HypergraphTools/HypermatchingAndRankFlag.lean`](HypergraphTools/HypermatchingAndRankFlag.lean) | `rank_flag_abel_summation`, `rank_bin_exponent_le_one_add_inv`, `fixed_arity_simplex_constants_and_marginal`, `triple_hypergraph_cell_root_moments`, `general_r_hypergraph_root_variance`, `cell_scaled_hypermatching_positive_pressure` | Rank-flag Abel summation and per-bin convexity $`2^{(d+1)/p} - d/p \le 1 + 1/p`$; universal fixed-arity simplex constants $`C_r = r^{2r} / (r!)^2`$; 3-uniform and general $`r`$-partite hypermatching root moments and Weierstrass variance bound $`\le k\omega^2`$; greedy cell-scaled hypermatching pressure lower bound $`(c/4)\log(1 + z(c/4)^k)`$. |

### Representative Identities / 代表性恒等式

```math
\mathbb{E}_{z \in G^r,\, w \in G^s} \prod_{j=1}^s \prod_{i \in S_j} g(z_i + w_j) \ge \frac{(2s)^{-s}}{4C},
```

```math
(N)_{aj} = a^{aj} \prod_{l=0}^{a-1} \left(\frac{N - l}{a}\right)_j, \qquad C_r = \frac{r^{2r}}{(r!)^2},
```

```math
\frac{1}{m}\sum_{i=1}^m (\lambda_i - \omega)^2 = \omega^2 (m - 1)\left(1 - \prod_{l=1}^k \left(1 - \frac{1}{n_l}\right)\right) \le k \omega^2.
```

---

## Build & Verification / 本地构建与验证

Pinned toolchain: `leanprover/lean4:v4.36.0` (see [`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml)).

```bash
lake exe cache get
lake build HypergraphTools
```

---

## Community Task Harvesting / 社区任务自动收割

This repository is wired to `OurGoldbachProofs/goldbach-harvest` (`v0.2.3`) via [`harvest.toml`](harvest.toml) and [`.github/workflows/harvest.yml`](.github/workflows/harvest.yml) to automatically import CI-verified community Lean `v4.36.0` modules with task prefix `L-erdos-hypergraph-` (desk `erdos`) into `lean/Harvested/`.
