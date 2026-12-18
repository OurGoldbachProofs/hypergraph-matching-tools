import Mathlib

/-!
# Matching Polynomial Root Moments, Pressure Saddle, & Hypergraph Splitting

Standalone, `import Mathlib`-only, zero-`open` Lean `v4.36.0` formalization of:
1. `heilmann_lieb_cell_root_moments`: exact first two moments and unit-centered variance of the
   inverse negative roots of complete-bipartite matching polynomials
   `Z_I(z) = ∑_{j=0}^m C(m, j) (d - m)_j (z / d)^j = ∏_{l=1}^m (1 + z t_l)`;
2. `marchenko_pastur_pressure_saddle_and_fluctuation`: exact saddle equation, derivative
   `z P_0'(z) = ξ(z)`, and fluctuation derivative for the Marchenko–Pastur matching pressure
   `P_0(z) = log((1 + √(1 + 2z))/2) - ξ(z)` on `z > 0`;
3. `gauss_falling_factorial_splitting`, `hypergraph_exponent_margin_gt_deg_sub_one`, and
   `damping_operator_hasDerivAt`: Gauss's falling-factorial multiplication identity
   `(N)_{a j} = a^{a j} ∏_{l < a} ((N - l)/a)_j`, the hypergraph degree margin
   `M - 1 < (N - l) / a`, and the Rolle damping operator identity for `(1 - r d/ds) F(s)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! ## Part 1: Heilmann–Lieb Root Moments & Marchenko–Pastur Pressure Saddle -/

/-- From the first two elementary symmetric coefficients of
`Z_I(z) = ∑_{j=0}^m C(m, j) (d - m)_j (z / d)^j = ∏_{l=1}^m (1 + z t_l)`,
the inverse negative roots satisfy `(1/m) ∑ t_l = 1 - θ`, `(1/m) ∑ t_l^2 = (1 - θ)(1 - 1/d)`,
and `(1/m) ∑ (t_l - 1)^2 = θ - (1 - θ)/d` where `θ = m / d`. -/
theorem heilmann_lieb_cell_root_moments
    (m : ℕ) (hm : 1 ≤ m) (d : ℝ) (hd : d ≠ 0)
    (t : Fin m → ℝ)
    (he1 : ∑ l : Fin m, t l = (m : ℝ) * (d - (m : ℝ)) / d)
    (he2 : (∑ l : Fin m, t l) ^ 2 - ∑ l : Fin m, (t l) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * (d - (m : ℝ)) * (d - (m : ℝ) - 1) / d ^ 2) :
    let θ := (m : ℝ) / d
    (∑ l : Fin m, t l) / (m : ℝ) = 1 - θ ∧
    (∑ l : Fin m, (t l) ^ 2) / (m : ℝ) = (1 - θ) * (1 - 1 / d) ∧
    (∑ l : Fin m, (t l - 1) ^ 2) / (m : ℝ) = θ - (1 - θ) / d := by
  intro θ
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum2 :
      ∑ l : Fin m, (t l) ^ 2 =
        (m : ℝ) * (d - (m : ℝ)) * (d - 1) / d ^ 2 := by
    have hsq :
        ∑ l : Fin m, (t l) ^ 2 =
          (∑ l : Fin m, t l) ^ 2 -
            (m : ℝ) * ((m : ℝ) - 1) * (d - (m : ℝ)) * (d - (m : ℝ) - 1) / d ^ 2 := by
      linarith [he2]
    rw [hsq, he1]
    field_simp [hd]
    ring
  have hvar :
      ∑ l : Fin m, (t l - 1) ^ 2 =
        (∑ l : Fin m, (t l) ^ 2) - 2 * (∑ l : Fin m, t l) + (m : ℝ) := by
    have hexp :
        (∑ l : Fin m, (t l - 1) ^ 2) =
          ∑ l : Fin m, ((t l) ^ 2 - 2 * t l + (1 : ℝ)) := by
      refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [θ]
    rw [he1]
    field_simp [hmR, hd]
  · dsimp [θ]
    rw [hsum2]
    field_simp [hmR, hd]
  · dsimp [θ]
    rw [hvar, hsum2, he1]
    field_simp [hmR, hd]
    ring

/-- For `z > 0`, `ξ(z) = 1/2 - (1 + √(1 + 2z))⁻¹` and
`P_0(z) = log((1 + √(1 + 2z))/2) - ξ(z)` satisfy `0 < ξ(z) < 1/2`, the saddle equation
`ξ(z) = z (1/2 - ξ(z))^2`, `z P_0'(z) = ξ(z)`, and the fluctuation derivative
`ξ'(z) = 1 / (√(1 + 2z) (1 + √(1 + 2z))^2)`. -/
theorem marchenko_pastur_pressure_saddle_and_fluctuation
    (z : ℝ) (hz : 0 < z) :
    let ξ := fun y : ℝ => (1 : ℝ) / 2 - (1 + Real.sqrt (1 + 2 * y))⁻¹
    let P₀ := fun y : ℝ => Real.log ((1 + Real.sqrt (1 + 2 * y)) / 2) - ξ y
    0 < ξ z ∧ ξ z < 1 / 2 ∧
    ξ z = z * (1 / 2 - ξ z) ^ 2 ∧
    HasDerivAt P₀ (ξ z / z) z ∧
    HasDerivAt ξ (1 / (Real.sqrt (1 + 2 * z) * (1 + Real.sqrt (1 + 2 * z)) ^ 2)) z := by
  intro ξ P₀
  set s := Real.sqrt (1 + 2 * z)
  have h12z : 1 < 1 + 2 * z := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_gt1 : 1 < s := by
    dsimp [s]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 2 * z by linarith), hs_pos]
  have hs_sq : s ^ 2 = 1 + 2 * z := Real.sq_sqrt (by linarith)
  have h1s_pos : 0 < 1 + s := by linarith
  have h1s_gt2 : 2 < 1 + s := by linarith
  have hinv_lt : (1 + s)⁻¹ < (1 : ℝ) / 2 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h1s_gt2
  have hinv_pos : 0 < (1 + s)⁻¹ := inv_pos.mpr h1s_pos
  have hξ_pos : 0 < ξ z := by dsimp [ξ, s]; linarith
  have hξ_lt : ξ z < 1 / 2 := by dsimp [ξ, s]; linarith
  have hsaddle : ξ z = z * (1 / 2 - ξ z) ^ 2 := by
    dsimp [ξ]
    change (1 : ℝ) / 2 - (1 + s)⁻¹ = z * (1 / 2 - (1 / 2 - (1 + s)⁻¹)) ^ 2
    have h1sne : 1 + s ≠ 0 := ne_of_gt h1s_pos
    field_simp [h1sne]
    nlinarith [hs_sq]
  have hlin_deriv : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 z := by
    have hmul : HasDerivAt (fun y : ℝ => (2 : ℝ) * y) ((2 : ℝ) * 1) z :=
      (hasDerivAt_id z).const_mul 2
    convert (hasDerivAt_const z (1 : ℝ)).add hmul using 1
    ring
  have hsqrt_deriv : HasDerivAt (fun y : ℝ => Real.sqrt (1 + 2 * y)) (1 / s) z := by
    convert hlin_deriv.sqrt (by linarith) using 1
    dsimp [s]
    have hsne : Real.sqrt (1 + 2 * z) ≠ 0 := ne_of_gt hs_pos
    field_simp [hsne]
  have h1s_deriv : HasDerivAt (fun y : ℝ => 1 + Real.sqrt (1 + 2 * y)) (1 / s) z := by
    convert (hasDerivAt_const z (1 : ℝ)).add hsqrt_deriv using 1
    ring
  have hξ_deriv : HasDerivAt ξ (1 / (s * (1 + s) ^ 2)) z := by
    have hinv_d := h1s_deriv.inv (ne_of_gt h1s_pos)
    convert (hasDerivAt_const z ((1 : ℝ) / 2)).sub hinv_d using 1
    change 1 / (s * (1 + s) ^ 2) = 0 - -(1 / s) / (1 + s) ^ 2
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    have h1sne : 1 + s ≠ 0 := ne_of_gt h1s_pos
    field_simp [hsne, h1sne]
    ring
  have hP_deriv : HasDerivAt P₀ (ξ z / z) z := by
    have hhalf_d :
        HasDerivAt (fun y : ℝ => (1 + Real.sqrt (1 + 2 * y)) / 2) ((1 / s) / 2) z :=
      h1s_deriv.div_const 2
    have hlog_d := hhalf_d.log (ne_of_gt (div_pos h1s_pos (by norm_num)))
    convert hlog_d.sub hξ_deriv using 1
    dsimp [ξ]
    change ((1 : ℝ) / 2 - (1 + s)⁻¹) / z =
      ((1 / s) / 2) / ((1 + s) / 2) - 1 / (s * (1 + s) ^ 2)
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    have h1sne : 1 + s ≠ 0 := ne_of_gt h1s_pos
    have hzne : z ≠ 0 := ne_of_gt hz
    field_simp [hsne, h1sne, hzne]
    nlinarith [hs_sq]
  exact ⟨hξ_pos, hξ_lt, hsaddle, hP_deriv, hξ_deriv⟩

/-! ## Part 2: Hypergraph Falling-Factorial Splitting & Rolle Damping Operator -/

/-- Falling factorial `(x)_j = ∏_{k=0}^{j-1} (x - k)` over `ℝ`. -/
def descPoch (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => descPoch x j * (x - (j : ℝ))

lemma descPoch_add (x : ℝ) (m : ℕ) :
    ∀ k : ℕ, descPoch x (m + k) = descPoch x m * descPoch (x - (m : ℝ)) k
  | 0 => by simp [descPoch]
  | k + 1 => by
      rw [← Nat.add_assoc, descPoch, descPoch_add x m k, descPoch]
      push_cast
      ring

lemma descPoch_eq_prod_range (x : ℝ) :
    ∀ k : ℕ, descPoch x k = ∏ l ∈ Finset.range k, (x - (l : ℝ))
  | 0 => by simp [descPoch]
  | k + 1 => by rw [descPoch, Finset.prod_range_succ, descPoch_eq_prod_range x k]

/-- Gauss's falling-factorial multiplication identity: for every real `N`, multiplicity `a ≥ 1`,
and matching size `j : ℕ`, `(N)_{a j} = a^{a j} * ∏_{l=0}^{a-1} ((N - l) / a)_j`. -/
theorem gauss_falling_factorial_splitting
    (N : ℝ) (a : ℕ) (ha : 1 ≤ a) :
    ∀ j : ℕ,
      descPoch N (a * j) =
        (a : ℝ) ^ (a * j) * ∏ l ∈ Finset.range a, descPoch ((N - (l : ℝ)) / (a : ℝ)) j
  | 0 => by simp [descPoch]
  | j + 1 => by
      have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.mul_succ, descPoch_add N (a * j) a,
        gauss_falling_factorial_splitting N a ha j,
        descPoch_eq_prod_range (N - ((a * j : ℕ) : ℝ)) a]
      have hblock :
          ∏ l ∈ Finset.range a, (N - ((a * j : ℕ) : ℝ) - (l : ℝ)) =
            (a : ℝ) ^ a * ∏ l ∈ Finset.range a, ((N - (l : ℝ)) / (a : ℝ) - (j : ℝ)) := by
        have hrew :
            ∏ l ∈ Finset.range a, (N - ((a * j : ℕ) : ℝ) - (l : ℝ)) =
              ∏ l ∈ Finset.range a, ((a : ℝ) * ((N - (l : ℝ)) / (a : ℝ) - (j : ℝ))) := by
          refine Finset.prod_congr rfl ?_
          intro l _hl
          push_cast
          field_simp [haR]
          ring
        rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hblock]
      have hmerge :
          (∏ l ∈ Finset.range a, descPoch ((N - (l : ℝ)) / (a : ℝ)) j) *
              (∏ l ∈ Finset.range a, ((N - (l : ℝ)) / (a : ℝ) - (j : ℝ))) =
            ∏ l ∈ Finset.range a, descPoch ((N - (l : ℝ)) / (a : ℝ)) (j + 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun _l _hl => rfl)
      calc
        ((a : ℝ) ^ (a * j) * ∏ l ∈ Finset.range a, descPoch ((N - (l : ℝ)) / (a : ℝ)) j) *
            ((a : ℝ) ^ a * ∏ l ∈ Finset.range a, ((N - (l : ℝ)) / (a : ℝ) - (j : ℝ)))
          = ((a : ℝ) ^ (a * j) * (a : ℝ) ^ a) *
              ((∏ l ∈ Finset.range a, descPoch ((N - (l : ℝ)) / (a : ℝ)) j) *
                (∏ l ∈ Finset.range a, ((N - (l : ℝ)) / (a : ℝ) - (j : ℝ)))) := by ring
        _ = (a : ℝ) ^ (a * j + a) *
              ∏ l ∈ Finset.range a, descPoch ((N - (l : ℝ)) / (a : ℝ)) (j + 1) := by
              rw [← pow_add, hmerge]

/-- If the hypermatching degree `M` satisfies `a * M ≤ N` (`1 ≤ a`), then every split index `l < a`
satisfies `M - 1 < (N - l) / a`, ensuring `s^{(N - l)/a - k} → 0` at `s = 0` for all `k < M`. -/
theorem hypergraph_exponent_margin_gt_deg_sub_one
    (N a M l : ℕ) (ha : 1 ≤ a) (hM : a * M ≤ N) (hl : l < a) :
    (M : ℝ) - 1 < ((N : ℝ) - (l : ℝ)) / (a : ℝ) := by
  have hapos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [lt_div_iff₀ hapos]
  have hMR : (a : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM
  have hlR : (l : ℝ) < (a : ℝ) := by exact_mod_cast hl
  nlinarith

/-- The linear differential factor `(1 - r d/ds) F(s) = F(s) - r F'(s)` factors through the Rolle
damping identity `-r exp(s/r) (d/ds)(exp(-s/r) F(s)) = F(s) - r F'(s)` for all `r ≠ 0`. -/
theorem damping_operator_hasDerivAt
    (F : ℝ → ℝ) (F' r s : ℝ) (hr : r ≠ 0)
    (hF : HasDerivAt F F' s) :
    HasDerivAt (fun u : ℝ => Real.exp (-u / r) * F u)
      (-(Real.exp (-s / r) / r) * (F s - r * F')) s := by
  have hlin : HasDerivAt (fun u : ℝ => -u / r) (-1 / r) s := by
    have hneg := (hasDerivAt_id s).neg
    simpa using hneg.div_const r
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u / r)) (Real.exp (-s / r) * (-1 / r)) s :=
    hlin.exp
  have hprod := hexp.mul hF
  convert hprod using 1
  field_simp [hr]
  ring
