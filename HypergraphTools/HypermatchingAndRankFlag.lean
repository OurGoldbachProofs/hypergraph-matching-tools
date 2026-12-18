import Mathlib

/-!
# Rank-Flag Combinatorics, Simplex Constants, & General-Arity Hypermatching Pressure

Standalone, `import Mathlib`-only, zero-`open` Lean `v4.36.0` formalization of:
1. `rank_flag_abel_summation` and `rank_bin_exponent_le_one_add_inv`:
   Abel summation `∑_{i=0}^{m-1} (i + 1) (d_i - d_{i+1}) = ∑_{i=0}^{m-1} d_i` (`d_m = 0`) and
   the convexity bound `2^{(d + 1)/p} - d/p ≤ 1 + 1/p` for every `p ≥ 2` and `0 ≤ d ≤ p - 1`;
2. `fixed_arity_simplex_constants_and_marginal`:
   the normalized simplex marginal `∫_0^r (1 - u/r)^{r-1} du = 1` and the universal fixed-arity
   simplex integration constants `C_r = r^{2r} / (r!)^2` for all `r ≥ 1` (with explicit values for
   `r = 2, ..., 6`);
3. `triple_hypergraph_cell_root_moments` and `general_r_hypergraph_root_variance`:
   exact root mean, exact root variance, Weierstrass upper bound `≤ ω^2 ∑_l m / n_l`, and
   `≤ k ω^2` bound for complete `r`-partite (`r = k + 1`) hypermatching polynomials;
4. `cell_scaled_hypermatching_positive_pressure`:
   greedy sequential `⌈m / 2⌉` vertex-exposure lower bound and global cell-scaled hypermatching
   pressure lower bound `(c / 4) log(1 + z (c / 4)^k)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-! ## Part 1: Rank-Flag Abel Summation & Per-Bin Convexity Exponent -/

/-- For any subspace-dimension chain `d : ℕ → ℤ` terminating at `d m = 0`,
`∑_{i=0}^{m-1} (i + 1) (d_i - d_{i+1}) = ∑_{i=0}^{m-1} d_i`. -/
theorem rank_flag_abel_summation
    (d : ℕ → ℤ) :
    ∀ m : ℕ, d m = 0 →
      ∑ i ∈ Finset.range m, ((i : ℤ) + 1) * (d i - d (i + 1)) =
        ∑ i ∈ Finset.range m, d i
  | 0, _ => by simp
  | m + 1, hdm1 => by
      let d' : ℕ → ℤ := fun i => d i - d m
      have hd'm : d' m = 0 := by dsimp [d']; ring
      have hih := rank_flag_abel_summation d' m hd'm
      have hdiff_eq :
          ∑ i ∈ Finset.range m, ((i : ℤ) + 1) * (d' i - d' (i + 1)) =
            ∑ i ∈ Finset.range m, ((i : ℤ) + 1) * (d i - d (i + 1)) := by
        refine Finset.sum_congr rfl (fun i _ => by dsimp [d']; ring)
      have hrhs_eq :
          ∑ i ∈ Finset.range m, d' i =
            (∑ i ∈ Finset.range m, d i) - (m : ℤ) * d m := by
        dsimp [d']
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hdiff_eq, hrhs_eq] at hih
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hdm1]
      linarith

/-- Weighted AM-GM convexity bound `2^x ≤ 1 + x` on `0 ≤ x ≤ 1`. -/
lemma two_rpow_le_one_add
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 : ℝ) ^ x ≤ 1 + x := by
  have hgm :=
    Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 1 - x) (w₂ := x) (p₁ := (1 : ℝ)) (p₂ := (2 : ℝ))
      (by linarith) hx0 (by norm_num) (by norm_num) (by ring)
  rw [Real.one_rpow, one_mul] at hgm
  linarith

/-- For every moment order `p ≥ 2` and subspace rank `0 ≤ d ≤ p - 1`,
`2^{((d + 1) : ℝ) / p} - (d : ℝ) / p ≤ 1 + 1 / p`. -/
theorem rank_bin_exponent_le_one_add_inv
    (p d : ℕ) (hp : 2 ≤ p) (hd : d ≤ p - 1) :
    (2 : ℝ) ^ (((d : ℝ) + 1) / (p : ℝ)) - (d : ℝ) / (p : ℝ) ≤ 1 + 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdp : d + 1 ≤ p := by omega
  have hx0 : 0 ≤ ((d : ℝ) + 1) / (p : ℝ) := by positivity
  have hx1 : ((d : ℝ) + 1) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast hdp
  have hconv := two_rpow_le_one_add (((d : ℝ) + 1) / (p : ℝ)) hx0 hx1
  have hsplit : ((d : ℝ) + 1) / (p : ℝ) - (d : ℝ) / (p : ℝ) = 1 / (p : ℝ) := by
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    field_simp [hpne]
    ring
  linarith

/-! ## Part 2: Universal Fixed-Arity Simplex Constants `C_r = (r^r / r!)^2` -/

lemma interval_integral_sub_pow (m : ℕ) (c : ℝ) :
    (∫ t in (0 : ℝ)..c, (c - t) ^ m) = c ^ (m + 1) / ((m : ℝ) + 1) := by
  let F : ℝ → ℝ := fun t => - ((c - t) ^ (m + 1) / ((m : ℝ) + 1))
  have hderiv : ∀ t : ℝ, HasDerivAt F ((c - t) ^ m) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => c - s) (0 - 1) t :=
      (hasDerivAt_const t c).sub (hasDerivAt_id t)
    have h3 : HasDerivAt F
        (- ((((m + 1 : ℕ) : ℝ) * (c - t) ^ (m + 1 - 1) * (0 - 1)) / ((m : ℝ) + 1))) t :=
      ((h1.pow (m + 1)).div_const ((m : ℝ) + 1)).neg
    convert h3 using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]; ring
  have hint : IntervalIntegrable (fun t : ℝ => (c - t) ^ m) MeasureTheory.volume 0 c :=
    ((continuous_const.sub continuous_id).pow m).intervalIntegrable 0 c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  dsimp [F]; rw [sub_self, sub_zero, zero_pow (Nat.succ_ne_zero m)]; ring

/-- Proves the normalized simplex marginal `∫_0^r (1 - u/r)^{r-1} du = 1` and simplex integration
to `C_r w^r = (r^{2r} / (r!)^2) w^r` for every `r ≥ 1`, plus explicit values for `r = 2..6`. -/
theorem fixed_arity_simplex_constants_and_marginal
    (r : ℕ) (hr : 1 ≤ r) (w : ℝ) :
    let Cr : ℕ → ℝ := fun k => ((k : ℝ) ^ (2 * k)) / ((Nat.factorial k : ℝ) ^ 2)
    (∫ u in (0 : ℝ)..(r : ℝ), (1 - u / (r : ℝ)) ^ (r - 1)) = 1 ∧
    (∫ t in (0 : ℝ)..((r : ℝ) * w),
        ((r : ℝ) ^ r / ((Nat.factorial r : ℝ) * (Nat.factorial (r - 1) : ℝ))) *
          ((r : ℝ) * w - t) ^ (r - 1)) = Cr r * w ^ r ∧
    Cr 2 = 4 ∧ Cr 3 = 81 / 4 ∧ Cr 4 = 1024 / 9 ∧ Cr 5 = 390625 / 576 ∧ Cr 6 = 104976 / 25 := by
  intro Cr
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 : r - 1 + 1 = r := by omega
  have hrR : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hr1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hrew :
        (fun u : ℝ => (1 - u / (r : ℝ)) ^ (r - 1)) =
          fun u : ℝ => (1 / (r : ℝ) ^ (r - 1)) * ((r : ℝ) - u) ^ (r - 1) := by
      ext u
      have hsub : 1 - u / (r : ℝ) = (1 / (r : ℝ)) * ((r : ℝ) - u) := by field_simp [hr_ne]
      rw [hsub, mul_pow, one_div_pow]
    rw [hrew, intervalIntegral.integral_const_mul, interval_integral_sub_pow (r - 1) (r : ℝ),
      hrR, pow_succ (r : ℝ) (r - 1)]
    have hrpow_ne : (r : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hr_ne
    field_simp [hr_ne, hrpow_ne]
  · rw [intervalIntegral.integral_const_mul,
      interval_integral_sub_pow (r - 1) ((r : ℝ) * w), hr1, hrR]
    have hfac : (r : ℝ) * (Nat.factorial (r - 1) : ℝ) = (Nat.factorial r : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : r ≠ 0)
    have hfac1_ne : (Nat.factorial (r - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
    dsimp [Cr]
    rw [← hfac, mul_pow, two_mul, pow_add]
    set A := (r : ℝ) ^ r
    set B := (Nat.factorial (r - 1) : ℝ)
    field_simp [hr_ne, hfac1_ne]
  · dsimp [Cr]; norm_num
  · dsimp [Cr]; norm_num
  · dsimp [Cr]; norm_num
  · dsimp [Cr]; norm_num
  · dsimp [Cr]; norm_num

/-! ## Part 3: 3-Uniform & General-Arity Hypergraph Root Moments and Variance -/

/-- In a complete 3-partite cell with part sizes `m, n₁, n₂` (`m ≥ 1`, `d ≠ 0`), the negative-root
parameters `λ_1, ..., λ_m` of `Z(z) = ∑_{j=0}^m C(m, j) (n₁)_j (n₂)_j (z / d^2)^j` satisfy
`(1/m) ∑ λ_l = n₁ n₂ / d^2` and
`(1/m) ∑ (λ_l - n₁ n₂ / d^2)^2 = (n₁ n₂ / d^2)^2 (m - 1) (1/n₁ + 1/n₂ - 1/(n₁ n₂))`. -/
theorem triple_hypergraph_cell_root_moments
    (m : ℕ) (hm : 1 ≤ m) (n₁ n₂ d : ℝ)
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hd : d ≠ 0)
    (lam : Fin m → ℝ)
    (he1 : ∑ l : Fin m, lam l = (m : ℝ) * n₁ * n₂ / d ^ 2)
    (he2 : (∑ l : Fin m, lam l) ^ 2 - ∑ l : Fin m, (lam l) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * n₁ * (n₁ - 1) * n₂ * (n₂ - 1) / d ^ 4) :
    let μ := n₁ * n₂ / d ^ 2
    let δ := ((m : ℝ) - 1) * (1 / n₁ + 1 / n₂ - 1 / (n₁ * n₂))
    (∑ l : Fin m, lam l) / (m : ℝ) = μ ∧
    (∑ l : Fin m, (lam l) ^ 2) / (m : ℝ) = μ ^ 2 * (1 + δ) ∧
    (∑ l : Fin m, (lam l - μ) ^ 2) / (m : ℝ) = μ ^ 2 * δ := by
  intro μ δ
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum2 :
      ∑ l : Fin m, (lam l) ^ 2 = (m : ℝ) * μ ^ 2 * (1 + δ) := by
    have hsq :
        ∑ l : Fin m, (lam l) ^ 2 =
          (∑ l : Fin m, lam l) ^ 2 -
            (m : ℝ) * ((m : ℝ) - 1) * n₁ * (n₁ - 1) * n₂ * (n₂ - 1) / d ^ 4 := by
      linarith [he2]
    dsimp [μ, δ]
    rw [hsq, he1]
    field_simp [hn₁, hn₂, hd]
    ring
  have hvar :
      ∑ l : Fin m, (lam l - μ) ^ 2 =
        (∑ l : Fin m, (lam l) ^ 2) - 2 * μ * (∑ l : Fin m, lam l) + (m : ℝ) * μ ^ 2 := by
    have hexp :
        (∑ l : Fin m, (lam l - μ) ^ 2) =
          ∑ l : Fin m, ((lam l) ^ 2 - (2 * μ) * lam l + μ ^ 2) := by
      refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [μ]; rw [he1]; field_simp [hmR, hd]
  · rw [hsum2]; field_simp [hmR]
  · rw [hvar, hsum2, he1]; dsimp [μ]; field_simp [hmR, hd]; ring

lemma one_sub_prod_one_sub_le_sum
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1 - a i) ∧ (∏ i ∈ s, (1 - a i)) ≤ 1 ∧
    1 - (∏ i ∈ s, (1 - a i)) ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
      rcases ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => ha1 i (Finset.mem_insert_of_mem hi)) with ⟨hP0, hP1, hPS⟩
      have haj0 : 0 ≤ a j := ha0 j (Finset.mem_insert_self j t)
      have haj1 : a j ≤ 1 := ha1 j (Finset.mem_insert_self j t)
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      refine ⟨mul_nonneg (by linarith) hP0, ?_, ?_⟩
      · calc
          (1 - a j) * (∏ i ∈ t, (1 - a i)) ≤ 1 * 1 :=
            mul_le_mul (by linarith) hP1 hP0 (by norm_num)
          _ = 1 := one_mul 1
      · have hajP : a j * (∏ i ∈ t, (1 - a i)) ≤ a j := by nlinarith only [haj0, hP1]
        linarith

/-- For arbitrary arity `r = k + 1`, minority count `m ≥ 1`, remaining part sizes `n l ≥ 1`, and
cell scale `d ≠ 0`, proves exact root mean `ω`, exact root variance
`ω^2 (m - 1) (1 - ∏_l (1 - 1 / n_l))`, Weierstrass bound `≤ ω^2 ∑_l m / n_l`, and `≤ k ω^2`. -/
theorem general_r_hypergraph_root_variance
    (k m : ℕ) (hm : 1 ≤ m) (n : Fin k → ℝ) (d : ℝ)
    (hn1 : ∀ l : Fin k, 1 ≤ n l) (hd : d ≠ 0) (lam : Fin m → ℝ)
    (he1 : ∑ i : Fin m, lam i = (m : ℝ) * (∏ l : Fin k, n l) / d ^ k)
    (he2 : (∑ i : Fin m, lam i) ^ 2 - ∑ i : Fin m, (lam i) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * (∏ l : Fin k, (n l * (n l - 1))) / d ^ (2 * k)) :
    let ω := (∏ l : Fin k, n l) / d ^ k
    (∑ i : Fin m, lam i) / (m : ℝ) = ω ∧
    (∑ i : Fin m, (lam i - ω) ^ 2) / (m : ℝ) =
      ω ^ 2 * ((m : ℝ) - 1) * (1 - ∏ l : Fin k, (1 - 1 / n l)) ∧
    (∑ i : Fin m, (lam i - ω) ^ 2) / (m : ℝ) ≤ ω ^ 2 * ∑ l : Fin k, (m : ℝ) / n l ∧
    ((∀ l : Fin k, (m : ℝ) ≤ n l) →
      (∑ i : Fin m, (lam i - ω) ^ 2) / (m : ℝ) ≤ (k : ℝ) * ω ^ 2) := by
  intro ω
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_pow_ne : d ^ k ≠ 0 := pow_ne_zero k hd
  have hprod_split :
      (∏ l : Fin k, (n l * (n l - 1))) =
        (∏ l : Fin k, n l) ^ 2 * (∏ l : Fin k, (1 - 1 / n l)) := by
    have hcongr :
        (∏ l : Fin k, (n l * (n l - 1))) = ∏ l : Fin k, ((n l) ^ 2 * (1 - 1 / n l)) := by
      refine Finset.prod_congr rfl (fun l _ => ?_)
      have hnl_ne : n l ≠ 0 := by linarith [hn1 l]
      field_simp [hnl_ne]
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow]
  have hd2k : d ^ (2 * k) = (d ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  have hmean : (∑ i : Fin m, lam i) / (m : ℝ) = ω := by
    dsimp [ω]; rw [he1]; field_simp [hmR, hd_pow_ne]
  have hvar_id :
      (∑ i : Fin m, (lam i - ω) ^ 2) / (m : ℝ) =
        ω ^ 2 * ((m : ℝ) - 1) * (1 - ∏ l : Fin k, (1 - 1 / n l)) := by
    have hexp :
        (∑ i : Fin m, (lam i - ω) ^ 2) =
          (∑ i : Fin m, (lam i) ^ 2) - 2 * ω * (∑ i : Fin m, lam i) + (m : ℝ) * ω ^ 2 := by
      have h1 :
          (∑ i : Fin m, (lam i - ω) ^ 2) =
            ∑ i : Fin m, ((lam i) ^ 2 - (2 * ω) * lam i + ω ^ 2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hsum1 : ∑ i : Fin m, lam i = (m : ℝ) * ω := by
      dsimp [ω]; rw [he1]; field_simp [hd_pow_ne]
    have hrhs2 :
        (m : ℝ) * ((m : ℝ) - 1) * (∏ l : Fin k, (n l * (n l - 1))) / d ^ (2 * k) =
          (m : ℝ) * ((m : ℝ) - 1) * ω ^ 2 * (∏ l : Fin k, (1 - 1 / n l)) := by
      rw [hprod_split, hd2k]; dsimp [ω]
      set Pn := ∏ l : Fin k, n l
      set P1 := ∏ l : Fin k, (1 - 1 / n l)
      set Dk := d ^ k
      field_simp [hd_pow_ne]
    have hsum2 :
        ∑ i : Fin m, (lam i) ^ 2 =
          ((m : ℝ) * ω) ^ 2 -
            (m : ℝ) * ((m : ℝ) - 1) * ω ^ 2 * (∏ l : Fin k, (1 - 1 / n l)) := by
      have he2' := he2
      rw [hsum1, hrhs2] at he2'
      linarith [he2']
    rw [hexp, hsum2, hsum1]
    set P1 := ∏ l : Fin k, (1 - 1 / n l)
    field_simp [hmR]; ring
  have hweier :=
    one_sub_prod_one_sub_le_sum Finset.univ (fun l : Fin k => 1 / n l)
      (fun l _ => by have := hn1 l; positivity)
      (fun l _ => div_le_one_of_le₀ (hn1 l) (by linarith [hn1 l]))
  have hvar_le :
      (∑ i : Fin m, (lam i - ω) ^ 2) / (m : ℝ) ≤ ω ^ 2 * ∑ l : Fin k, (m : ℝ) / n l := by
    rw [hvar_id]
    have h1 :
        ((m : ℝ) - 1) * (1 - ∏ l : Fin k, (1 - 1 / n l)) ≤
          (m : ℝ) * ∑ l : Fin k, (1 / n l) := by
      calc
        ((m : ℝ) - 1) * (1 - ∏ l : Fin k, (1 - 1 / n l)) ≤
            (m : ℝ) * (1 - ∏ l : Fin k, (1 - 1 / n l)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith [hweier.2.1])
        _ ≤ (m : ℝ) * ∑ l : Fin k, (1 / n l) :=
          mul_le_mul_of_nonneg_left hweier.2.2 (by positivity)
    have h2 : (m : ℝ) * ∑ l : Fin k, (1 / n l) = ∑ l : Fin k, (m : ℝ) / n l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [← h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg ω)
  refine ⟨hmean, hvar_id, hvar_le, fun hmn => ?_⟩
  have hsum_le : ∑ l : Fin k, (m : ℝ) / n l ≤ (k : ℝ) := by
    calc
      ∑ l : Fin k, (m : ℝ) / n l ≤ ∑ _l : Fin k, (1 : ℝ) :=
        Finset.sum_le_sum (fun l _ => div_le_one_of_le₀ (hmn l) (by linarith [hn1 l]))
      _ = (k : ℝ) := by simp
  calc
    (∑ i : Fin m, (lam i - ω) ^ 2) / (m : ℝ) ≤ ω ^ 2 * ∑ l : Fin k, (m : ℝ) / n l := hvar_le
    _ ≤ ω ^ 2 * (k : ℝ) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg ω)
    _ = (k : ℝ) * ω ^ 2 := mul_comm _ _

/-! ## Part 4: Greedy Cell-Scaled Hypermatching Pressure Lower Bound -/

lemma finset_prod_le_prod
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hPt : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hga : 0 ≤ g a :=
        le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t))
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hPt hga

/-- Greedy sequential `⌈m / 2⌉` vertex-exposure lower bound in cells with `m / d ≥ c / 2`,
yielding the global cell-scaled hypermatching pressure lower bound
`(c / 4) log(1 + z (c / 4)^k)`. -/
theorem cell_scaled_hypermatching_positive_pressure
    {ι : Type*} (k m : ℕ) (n : Fin k → ℕ) (hmn : ∀ l : Fin k, m ≤ n l)
    (d c z : ℝ) (hd : 0 < d) (hc : 0 < c) (hz : 0 ≤ z) (hmd : c / 2 ≤ (m : ℝ) / d)
    (G : Finset ι) (m_cell : ι → ℕ) (Z_cell : ι → ℝ) (N : ℝ) (hN : 0 < N)
    (hcap : (c / 2) * N ≤ ∑ I ∈ G, (m_cell I : ℝ))
    (hcell : ∀ I ∈ G,
      ((m_cell I : ℝ) / 2) * Real.log (1 + z * (c / 4) ^ k) ≤ Real.log (Z_cell I)) :
    let s := (m + 1) / 2
    let Z_greedy :=
      ∏ j ∈ Finset.range s, (1 + (z / d ^ k) * ∏ l : Fin k, ((n l : ℝ) - (j : ℝ)))
    (m : ℝ) / 2 ≤ (s : ℝ) ∧ (1 + z * (c / 4) ^ k) ^ s ≤ Z_greedy ∧
    ((m : ℝ) / 2) * Real.log (1 + z * (c / 4) ^ k) ≤ Real.log Z_greedy ∧
    (c / 4) * Real.log (1 + z * (c / 4) ^ k) ≤ (∑ I ∈ G, Real.log (Z_cell I)) / N := by
  intro s Z_greedy
  have hms : (m : ℝ) / 2 ≤ (s : ℝ) := by
    have hnat : m ≤ 2 * s := by dsimp [s]; omega
    have hR : (m : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hnat
    linarith
  have hstep :
      ∀ j ∈ Finset.range s,
        1 + z * (c / 4) ^ k ≤ 1 + (z / d ^ k) * ∏ l : Fin k, ((n l : ℝ) - (j : ℝ)) := by
    intro j hj
    have hj_lt : j < s := Finset.mem_range.mp hj
    have hj_nat : 2 * j + 1 ≤ m := by dsimp [s] at hj_lt; omega
    have hfactor : ∀ l : Fin k, c / 4 ≤ ((n l : ℝ) - (j : ℝ)) / d := by
      intro l
      have hnl : m ≤ 2 * (n l - j) := by have := hmn l; omega
      have hsub_nat : ((n l - j : ℕ) : ℝ) = (n l : ℝ) - (j : ℝ) :=
        Nat.cast_sub (by have := hmn l; omega)
      have hnlR : (m : ℝ) / 2 ≤ (n l : ℝ) - (j : ℝ) := by
        have h1 : (m : ℝ) ≤ 2 * ((n l - j : ℕ) : ℝ) := by exact_mod_cast hnl
        linarith [hsub_nat]
      have hdiv := div_le_div_of_nonneg_right hnlR (le_of_lt hd)
      have hmd2 : c / 4 ≤ ((m : ℝ) / 2) / d := by
        have heq : ((m : ℝ) / 2) / d = ((m : ℝ) / d) / 2 := by ring
        linarith
      linarith
    have hprod_le : (c / 4) ^ k ≤ ∏ l : Fin k, (((n l : ℝ) - (j : ℝ)) / d) := by
      have hconst : (c / 4) ^ k = ∏ _l : Fin k, (c / 4) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst]
      exact finset_prod_le_prod Finset.univ _ _ (fun _ _ => by positivity) (fun l _ => hfactor l)
    have hprod_eq :
        (∏ l : Fin k, (((n l : ℝ) - (j : ℝ)) / d)) =
          (∏ l : Fin k, ((n l : ℝ) - (j : ℝ))) / d ^ k := by
      rw [Finset.prod_div_distrib]; simp
    have hmul := mul_le_mul_of_nonneg_left hprod_le hz
    rw [hprod_eq] at hmul
    have hrw :
        z * ((∏ l : Fin k, ((n l : ℝ) - (j : ℝ))) / d ^ k) =
          (z / d ^ k) * ∏ l : Fin k, ((n l : ℝ) - (j : ℝ)) := by ring
    linarith
  have hZ_le : (1 + z * (c / 4) ^ k) ^ s ≤ Z_greedy := by
    dsimp [Z_greedy]
    have hconst : (1 + z * (c / 4) ^ k) ^ s = ∏ _j ∈ Finset.range s, (1 + z * (c / 4) ^ k) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hconst]
    exact finset_prod_le_prod (Finset.range s) _ _ (fun _ _ => by positivity) hstep
  have hlog_nn : 0 ≤ Real.log (1 + z * (c / 4) ^ k) := by
    have hzpow : 0 ≤ z * (c / 4) ^ k := by positivity
    exact Real.log_nonneg (by linarith [hzpow])
  have hlog_greedy : ((m : ℝ) / 2) * Real.log (1 + z * (c / 4) ^ k) ≤ Real.log Z_greedy := by
    have h1 := Real.log_le_log (by positivity) hZ_le
    rw [Real.log_pow] at h1
    linarith [mul_le_mul_of_nonneg_right hms hlog_nn]
  have hglob :
      (c / 4) * Real.log (1 + z * (c / 4) ^ k) ≤ (∑ I ∈ G, Real.log (Z_cell I)) / N := by
    have hsum_le :
        ((∑ I ∈ G, (m_cell I : ℝ)) / 2) * Real.log (1 + z * (c / 4) ^ k) ≤
          ∑ I ∈ G, Real.log (Z_cell I) := by
      calc
        ((∑ I ∈ G, (m_cell I : ℝ)) / 2) * Real.log (1 + z * (c / 4) ^ k) =
            ∑ I ∈ G, (((m_cell I : ℝ) / 2) * Real.log (1 + z * (c / 4) ^ k)) := by
          rw [Finset.sum_div, Finset.sum_mul]
        _ ≤ ∑ I ∈ G, Real.log (Z_cell I) := Finset.sum_le_sum hcell
    have hcap_div : c / 4 ≤ ((∑ I ∈ G, (m_cell I : ℝ)) / 2) / N := by
      have h1 : (c / 4) * N ≤ (∑ I ∈ G, (m_cell I : ℝ)) / 2 := by linarith
      have hN_ne : N ≠ 0 := ne_of_gt hN
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hN)
      have h3 : ((c / 4) * N) / N = c / 4 := by field_simp [hN_ne]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcap_div hlog_nn
    have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hN)
    have hrw :
        (((∑ I ∈ G, (m_cell I : ℝ)) / 2) / N) * Real.log (1 + z * (c / 4) ^ k) =
          (((∑ I ∈ G, (m_cell I : ℝ)) / 2) * Real.log (1 + z * (c / 4) ^ k)) / N := by ring
    linarith
  exact ⟨hms, hZ_le, hlog_greedy, hglob⟩
