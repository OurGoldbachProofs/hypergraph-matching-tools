import Mathlib

namespace Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux

private def descPoch (x : ℝ) (k : ℕ) : ℝ :=
  ∏ l ∈ Finset.range k, (x - (l : ℝ))

private lemma descPoch_zero (x : ℝ) : descPoch x 0 = 1 := by
  simp [descPoch]

private lemma descPoch_succ (x : ℝ) (k : ℕ) :
    descPoch x (k + 1) = descPoch x k * (x - (k : ℝ)) := by
  simp [descPoch, Finset.prod_range_succ]

private lemma descPoch_nat_choose (m j : ℕ) (hj : j ≤ m) :
    descPoch (m : ℝ) j / (Nat.factorial j : ℝ) = (Nat.choose m j : ℝ) := by
  have h1 : descPoch (m : ℝ) j = (Nat.descFactorial m j : ℝ) := by
    induction j with
    | zero => simp [descPoch]
    | succ k ih =>
      rw [descPoch_succ, ih (by omega), Nat.descFactorial_succ]
      push_cast
      have hsub : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hsub]
      ring
  rw [h1]
  have hfac_ne : (Nat.factorial j : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hfac_ne]
  have hnat : Nat.descFactorial m j = Nat.choose m j * Nat.factorial j := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  exact_mod_cast hnat

-- Gauss falling factorial splitting: (x)_{a * j} = a^(a * j) * ∏_{q < a} ((x - q) / a)_j
private lemma descPoch_mul_split (x : ℝ) (a j : ℕ) (ha : 1 ≤ a) :
    descPoch x (a * j) =
      ((a : ℝ) ^ a) ^ j * ∏ q ∈ Finset.range a, descPoch ((x - (q : ℝ)) / (a : ℝ)) j := by
  have ha_ne : (a : ℝ) ≠ 0 := by positivity
  induction j with
  | zero =>
    simp [descPoch]
  | succ k ih =>
    have hmul : a * (k + 1) = a * k + a := by ring
    rw [hmul]
    have hsplit : descPoch x (a * k + a) =
        descPoch x (a * k) * ∏ q ∈ Finset.range a, (x - ((a * k + q : ℕ) : ℝ)) := by
      unfold descPoch
      rw [Finset.prod_range_add]
    rw [hsplit, ih]
    have hprod_step :
        (∏ q ∈ Finset.range a, descPoch ((x - (q : ℝ)) / (a : ℝ)) (k + 1)) =
        (∏ q ∈ Finset.range a, descPoch ((x - (q : ℝ)) / (a : ℝ)) k) *
          (∏ q ∈ Finset.range a, ((x - (q : ℝ)) / (a : ℝ) - (k : ℝ))) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q _
      exact descPoch_succ _ k
    rw [hprod_step, pow_succ]
    have hscale :
        (a : ℝ) ^ a * (∏ q ∈ Finset.range a, ((x - (q : ℝ)) / (a : ℝ) - (k : ℝ))) =
          ∏ q ∈ Finset.range a, (x - ((a * k + q : ℕ) : ℝ)) := by
      have hpow : (a : ℝ) ^ a = ∏ _q ∈ Finset.range a, (a : ℝ) := by
        simp
      rw [hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q _
      push_cast
      field_simp [ha_ne]
      ring
    calc ((a : ℝ) ^ a) ^ k * (∏ q ∈ Finset.range a, descPoch ((x - (q : ℝ)) / (a : ℝ)) k) *
          ∏ q ∈ Finset.range a, (x - ((a * k + q : ℕ) : ℝ))
        = ((a : ℝ) ^ a) ^ k * (∏ q ∈ Finset.range a, descPoch ((x - (q : ℝ)) / (a : ℝ)) k) *
            ((a : ℝ) ^ a * ∏ q ∈ Finset.range a, ((x - (q : ℝ)) / (a : ℝ) - (k : ℝ))) := by
          rw [hscale]
      _ = ((a : ℝ) ^ a) ^ k * (a : ℝ) ^ a *
            ((∏ q ∈ Finset.range a, descPoch ((x - (q : ℝ)) / (a : ℝ)) k) *
              ∏ q ∈ Finset.range a, ((x - (q : ℝ)) / (a : ℝ) - (k : ℝ))) := by
          ring

-- Monic polynomial with k strictly increasing positive roots splits as ∏ (X - C r_i)
private lemma monic_eq_prod_of_strictMono_roots (P : Polynomial ℝ) (k : ℕ)
    (hmonic : P.Monic) (hdeg : P.natDegree = k)
    (r : Fin k → ℝ) (hmono : StrictMono r) (hroot : ∀ i : Fin k, P.eval (r i) = 0) :
    P = ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i)) := by
  have hdvd : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      have hne : r i ≠ r j := hmono.injective.ne hij
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (hroot i)
  have hQmonic : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))
  have hQdeg : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (r i))]
    simp
  rcases hdvd with ⟨Q, hQ⟩
  have hPne : P ≠ 0 := hmonic.ne_zero
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hPne hQ
  have hdeg_add : P.natDegree =
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).natDegree + Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul hQmonic.ne_zero hQne]
  have hQdeg0 : Q.natDegree = 0 := by omega
  have hQlc : Q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hQmonic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ1 : Q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg0]
    have : Q.coeff 0 = 1 := by
      rw [← hQdeg0]
      exact hQlc
    rw [this, map_one]
  rw [hQ, hQ1, mul_one]

-- Limit of exp(-s / u) * s^β * P(s) as s → +∞ is 0
private lemma tendsto_damped_zero (u β : ℝ) (hu : 0 < u) (P : Polynomial ℝ) :
    Filter.Tendsto (fun s : ℝ => Real.exp (-s / u) * s ^ β * P.eval s)
      Filter.atTop (nhds 0) := by
  have hstep : ∀ n : ℕ,
      Filter.Tendsto (fun s : ℝ => Real.exp (-s / u) * s ^ (β + (n : ℝ)))
        Filter.atTop (nhds 0) := by
    intro n
    let N : ℕ := Nat.ceil (max (β + (n : ℝ)) 0)
    have hN : β + (n : ℝ) ≤ (N : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    have hdom : Filter.Tendsto (fun s : ℝ => (s / u) ^ N * Real.exp (-(s / u)) * u ^ N)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => t ^ N * Real.exp (-t)) Filter.atTop (nhds 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
      have hdiv : Filter.Tendsto (fun s : ℝ => s / u) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const hu Filter.tendsto_id
      have h2 := h1.comp hdiv
      simpa using h2.mul_const (u ^ N)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
    have hs_pos : 0 < s := by linarith
    have hs_nonneg : 0 ≤ s := le_of_lt hs_pos
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg hs_nonneg _))]
    have hrpow_le : s ^ (β + (n : ℝ)) ≤ s ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs hN
    rw [Real.rpow_natCast] at hrpow_le
    have hpow_eq : (s / u) ^ N * Real.exp (-(s / u)) * u ^ N = Real.exp (-s / u) * s ^ N := by
      rw [div_pow, neg_div]
      have huN : u ^ N ≠ 0 := pow_ne_zero N (ne_of_gt hu)
      field_simp [huN]
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left hrpow_le (le_of_lt (Real.exp_pos _))
  -- Expand P.eval s as sum over range (P.natDegree + 1)
  have hsum : (fun s : ℝ => Real.exp (-s / u) * s ^ β * P.eval s) =ᶠ[Filter.atTop]
      (fun s : ℝ => ∑ n ∈ Finset.range (P.natDegree + 1),
        P.coeff n * (Real.exp (-s / u) * s ^ (β + (n : ℝ)))) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.rpow_add hs, Real.rpow_natCast]
    ring
  rw [Filter.tendsto_congr' hsum]
  have hsum_zero : ∀ s : Finset ℕ,
      Filter.Tendsto (fun s_val : ℝ => ∑ n ∈ s, P.coeff n * (Real.exp (-s_val / u) * s_val ^ (β + (n : ℝ))))
        Filter.atTop (nhds 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | insert a s ha ih =>
      have h1 : Filter.Tendsto (fun s_val : ℝ => P.coeff a * (Real.exp (-s_val / u) * s_val ^ (β + (a : ℝ))))
          Filter.atTop (nhds 0) := by
        simpa using (hstep a).const_mul (P.coeff a)
      have hadd := h1.add ih
      simp only [add_zero] at hadd
      refine hadd.congr (fun s_val => ?_)
      rw [Finset.sum_insert ha]
  exact hsum_zero (Finset.range (P.natDegree + 1))

-- Derivative of h(s) = exp(-s/u) * s^β * P(s) for s > 0
private lemma hasDerivAt_damped (u β s : ℝ) (hu : 0 < u) (hs : 0 < s) (P : Polynomial ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t / u) * t ^ β * P.eval t)
      (-(1 / u) * Real.exp (-s / u) * s ^ (β - 1) *
        (s * P.eval s - u * (β * P.eval s + s * (Polynomial.derivative P).eval s))) s := by
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t / u)) (Real.exp (-s / u) * (-1 / u)) s := by
    have hlin : HasDerivAt (fun t : ℝ => -t / u) (-1 / u) s := by
      have := (hasDerivAt_id s).neg.div_const u
      simpa using this
    exact hlin.exp
  have h2 : HasDerivAt (fun t : ℝ => t ^ β) (β * s ^ (β - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs))
  have h3 : HasDerivAt (fun t : ℝ => P.eval t) ((Polynomial.derivative P).eval s) s :=
    Polynomial.hasDerivAt P s
  have h12 := h1.mul h2
  have h123 := h12.mul h3
  convert h123 using 1
  simp only [Pi.mul_apply]
  have hs_pow : s ^ β = s * s ^ (β - 1) := by
    have : β = 1 + (β - 1) := by ring
    conv_lhs => rw [this]
    rw [Real.rpow_add hs, Real.rpow_one]
  rw [hs_pow]
  field_simp [hu_ne]
  ring

-- One-step polynomial damping operator: D(α, u, k)(P) = X * P - C u * (C (α - k) * P + X * P')
private noncomputable def dampPoly (α u : ℝ) (k : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X * P - Polynomial.C u * (Polynomial.C (α - (k : ℝ)) * P + Polynomial.X * Polynomial.derivative P)

private lemma dampPoly_monic_deg (α u : ℝ) (k : ℕ) (P : Polynomial ℝ)
    (hmonic : P.Monic) (hdeg : P.natDegree = k) :
    (dampPoly α u k P).Monic ∧ (dampPoly α u k P).natDegree = k + 1 := by
  have hA_monic : (Polynomial.X * P).Monic := Polynomial.monic_X.mul hmonic
  have hA_deg : (Polynomial.X * P).natDegree = k + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hmonic.ne_zero, Polynomial.natDegree_X, hdeg]
    omega
  set B : Polynomial ℝ :=
    Polynomial.C u * (Polynomial.C (α - (k : ℝ)) * P + Polynomial.X * Polynomial.derivative P)
  have hB_deg : B.natDegree < (Polynomial.X * P).natDegree := by
    rw [hA_deg]
    have h1 : (Polynomial.C (α - (k : ℝ)) * P).natDegree ≤ k :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hdeg)
    have h2 : (Polynomial.X * Polynomial.derivative P).natDegree ≤ k := by
      by_cases hd0 : Polynomial.derivative P = 0
      · simp [hd0]
      · have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk_eq0 : k = 0 := by omega
          have hPdeg0 : P.natDegree = 0 := hdeg.trans hk_eq0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hPdeg0, Polynomial.derivative_C] at hd0
          exact hd0 rfl
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hd0, Polynomial.natDegree_X]
        have hdle := Polynomial.natDegree_derivative_le P
        rw [hdeg] at hdle
        omega
    have h3 : (Polynomial.C (α - (k : ℝ)) * P + Polynomial.X * Polynomial.derivative P).natDegree ≤ k :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)
    have h4 : B.natDegree ≤ k := le_trans (Polynomial.natDegree_C_mul_le _ _) h3
    omega
  have hsub : dampPoly α u k P = Polynomial.X * P - B := rfl
  rw [hsub]
  constructor
  · exact hA_monic.sub_of_left (Polynomial.degree_lt_degree hB_deg)
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hB_deg, hA_deg]

-- One-step Rolle induction: strictly increasing positive roots increase by 1
private lemma dampPoly_roots (α u : ℝ) (k : ℕ) (P : Polynomial ℝ)
    (hβ : 0 < α - (k : ℝ)) (hu : 0 < u)
    (hmonic : P.Monic) (hdeg : P.natDegree = k)
    (r : Fin k → ℝ) (hpos : ∀ i, 0 < r i) (hmono : StrictMono r)
    (hroot : ∀ i, P.eval (r i) = 0) :
    ∃ r' : Fin (k + 1) → ℝ,
      (∀ i, 0 < r' i) ∧ StrictMono r' ∧ (∀ i, (dampPoly α u k P).eval (r' i) = 0) := by
  let β : ℝ := α - (k : ℝ)
  let h : ℝ → ℝ := fun s => Real.exp (-s / u) * s ^ β * P.eval s
  have hcont : ContinuousOn h (Set.Ici 0) := by
    refine ((Continuous.continuousOn (by fun_prop)).mul ?_).mul P.continuous.continuousOn
    intro s hs
    exact (Real.continuousAt_rpow_const s β (Or.inr (le_of_lt hβ))).continuousWithinAt
  have h0 : h 0 = 0 := by
    simp [h, β, Real.zero_rpow (ne_of_gt hβ)]
  have hderiv_zero_iff : ∀ s : ℝ, 0 < s → deriv h s = 0 → (dampPoly α u k P).eval s = 0 := by
    intro s hs hd0
    have hda := hasDerivAt_damped u β s hu hs P
    rw [hda.deriv] at hd0
    have hfac_ne : -(1 / u) * Real.exp (-s / u) * s ^ (β - 1) ≠ 0 := by
      have h1 : -(1 / u) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (ne_of_gt hu))
      have h2 : Real.exp (-s / u) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have h3 : s ^ (β - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs _)
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    have hval := (mul_eq_zero.mp hd0).resolve_left hfac_ne
    simpa [dampPoly, β] using hval
  have hP_pos_right : ∀ s : ℝ, (∀ i : Fin k, r i < s) → 0 < P.eval s := by
    intro s hs
    have hPeq := monic_eq_prod_of_strictMono_roots P k hmonic hdeg r hmono hroot
    rw [hPeq, Polynomial.eval_prod]
    apply Finset.prod_pos
    intro i _
    have := hs i
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    linarith
  -- Find a root of dampPoly strictly greater than all r i (and > 0)
  have hex_top : ∃ y : ℝ, 0 < y ∧ (∀ i : Fin k, r i < y) ∧ (dampPoly α u k P).eval y = 0 := by
    let a : ℝ := if hk : 0 < k then r ⟨k - 1, by omega⟩ else 0
    have ha_nonneg : 0 ≤ a := by
      dsimp only [a]
      split_ifs with hk
      · exact le_of_lt (hpos _)
      · exact le_rfl
    have ha_ge : ∀ i : Fin k, r i ≤ a := by
      intro i
      have hk : 0 < k := Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ i))
      dsimp only [a]
      rw [dite_eq_left hk]
      exact hmono.monotone (show i ≤ ⟨k - 1, by omega⟩ by simp [Fin.le_def]; omega)
    have ha_zero : h a = 0 := by
      dsimp only [a]
      split_ifs with hk
      · simp [h, hroot]
      · exact h0
    let s₀ : ℝ := a + 1
    have hs₀_pos : 0 < s₀ := by linarith
    have hs₀_gt : ∀ i : Fin k, r i < s₀ := fun i => lt_of_le_of_lt (ha_ge i) (by linarith)
    have hhs₀_pos : 0 < h s₀ := by
      exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hs₀_pos _)) (hP_pos_right s₀ hs₀_gt)
    have htend := tendsto_damped_zero u β hu P
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend (h s₀ / 2) (by linarith)
    let M : ℝ := max (s₀ + 1) M₀
    have hM_gt : s₀ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hM_lt : h M < h s₀ := by
      have := hM₀ M (le_max_right _ _)
      rw [Real.dist_eq, sub_zero] at this
      have habs := lt_of_abs_lt this
      linarith
    have hcomp : IsCompact (Set.Icc a M) := isCompact_Icc
    have hne : (Set.Icc a M).Nonempty := ⟨s₀, by linarith, le_of_lt hM_gt⟩
    have hcont_Icc : ContinuousOn h (Set.Icc a M) :=
      hcont.mono (fun s hs => le_trans ha_nonneg hs.1)
    obtain ⟨y, hy_mem, hy_max⟩ := hcomp.exists_isMaxOn hne hcont_Icc
    have hy_gt_a : a < y := by
      rcases eq_or_lt_of_le hy_mem.1 with rfl | hlt
      · have hle_max : h s₀ ≤ h a := hy_max ⟨by linarith, le_of_lt hM_gt⟩
        linarith
      · exact hlt
    have hy_lt_M : y < M := by
      rcases eq_or_lt_of_le hy_mem.2 with rfl | hlt
      · have hle_max : h s₀ ≤ h M := hy_max ⟨by linarith, le_of_lt hM_gt⟩
        linarith
      · exact hlt
    have hy_pos : 0 < y := lt_of_le_of_lt ha_nonneg hy_gt_a
    have hloc : IsLocalMax h y :=
      hy_max.isLocalMax (Icc_mem_nhds hy_gt_a hy_lt_M)
    have hd0 : deriv h y = 0 := hloc.deriv_eq_zero
    exact ⟨y, hy_pos, fun i => lt_of_le_of_lt (ha_ge i) hy_gt_a, hderiv_zero_iff y hy_pos hd0⟩
  -- For each i : Fin k, find a root in (prev_i, r i) via Rolle's theorem
  have hex_mid : ∀ i : Fin k,
      ∃ y : ℝ, (if hi : i.1 = 0 then 0 else r ⟨i.1 - 1, by omega⟩) < y ∧
        y < r i ∧ (dampPoly α u k P).eval y = 0 := by
    intro i
    let lo : ℝ := if hi : i.1 = 0 then 0 else r ⟨i.1 - 1, by omega⟩
    have hlo_nonneg : 0 ≤ lo := by
      dsimp only [lo]
      split_ifs with hi
      · exact le_rfl
      · exact le_of_lt (hpos _)
    have hlo_lt : lo < r i := by
      dsimp only [lo]
      split_ifs with hi
      · exact hpos i
      · exact hmono (show (⟨i.1 - 1, by omega⟩ : Fin k) < i by simp [Fin.lt_def]; omega)
    have hlo_zero : h lo = 0 := by
      dsimp only [lo]
      split_ifs with hi
      · exact h0
      · simp [h, hroot]
    have hhi_zero : h (r i) = 0 := by
      simp [h, hroot]
    have hcont_Icc : ContinuousOn h (Set.Icc lo (r i)) :=
      hcont.mono (fun s hs => le_trans hlo_nonneg hs.1)
    obtain ⟨y, hy_Ioo, hd0⟩ := exists_deriv_eq_zero hlo_lt hcont_Icc (hlo_zero.trans hhi_zero.symm)
    have hy_pos : 0 < y := lt_of_le_of_lt hlo_nonneg hy_Ioo.1
    exact ⟨y, hy_Ioo.1, hy_Ioo.2, hderiv_zero_iff y hy_pos hd0⟩
  choose y_mid hy_mid_lo hy_mid_hi hy_mid_root using hex_mid
  obtain ⟨y_top, hy_top_pos, hy_top_gt, hy_top_root⟩ := hex_top
  let r' : Fin (k + 1) → ℝ := fun i =>
    if hi : i.1 < k then y_mid ⟨i.1, hi⟩ else y_top
  refine ⟨r', ?_, ?_, ?_⟩
  · intro i
    dsimp only [r']
    split_ifs with hi
    · have hlo := hy_mid_lo ⟨i.1, hi⟩
      by_cases h0i : i.1 = 0
      · rw [show (⟨i.1, hi⟩ : Fin k) = ⟨0, by omega⟩ from Fin.ext h0i]
        have hlo0 := hy_mid_lo ⟨0, by omega⟩
        simp only [↓reduceDIte] at hlo0
        exact hlo0
      · simp only [h0i, ↓reduceDIte] at hlo
        exact lt_trans (hpos _) hlo
    · exact hy_top_pos
  · intro i j hij
    dsimp only [r']
    by_cases hj : j.1 < k
    · have hi : i.1 < k := lt_trans hij hj
      rw [dite_eq_left hi, dite_eq_left hj]
      have h1 : y_mid ⟨i.1, hi⟩ < r ⟨i.1, hi⟩ := hy_mid_hi ⟨i.1, hi⟩
      have h2 : r ⟨i.1, hi⟩ ≤ r ⟨j.1 - 1, by omega⟩ :=
        hmono.monotone (by simp [Fin.le_def]; omega)
      have hj0 : j.1 ≠ 0 := by omega
      have h3 := hy_mid_lo ⟨j.1, hj⟩
      simp only [hj0, ↓reduceDIte] at h3
      exact lt_trans (lt_of_lt_of_le h1 h2) h3
    · have hi : i.1 < k := by omega
      rw [dite_eq_left hi, dite_eq_right hj]
      exact lt_trans (hy_mid_hi ⟨i.1, hi⟩) (hy_top_gt ⟨i.1, hi⟩)
  · intro i
    dsimp only [r']
    split_ifs with hi
    · exact hy_mid_root ⟨i.1, hi⟩
    · exact hy_top_root

-- Algebraic identification of iterated dampPoly with coeff-multiplied polynomial
private lemma iterated_dampPoly_coeff (α : ℝ) (m : ℕ) (u : Fin m → ℝ) :
    ∀ k : ℕ, (hk : k ≤ m) →
      let recP : ℕ → Polynomial ℝ := fun t =>
        Nat.rec 1 (fun j acc =>
          if hj : j < m then dampPoly α (u ⟨j, hj⟩) j acc else acc) t
      recP k =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C (((∏ t ∈ Finset.range k,
            (1 - Polynomial.C (if ht : t < m then u ⟨t, ht⟩ else 0) * Polynomial.X)).coeff j) *
            descPoch α j) * Polynomial.X ^ (k - j) := by
  intro k hk
  induction k with
  | zero =>
    simp [descPoch]
  | succ k ih =>
    have hk_lt : k < m := by omega
    have hk_le : k ≤ m := by omega
    dsimp only at ih ⊢
    rw [dite_eq_left hk_lt, ih hk_le]
    set Qk : Polynomial ℝ :=
      ∏ t ∈ Finset.range k, (1 - Polynomial.C (if ht : t < m then u ⟨t, ht⟩ else 0) * Polynomial.X)
    set uk : ℝ := u ⟨k, hk_lt⟩
    have hQsucc :
        (∏ t ∈ Finset.range (k + 1),
          (1 - Polynomial.C (if ht : t < m then u ⟨t, ht⟩ else 0) * Polynomial.X)) =
        Qk * (1 - Polynomial.C uk * Polynomial.X) := by
      rw [Finset.prod_range_succ, dite_eq_left hk_lt]
    rw [hQsucc]
    -- Compute dampPoly α uk k of the sum
    have hcoeff_succ : ∀ j : ℕ,
        (Qk * (1 - Polynomial.C uk * Polynomial.X)).coeff j =
          Qk.coeff j - (if j = 0 then 0 else uk * Qk.coeff (j - 1)) := by
      intro j
      rw [mul_sub, mul_one, Polynomial.coeff_sub]
      congr 1
      have hmul : Qk * (Polynomial.C uk * Polynomial.X) = Polynomial.C uk * (Qk * Polynomial.X) := by
        ring
      rw [hmul, Polynomial.coeff_C_mul]
      cases j with
      | zero => simp
      | succ j' => simp [Polynomial.coeff_mul_X]
    -- Expand dampPoly on the sum
    have hdamp_term : ∀ j ∈ Finset.range (k + 1),
        dampPoly α uk k (Polynomial.C (Qk.coeff j * descPoch α j) * Polynomial.X ^ (k - j)) =
          Polynomial.C (Qk.coeff j * descPoch α j) * Polynomial.X ^ (k + 1 - j) -
          Polynomial.C (uk * Qk.coeff j * descPoch α (j + 1)) * Polynomial.X ^ (k - j) := by
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      unfold dampPoly
      have hder : Polynomial.derivative (Polynomial.C (Qk.coeff j * descPoch α j) * Polynomial.X ^ (k - j)) =
          Polynomial.C (Qk.coeff j * descPoch α j) * (Polynomial.C ((k - j : ℕ) : ℝ) * Polynomial.X ^ (k - j - 1)) := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
          Polynomial.C_eq_natCast]
      have hX_der :
          Polynomial.X * Polynomial.derivative (Polynomial.C (Qk.coeff j * descPoch α j) * Polynomial.X ^ (k - j)) =
          Polynomial.C (Qk.coeff j * descPoch α j * ((k - j : ℕ) : ℝ)) * Polynomial.X ^ (k - j) := by
        rw [hder]
        cases hkj : k - j with
        | zero =>
          simp
        | succ d =>
          simp only [Nat.add_sub_cancel, map_mul]
          rw [pow_succ']
          ring
      rw [hX_der]
      have hX_pow : Polynomial.X * (Polynomial.C (Qk.coeff j * descPoch α j) * Polynomial.X ^ (k - j)) =
          Polynomial.C (Qk.coeff j * descPoch α j) * Polynomial.X ^ (k + 1 - j) := by
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      rw [hX_pow]
      congr 1
      have hsub_cast : (α - (k : ℝ)) + ((k - j : ℕ) : ℝ) = α - (j : ℝ) := by
        rw [Nat.cast_sub hj_le]
        ring
      rw [descPoch_succ]
      calc Polynomial.C uk *
            (Polynomial.C (α - (k : ℝ)) * (Polynomial.C (Qk.coeff j * descPoch α j) * Polynomial.X ^ (k - j)) +
              Polynomial.C (Qk.coeff j * descPoch α j * ((k - j : ℕ) : ℝ)) * Polynomial.X ^ (k - j))
          = Polynomial.C (uk * (Qk.coeff j * descPoch α j) * ((α - (k : ℝ)) + ((k - j : ℕ) : ℝ))) *
              Polynomial.X ^ (k - j) := by
            simp only [map_mul, map_add]
            ring
        _ = Polynomial.C (uk * Qk.coeff j * (descPoch α j * (α - (j : ℝ)))) * Polynomial.X ^ (k - j) := by
            rw [hsub_cast]
            congr 1
            ring
    have hdamp_sum :
        dampPoly α uk k (∑ j ∈ Finset.range (k + 1), Polynomial.C (Qk.coeff j * descPoch α j) * Polynomial.X ^ (k - j)) =
        ∑ j ∈ Finset.range (k + 1),
          dampPoly α uk k (Polynomial.C (Qk.coeff j * descPoch α j) * Polynomial.X ^ (k - j)) := by
      unfold dampPoly
      rw [Finset.mul_sum, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hdamp_sum, Finset.sum_congr rfl hdamp_term, Finset.sum_sub_distrib]
    -- Compare coefficients of both sides
    have hQk_deg : Qk.natDegree ≤ k := by
      have : ∀ s : Finset ℕ, (∏ t ∈ s, (1 - Polynomial.C (if ht : t < m then u ⟨t, ht⟩ else 0) * Polynomial.X)).natDegree ≤ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have h1 : (1 - Polynomial.C (if ht : a < m then u ⟨a, ht⟩ else 0) * Polynomial.X).natDegree ≤ 1 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
            exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
          have hmul_le := Polynomial.natDegree_mul_le (p := 1 - Polynomial.C (if ht : a < m then u ⟨a, ht⟩ else 0) * Polynomial.X)
            (q := ∏ t ∈ s, (1 - Polynomial.C (if ht : t < m then u ⟨t, ht⟩ else 0) * Polynomial.X))
          omega
      simpa using this (Finset.range k)
    have hQk_top : Qk.coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    conv_rhs => rw [Finset.sum_range_succ']
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ']
    simp only [hcoeff_succ, ↓reduceIte, sub_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
      sub_mul, map_sub, Finset.sum_sub_distrib]
    -- Split the j = k + 1 term on RHS (where Qk.coeff (k + 1) = 0)
    have hsum_left :
        (∑ j ∈ Finset.range (k + 1),
          Polynomial.C (Qk.coeff (j + 1) * descPoch α (j + 1)) * Polynomial.X ^ (k + 1 - (j + 1))) =
        ∑ j ∈ Finset.range k,
          Polynomial.C (Qk.coeff (j + 1) * descPoch α (j + 1)) * Polynomial.X ^ (k + 1 - (j + 1)) := by
      rw [Finset.sum_range_succ, hQk_top]
      simp
    rw [hsum_left]
    have hsum_sub_eq :
        (∑ j ∈ Finset.range (k + 1),
          Polynomial.C (uk * Qk.coeff j * descPoch α (j + 1)) * Polynomial.X ^ (k - j)) =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C (uk * Qk.coeff j * descPoch α (j + 1)) * Polynomial.X ^ (k + 1 - (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp
    rw [hsum_sub_eq]
    ring

-- Key induction step: multiplying coeffs by (α)_j preserves HasNegRoots
private lemma hasNegRoots_step (m : ℕ) (α : ℝ) (hα : (m : ℝ) - 1 < α)
    (u : Fin m → ℝ) (hu : ∀ i, 0 < u i) :
    ∃ y : Fin m → ℝ, (∀ i, 0 < y i) ∧
      (∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X)).coeff j * descPoch α j) *
          Polynomial.X ^ j) =
      ∏ i : Fin m, (1 + Polynomial.C (y i) * Polynomial.X) := by
  let recP : ℕ → Polynomial ℝ := fun t =>
    Nat.rec 1 (fun j acc =>
      if hj : j < m then dampPoly α (u ⟨j, hj⟩) j acc else acc) t
  have hind : ∀ k : ℕ, k ≤ m →
      (recP k).Monic ∧ (recP k).natDegree = k ∧
      ∃ r : Fin k → ℝ, (∀ i, 0 < r i) ∧ StrictMono r ∧ (∀ i, (recP k).eval (r i) = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Polynomial.monic_one, Polynomial.natDegree_one, Fin.elim0,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨hmon, hdeg, r, hpos, hmono, hroot⟩ := ih (by omega)
      have hk_lt : k < m := by omega
      have hrec_eq : recP (k + 1) = dampPoly α (u ⟨k, hk_lt⟩) k (recP k) := by
        simp [recP, hk_lt]
      rw [hrec_eq]
      have hmd := dampPoly_monic_deg α (u ⟨k, hk_lt⟩) k (recP k) hmon hdeg
      have hβ : 0 < α - (k : ℝ) := by
        have hk_le : (k : ℝ) ≤ (m : ℝ) - 1 := by
          have : k + 1 ≤ m := hk
          have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        linarith
      obtain ⟨r', hpos', hmono', hroot'⟩ :=
        dampPoly_roots α (u ⟨k, hk_lt⟩) k (recP k) hβ (hu ⟨k, hk_lt⟩) hmon hdeg r hpos hmono hroot
      exact ⟨hmd.1, hmd.2, r', hpos', hmono', hroot'⟩
  obtain ⟨hmon, hdeg, y, hy_pos, hy_mono, hy_root⟩ := hind m le_rfl
  have hPm_prod : recP m = ∏ i : Fin m, (Polynomial.X - Polynomial.C (y i)) :=
    monic_eq_prod_of_strictMono_roots (recP m) m hmon hdeg y hy_mono hy_root
  have hPm_coeff := iterated_dampPoly_coeff α m u m le_rfl
  dsimp only at hPm_coeff
  -- Compare coeff (m - j) of recP m = ∏ (X - C (y i))
  -- Notice: coeff j of ∏ (1 - C (u i) * X) = (-1)^j * coeff j of ∏ (1 + C (u i) * X)
  have hflip_u :
      ∀ j : ℕ,
        (∏ t ∈ Finset.range m,
          (1 - Polynomial.C (if ht : t < m then u ⟨t, ht⟩ else 0) * Polynomial.X)).coeff j =
        (-1 : ℝ) ^ j * (∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X)).coeff j := by
    have hprod_eq :
        (∏ t ∈ Finset.range m,
          (1 - Polynomial.C (if ht : t < m then u ⟨t, ht⟩ else 0) * Polynomial.X)) =
        (∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X)).comp (-Polynomial.X) := by
      rw [Polynomial.prod_comp]
      symm
      refine Finset.prod_bij (fun (i : Fin m) _ => i.1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr i.2
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro t ht; exact ⟨⟨t, Finset.mem_range.mp ht⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        rw [dite_eq_left i.2]
        simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.X_comp, mul_neg, sub_eq_add_neg]
    have hcomp_neg : ∀ (P : Polynomial ℝ) (j : ℕ),
        (P.comp (-Polynomial.X)).coeff j = (-1 : ℝ) ^ j * P.coeff j := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq =>
        intro j
        simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq]
        ring
      | monomial k a =>
        intro j
        simp only [Polynomial.monomial_comp]
        have h1 : Polynomial.C a * (-Polynomial.X) ^ k =
            Polynomial.C (a * (-1 : ℝ) ^ k) * Polynomial.X ^ k := by
          rw [neg_eq_neg_one_mul, mul_pow]
          have hneg1 : (-1 : Polynomial ℝ) ^ k = Polynomial.C ((-1 : ℝ) ^ k) := by
            rw [map_pow, map_neg, map_one]
          rw [hneg1, ← mul_assoc, ← map_mul]
        rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
        by_cases hkj : k = j
        · subst hkj; simp; ring
        · have hjk : j ≠ k := Ne.symm hkj
          simp [hjk]
    intro j
    rw [hprod_eq, hcomp_neg]
  -- Also: ∏ (1 + C (y i) * X) has coeff j equal to (-1)^j * coeff (m - j) of ∏ (X - C (y i))
  have hrev_y :
      ∀ j ≤ m,
        (∏ i : Fin m, (1 + Polynomial.C (y i) * Polynomial.X)).coeff j =
        (-1 : ℝ) ^ j * (∏ i : Fin m, (Polynomial.X - Polynomial.C (y i))).coeff (m - j) := by
    -- Prove by induction on m for any f : Fin m → ℝ
    suffices hgen : ∀ (k : ℕ) (f : Fin k → ℝ) (j : ℕ), j ≤ k →
        (∏ i : Fin k, (1 + Polynomial.C (f i) * Polynomial.X)).coeff j =
        (-1 : ℝ) ^ j * (∏ i : Fin k, (Polynomial.X - Polynomial.C (f i))).coeff (k - j) by
      exact hgen m y
    intro k
    induction k with
    | zero =>
      intro f j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp
    | succ k ih =>
      intro f j hj
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      set A : Polynomial ℝ := ∏ i : Fin k, (1 + Polynomial.C (f i.castSucc) * Polynomial.X)
      set B : Polynomial ℝ := ∏ i : Fin k, (Polynomial.X - Polynomial.C (f i.castSucc))
      set c : ℝ := f (Fin.last k)
      have hA_deg : A.natDegree ≤ k := by
        have h1 : ∀ s : Finset (Fin k),
            (∏ i ∈ s, (1 + Polynomial.C (f i.castSucc) * Polynomial.X)).natDegree ≤ s.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
            have hlin : (1 + Polynomial.C (f a.castSucc) * Polynomial.X).natDegree ≤ 1 :=
              le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le))
            have hmul_le := Polynomial.natDegree_mul_le (p := 1 + Polynomial.C (f a.castSucc) * Polynomial.X)
              (q := ∏ i ∈ s, (1 + Polynomial.C (f i.castSucc) * Polynomial.X))
            omega
        simpa using h1 Finset.univ
      have hB_deg : B.natDegree ≤ k := by
        have := Polynomial.natDegree_prod_of_monic Finset.univ
          (fun i : Fin k => Polynomial.X - Polynomial.C (f i.castSucc))
          (fun i _ => Polynomial.monic_X_sub_C _)
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
        exact le_of_eq this
      rw [mul_add, mul_one, mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub]
      have hmulA : (A * (Polynomial.C c * Polynomial.X)).coeff j =
          if j = 0 then 0 else c * A.coeff (j - 1) := by
        have : A * (Polynomial.C c * Polynomial.X) = Polynomial.C c * (A * Polynomial.X) := by ring
        rw [this, Polynomial.coeff_C_mul]
        cases j with
        | zero => simp
        | succ j' => simp [Polynomial.coeff_mul_X]
      rw [hmulA, Polynomial.coeff_mul_C]
      cases j with
      | zero =>
        simp only [↓reduceIte, add_zero, pow_zero, one_mul, Nat.sub_zero, Polynomial.coeff_mul_X]
        have hBtop : B.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hBtop, zero_mul, sub_zero]
        simpa using ih (fun i => f i.castSucc) 0 (Nat.zero_le k)
      | succ j' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hsub : k + 1 - (j' + 1) = k - j' := by omega
        rw [hsub]
        by_cases hj'_lt : j' < k
        · have hkj_pos : k - j' = (k - (j' + 1)) + 1 := by omega
          rw [hkj_pos, Polynomial.coeff_mul_X]
          have h1 := ih (fun i => f i.castSucc) (j' + 1) (by omega)
          have h2 := ih (fun i => f i.castSucc) j' (by omega)
          rw [h1, h2, ← hkj_pos, pow_succ]
          ring
        · have hj'_eq : j' = k := by omega
          rw [hj'_eq]
          simp only [Nat.sub_self, Polynomial.coeff_mul_X_zero, zero_sub]
          have hAtop : A.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hAtop, zero_add]
          have h2 := ih (fun i => f i.castSucc) k le_rfl
          simp only [Nat.sub_self] at h2
          rw [h2, pow_succ]
          ring
  refine ⟨y, hy_pos, ?_⟩
  ext j
  by_cases hj : j ≤ m
  · rw [hrev_y j hj, ← hPm_prod]
    dsimp only [recP]
    rw [hPm_coeff]
    have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (d : ℕ),
        (∑ l ∈ s, f l).coeff d = ∑ l ∈ s, (f l).coeff d := fun s f d => by
      rw [← Polynomial.lcoeff_apply, map_sum]
      rfl
    rw [hcoeff_sum, hcoeff_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hsum_lhs :
        (∑ l ∈ Finset.range (m + 1),
          ((∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X)).coeff l * descPoch α l) *
            if j = l then 1 else 0) =
        (∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X)).coeff j * descPoch α j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    have hsum_rhs :
        (∑ l ∈ Finset.range (m + 1),
          ((∏ t ∈ Finset.range m,
            (1 - Polynomial.C (if ht : t < m then u ⟨t, ht⟩ else 0) * Polynomial.X)).coeff l * descPoch α l) *
            if m - j = m - l then 1 else 0) =
        (∏ t ∈ Finset.range m,
          (1 - Polynomial.C (if ht : t < m then u ⟨t, ht⟩ else 0) * Polynomial.X)).coeff j * descPoch α j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l hl hlj
        have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hne : m - j ≠ m - l := by omega
        simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    rw [hsum_lhs, hsum_rhs, hflip_u j]
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← mul_pow]
      norm_num
    calc (∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X)).coeff j * descPoch α j
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
            ((∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X)).coeff j * descPoch α j) := by
          rw [hsign, one_mul]
      _ = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ j * (∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X)).coeff j * descPoch α j) := by
          ring
  · have hj_gt : m < j := by omega
    have hdeg_y : (∏ i : Fin m, (1 + Polynomial.C (y i) * Polynomial.X)).natDegree ≤ m := by
      have h1 : ∀ s : Finset (Fin m),
          (∏ i ∈ s, (1 + Polynomial.C (y i) * Polynomial.X)).natDegree ≤ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hlin : (1 + Polynomial.C (y a) * Polynomial.X).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le))
          have hmul_le := Polynomial.natDegree_mul_le (p := 1 + Polynomial.C (y a) * Polynomial.X)
            (q := ∏ i ∈ s, (1 + Polynomial.C (y i) * Polynomial.X))
          omega
      simpa using h1 Finset.univ
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_y hj_gt)]
    rw [← Polynomial.lcoeff_apply, map_sum]
    apply Finset.sum_eq_zero
    intro l hl
    have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hne : j ≠ l := by omega
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [hne]

-- Induct over a list of parameters α > m - 1
private lemma hasNegRoots_list (m : ℕ) (L : List ℝ) (hL : ∀ α ∈ L, (m : ℝ) - 1 < α) :
    ∃ u : Fin m → ℝ, (∀ i, 0 < u i) ∧
      (∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((Nat.choose m j : ℝ) * (L.map (fun α => descPoch α j)).prod) * Polynomial.X ^ j) =
      ∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X) := by
  induction L with
  | nil =>
    refine ⟨fun _ => 1, fun _ => by positivity, ?_⟩
    simp only [List.map_nil, List.prod_nil, mul_one, map_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [add_comm (1 : Polynomial ℝ) Polynomial.X, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  | cons α L' ih =>
    obtain ⟨u, hu, heq⟩ := ih (fun β hβ => hL β (List.mem_cons_of_mem α hβ))
    obtain ⟨y, hy, hstep⟩ := hasNegRoots_step m α (hL α List.mem_cons_self) u hu
    refine ⟨y, hy, ?_⟩
    rw [← hstep]
    apply Finset.sum_congr rfl
    intro j hj
    have hcoeff :
        (∏ i : Fin m, (1 + Polynomial.C (u i) * Polynomial.X)).coeff j =
          (Nat.choose m j : ℝ) * (L'.map (fun β => descPoch β j)).prod := by
      rw [← heq, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro hnot; exact absurd hj hnot
    rw [hcoeff]
    simp only [List.map_cons, List.prod_cons]
    congr 1
    ring

end Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux

open Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux in
theorem Conjectures.Erdos.HypergraphCompleteMultitypeRealRooted : (letI := Classical.propDecidable;
  ∀ (r : ℕ), 1 ≤ r →
  ∀ (n a : Fin r → ℕ),
    (∀ i : Fin r, 1 ≤ a i) →
    ∀ (m : ℕ),
      (∀ i : Fin r, a i * m ≤ n i) →
      (∃ i : Fin r, n i < a i * (m + 1)) →
      let descPoch : ℝ → ℕ → ℝ := fun x k => ∏ l ∈ Finset.range k, (x - (l : ℝ))
      let P : Polynomial ℝ :=
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((∏ i : Fin r, descPoch (n i : ℝ) (a i * j)) / (Nat.factorial j : ℝ)) *
            Polynomial.X ^ j
      ∃ roots : Fin m → ℝ,
        (∀ k : Fin m, roots k < 0) ∧
        P = Polynomial.C (P.coeff m) * ∏ k : Fin m, (Polynomial.X - Polynomial.C (roots k))) := by
  intro r hr n a ha m hle hex
  dsimp only
  obtain ⟨i₀, hi₀⟩ := hex
  let q₀ : ℕ := n i₀ - a i₀ * m
  have hq₀_lt : q₀ < a i₀ := by
    have h1 := hle i₀
    have hmul : a i₀ * (m + 1) = a i₀ * m + a i₀ := by ring
    omega
  have hα₀ : ((n i₀ : ℝ) - (q₀ : ℝ)) / (a i₀ : ℝ) = (m : ℝ) := by
    have ha0 : (a i₀ : ℝ) ≠ 0 := by exact_mod_cast (show a i₀ ≠ 0 by have := ha i₀; omega)
    have h1 := hle i₀
    have hsub : ((n i₀ : ℝ) - (q₀ : ℝ)) = (a i₀ : ℝ) * (m : ℝ) := by
      have : n i₀ = a i₀ * m + q₀ := by omega
      have hcast : (n i₀ : ℝ) = (a i₀ : ℝ) * (m : ℝ) + (q₀ : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub, mul_div_cancel_left₀ _ ha0]
  -- Build the finite set of all pairs (i, q) with q < a i, excluding (i₀, q₀)
  let pairs : Finset ((i : Fin r) × Fin (a i)) :=
    Finset.univ.erase ⟨i₀, ⟨q₀, hq₀_lt⟩⟩
  let L : List ℝ := (pairs.toList).map (fun p => ((n p.1 : ℝ) - (p.2.1 : ℝ)) / (a p.1 : ℝ))
  have hL_gt : ∀ α ∈ L, (m : ℝ) - 1 < α := by
    intro α hα
    simp only [L, List.mem_map] at hα
    obtain ⟨⟨i, ⟨q, hq⟩⟩, _, rfl⟩ := hα
    have hai_pos : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast (show 0 < a i by have := ha i; omega)
    rw [lt_div_iff₀ hai_pos]
    have hle_i := hle i
    have hnat : a i * m + 1 ≤ n i + a i - q := by omega
    have h1 : (a i : ℝ) * (m : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hle_i
    have h2 : (q : ℝ) + 1 ≤ (a i : ℝ) := by exact_mod_cast hq
    nlinarith
  obtain ⟨u, hu_pos, hQ_eq⟩ := hasNegRoots_list m L hL_gt
  -- Define scaling constant c = ∏ i : Fin r, (a i : ℝ) ^ (a i) > 0
  let c : ℝ := ∏ i : Fin r, ((a i : ℝ) ^ (a i))
  have hc_pos : 0 < c := by
    apply Finset.prod_pos
    intro i _
    have : (0 : ℝ) < (a i : ℝ) := by exact_mod_cast (show 0 < a i by have := ha i; omega)
    exact pow_pos this (a i)
  -- Show P equals ∏ k : Fin m, (1 + C (c * u k) * X)
  have hP_eq :
      (∑ j ∈ Finset.range (m + 1),
        Polynomial.C ((∏ i : Fin r, Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux.descPoch (n i : ℝ) (a i * j)) / (Nat.factorial j : ℝ)) *
          Polynomial.X ^ j) =
      ∏ k : Fin m, (1 + Polynomial.C (c * u k) * Polynomial.X) := by
    have hcomp :
        (∏ k : Fin m, (1 + Polynomial.C (c * u k) * Polynomial.X)) =
        (∏ k : Fin m, (1 + Polynomial.C (u k) * Polynomial.X)).comp (Polynomial.C c * Polynomial.X) := by
      rw [Polynomial.prod_comp]
      apply Finset.prod_congr rfl
      intro k _
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, map_mul]
      ring
    rw [hcomp, ← hQ_eq, Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← Polynomial.C_pow]
    rw [← mul_assoc, ← map_mul]
    congr 1
    congr 1
    -- Split each descPoch (n i) (a i * j) using Gauss splitting
    have hprod_split :
        (∏ i : Fin r, Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux.descPoch (n i : ℝ) (a i * j)) =
        c ^ j * ∏ p : ((i : Fin r) × Fin (a i)),
          Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux.descPoch (((n p.1 : ℝ) - (p.2.1 : ℝ)) / (a p.1 : ℝ)) j := by
      have h1 :
          (∏ i : Fin r, Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux.descPoch (n i : ℝ) (a i * j)) =
          (∏ i : Fin r, (((a i : ℝ) ^ (a i)) ^ j *
            ∏ q ∈ Finset.range (a i), Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux.descPoch (((n i : ℝ) - (q : ℝ)) / (a i : ℝ)) j)) := by
        apply Finset.prod_congr rfl
        intro i _
        exact descPoch_mul_split (n i : ℝ) (a i) j (ha i)
      rw [h1, Finset.prod_mul_distrib, ← Finset.prod_pow]
      congr 1
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      rw [Fin.prod_univ_eq_prod_range (fun q =>
        Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux.descPoch (((n i : ℝ) - (q : ℝ)) / (a i : ℝ)) j)]
    rw [hprod_split]
    have hsigma_split :
        (∏ p : ((i : Fin r) × Fin (a i)),
          Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux.descPoch (((n p.1 : ℝ) - (p.2.1 : ℝ)) / (a p.1 : ℝ)) j) =
        Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux.descPoch (m : ℝ) j *
          (L.map (fun α => Conjectures.Erdos.HypergraphCompleteMultitypeRealRootedAux.descPoch α j)).prod := by
      have hmem : (⟨i₀, ⟨q₀, hq₀_lt⟩⟩ : (i : Fin r) × Fin (a i)) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ hmem]
      congr 1
      · dsimp only
        rw [hα₀]
      · simp only [L, List.map_map, Function.comp_def]
        rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList pairs, Multiset.map_coe, Multiset.prod_coe]
    rw [hsigma_split, mul_div_assoc, mul_div_assoc, ← descPoch_nat_choose m j hj_le]
    ring
  -- Convert ∏ (1 + C (c * u k) * X) into C (P.coeff m) * ∏ (X - C (-1 / (c * u k)))
  let roots : Fin m → ℝ := fun k => -(1 / (c * u k))
  refine ⟨roots, ?_, ?_⟩
  · intro k
    have hpos : 0 < c * u k := mul_pos hc_pos (hu_pos k)
    dsimp only [roots]
    have : 0 < 1 / (c * u k) := one_div_pos.mpr hpos
    linarith
  · have hfactor :
        (∏ k : Fin m, (1 + Polynomial.C (c * u k) * Polynomial.X)) =
        Polynomial.C (∏ k : Fin m, (c * u k)) *
          ∏ k : Fin m, (Polynomial.X - Polynomial.C (roots k)) := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      have hne : c * u k ≠ 0 := ne_of_gt (mul_pos hc_pos (hu_pos k))
      dsimp only [roots]
      rw [mul_sub, ← map_mul, mul_neg, mul_one_div_cancel hne, map_neg, map_one]
      ring
    have hlead :
        (∏ k : Fin m, (1 + Polynomial.C (c * u k) * Polynomial.X)).coeff m =
          ∏ k : Fin m, (c * u k) := by
      rw [hfactor, Polynomial.coeff_C_mul]
      have hmon : (∏ k : Fin m, (Polynomial.X - Polynomial.C (roots k))).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)
      have hdeg : (∏ k : Fin m, (Polynomial.X - Polynomial.C (roots k))).natDegree = m := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C _)]
        simp
      have hcm : (∏ k : Fin m, (Polynomial.X - Polynomial.C (roots k))).coeff m = 1 := by
        have hlc := hmon.leadingCoeff
        rw [Polynomial.leadingCoeff, hdeg] at hlc
        exact hlc
      rw [hcm, mul_one]
    have hP_eq' :
        (∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((∏ i : Fin r, ∏ l ∈ Finset.range (a i * j), ((n i : ℝ) - (l : ℝ))) / (Nat.factorial j : ℝ)) *
            Polynomial.X ^ j) =
        ∏ k : Fin m, (1 + Polynomial.C (c * u k) * Polynomial.X) := hP_eq
    rw [hP_eq', hlead, hfactor]
