import Mathlib

/-!
# Sidorenko-Free Bipartite Common-Neighborhood Subgraph Lower Bound

Standalone, `import Mathlib`-only, zero-`open` Lean `v4.36.0` formalization of:
1. `bipartite_common_neighborhood_marginal`: exact Radon–Nikodym marginalization on `Fin r → G`
   showing that for any observable `φ` depending only on coordinates `i ∈ T`, its expectation
   against the full common-neighborhood density `d_{[r]}` equals its expectation against `d_T`;
2. `bipartite_subgraph_lower_bound`: the complete Sidorenko-free finite-group marginalization,
   union-bound, and Cauchy–Schwarz theorem proving `(2s)^{-s} / (4 C)` density lower bounds for
   arbitrary bipartite subgraphs `S : Fin s → Finset (Fin r)` without Fourier uniformity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- Normalized common-neighborhood degree `d_T(z) = |G|^{-1} ∑_{w ∈ G} ∏_{i ∈ T} g(z_i + w)`
on a finite additive group `G`. -/
noncomputable def commonDeg {G : Type*} [AddCommGroup G] [Fintype G] {r : ℕ}
    (g : G → ℝ) (T : Finset (Fin r)) (z : Fin r → G) : ℝ :=
  (∑ w : G, ∏ i ∈ T, g (z i + w)) / (Fintype.card G : ℝ)

lemma sum_translate_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G → ℝ) (a : G) :
    ∑ x : G, g (x + a) = ∑ y : G, g y :=
  Equiv.sum_comp (Equiv.addRight a) g

def coordShiftEquiv {G : Type*} [AddCommGroup G] {r : ℕ}
    (k : Fin r) (v : G) : (Fin r → G) ≃ (Fin r → G) where
  toFun z := Function.update z k (z k + v)
  invFun z := Function.update z k (z k - v)
  left_inv z := by
    ext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  right_inv z := by
    ext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]

lemma sum_integrate_one_coord {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] {r : ℕ}
    (g : G → ℝ) (hg_mean : ∑ x : G, g x = (Fintype.card G : ℝ))
    (k : Fin r) (w : G) (H : (Fin r → G) → ℝ)
    (hH : ∀ (z : Fin r → G) (u : G), H (Function.update z k u) = H z) :
    ∑ z : Fin r → G, g (z k + w) * H z = ∑ z : Fin r → G, H z := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul :
      (Fintype.card G : ℝ) * (∑ z : Fin r → G, g (z k + w) * H z) =
        (Fintype.card G : ℝ) * (∑ z : Fin r → G, H z) := by
    calc
      (Fintype.card G : ℝ) * (∑ z : Fin r → G, g (z k + w) * H z)
          = ∑ v : G, ∑ z : Fin r → G, g (z k + w) * H z := by
              simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ v : G, ∑ z : Fin r → G,
            g ((coordShiftEquiv k v z) k + w) * H (coordShiftEquiv k v z) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            exact (Equiv.sum_comp (coordShiftEquiv k v)
              (fun z => g (z k + w) * H z)).symm
      _ = ∑ z : Fin r → G, ∑ v : G,
            g ((coordShiftEquiv k v z) k + w) * H (coordShiftEquiv k v z) := Finset.sum_comm
      _ = ∑ z : Fin r → G, (∑ v : G, g (v + (z k + w))) * H z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hk : (coordShiftEquiv k v z) k + w = v + (z k + w) := by
              simp [coordShiftEquiv, add_comm, add_left_comm]
            have hHz : H (coordShiftEquiv k v z) = H z := hH z (z k + v)
            rw [hk, hHz]
      _ = ∑ z : Fin r → G, (Fintype.card G : ℝ) * H z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [sum_translate_eq g (z k + w), hg_mean]
      _ = (Fintype.card G : ℝ) * (∑ z : Fin r → G, H z) := by rw [← Finset.mul_sum]
  exact mul_left_cancel₀ hcard_pos.ne' hmul

lemma sum_integrate_disjoint_coords {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] {r : ℕ}
    (g : G → ℝ) (hg_mean : ∑ x : G, g x = (Fintype.card G : ℝ))
    (T : Finset (Fin r)) (w : G) (φ : (Fin r → G) → ℝ)
    (hφ : ∀ z₁ z₂ : Fin r → G, (∀ i ∈ T, z₁ i = z₂ i) → φ z₁ = φ z₂) :
    ∀ U : Finset (Fin r), Disjoint T U →
      ∑ z : Fin r → G, (∏ i ∈ T ∪ U, g (z i + w)) * φ z =
        ∑ z : Fin r → G, (∏ i ∈ T, g (z i + w)) * φ z := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert k U hkNU ih =>
    intro hdisj
    have hkNT : k ∉ T := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self k U)
    have hdisjU : Disjoint T U := hdisj.mono_right (Finset.subset_insert k U)
    have hunion : T ∪ insert k U = insert k (T ∪ U) := Finset.union_insert k T U
    have hkNTU : k ∉ T ∪ U := by simp [Finset.mem_union, hkNT, hkNU]
    have hstep :
        ∑ z : Fin r → G, (∏ i ∈ T ∪ insert k U, g (z i + w)) * φ z =
          ∑ z : Fin r → G, g (z k + w) * ((∏ i ∈ T ∪ U, g (z i + w)) * φ z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hunion, Finset.prod_insert hkNTU, mul_assoc]
    rw [hstep]
    rw [sum_integrate_one_coord g hg_mean k w (fun z => (∏ i ∈ T ∪ U, g (z i + w)) * φ z)]
    · exact ih hdisjU
    · intro z u
      have hprod_eq :
          ∏ i ∈ T ∪ U, g (Function.update z k u i + w) = ∏ i ∈ T ∪ U, g (z i + w) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hik : i ≠ k := fun h => hkNTU (h ▸ hi)
        simp [hik]
      have hφ_eq : φ (Function.update z k u) = φ z := by
        refine hφ _ _ fun i hi => ?_
        have hik : i ≠ k := fun h => hkNT (h ▸ hi)
        simp [hik]
      rw [hprod_eq, hφ_eq]

/-- Exact Radon–Nikodym marginalization: for any observable `φ` depending only on coordinates in
`T`, averaging `φ` against the full-neighborhood density `d_{[r]}` equals averaging `φ` against
`d_T`. -/
theorem bipartite_common_neighborhood_marginal
    {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] {r : ℕ}
    (g : G → ℝ) (hg_mean : ∑ x : G, g x = (Fintype.card G : ℝ))
    (T : Finset (Fin r)) (φ : (Fin r → G) → ℝ)
    (hφ : ∀ z₁ z₂ : Fin r → G, (∀ i ∈ T, z₁ i = z₂ i) → φ z₁ = φ z₂) :
    ∑ z : Fin r → G, commonDeg g Finset.univ z * φ z =
      ∑ z : Fin r → G, commonDeg g T z * φ z := by
  unfold commonDeg
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  calc
    ∑ z : Fin r → G, ∑ w : G, (∏ i : Fin r, g (z i + w)) * φ z
        = ∑ w : G, ∑ z : Fin r → G, (∏ i : Fin r, g (z i + w)) * φ z := Finset.sum_comm
    _ = ∑ w : G, ∑ z : Fin r → G, (∏ i ∈ T, g (z i + w)) * φ z := by
          refine Finset.sum_congr rfl fun w _ => ?_
          have huniv : T ∪ (Finset.univ \ T) = (Finset.univ : Finset (Fin r)) :=
            Finset.union_sdiff_of_subset (Finset.subset_univ T)
          have hdisj : Disjoint T (Finset.univ \ T) := Finset.disjoint_sdiff
          have h := sum_integrate_disjoint_coords g hg_mean T w φ hφ (Finset.univ \ T) hdisj
          simpa [huniv] using h
    _ = ∑ z : Fin r → G, ∑ w : G, (∏ i ∈ T, g (z i + w)) * φ z := Finset.sum_comm

/-- Complete Sidorenko-free bipartite subgraph density lower bound:
for any finite additive group `G`, non-negative `g : G → ℝ` of uniform mean `1`, `1 ≤ s`,
`L^2` bound `C > 0` on `d_{[r]}`, and arbitrary column neighborhoods `S : Fin s → Finset (Fin r)`,
`𝔼_{z, w} ∏_{j=1}^s ∏_{i ∈ S_j} g(z_i + w_j) ≥ (2s)^{-s} / (4 C)`. -/
theorem bipartite_subgraph_lower_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [Nonempty G] {r s : ℕ} (hs : 1 ≤ s)
    (g : G → ℝ) (hg_nn : ∀ x : G, 0 ≤ g x)
    (hg_mean : ∑ x : G, g x = (Fintype.card G : ℝ))
    (C : ℝ) (_hC_pos : 0 < C)
    (hL2 : (∑ z : Fin r → G, (commonDeg g Finset.univ z) ^ 2) ≤
      C * ((Fintype.card G : ℝ) ^ r))
    (S : Fin s → Finset (Fin r)) :
    ((2 * (s : ℝ))⁻¹ ^ s) / (4 * C) ≤
      (∑ z : Fin r → G, ∑ w : Fin s → G,
        ∏ j : Fin s, ∏ i ∈ S j, g (z i + w j)) /
          ((Fintype.card G : ℝ) ^ (r + s)) := by
  classical
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hNr_pos : 0 < N ^ r := pow_pos hN_pos r
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hs)
  let τ : ℝ := (2 * (s : ℝ))⁻¹
  have hτ_nn : 0 ≤ τ := by positivity
  have hd_nn : ∀ (T : Finset (Fin r)) (z : Fin r → G), 0 ≤ commonDeg g T z := by
    intro T z
    unfold commonDeg
    refine div_nonneg (Finset.sum_nonneg fun w _ => ?_) hN_pos.le
    exact Finset.prod_nonneg fun i _ => hg_nn (z i + w)
  have hcard_fn : Fintype.card (Fin r → G) = (Fintype.card G) ^ r := by simp
  have hsum_one : ∑ _z : Fin r → G, (1 : ℝ) = N ^ r := by simp [N, hcard_fn]
  have hfull_sum : ∑ z : Fin r → G, commonDeg g Finset.univ z = N ^ r := by
    have hm := bipartite_common_neighborhood_marginal g hg_mean (∅ : Finset (Fin r))
      (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
    have hempty : ∀ z : Fin r → G, commonDeg g ∅ z = 1 := by
      intro z; unfold commonDeg; simp [N, hN_pos.ne']
    simpa [hempty, hsum_one] using hm
  let bad (j : Fin s) (z : Fin r → G) : ℝ := if commonDeg g (S j) z < τ then 1 else 0
  have hbad_bound : ∀ j : Fin s,
      ∑ z : Fin r → G, commonDeg g Finset.univ z * bad j z ≤ τ * N ^ r := by
    intro j
    have hdep : ∀ z₁ z₂ : Fin r → G, (∀ i ∈ S j, z₁ i = z₂ i) → bad j z₁ = bad j z₂ := by
      intro z₁ z₂ heq
      have hcd : commonDeg g (S j) z₁ = commonDeg g (S j) z₂ := by
        unfold commonDeg; congr 1
        refine Finset.sum_congr rfl fun w _ => Finset.prod_congr rfl fun i hi => ?_
        rw [heq i hi]
      simp only [bad, hcd]
    rw [bipartite_common_neighborhood_marginal g hg_mean (S j) (bad j) hdep]
    calc
      ∑ z : Fin r → G, commonDeg g (S j) z * bad j z
          ≤ ∑ _z : Fin r → G, τ := by
            refine Finset.sum_le_sum fun z _ => ?_
            simp only [bad]; split_ifs with hlt
            · linarith
            · simpa using hτ_nn
      _ = τ * N ^ r := by simp [N, mul_comm]
  let good (z : Fin r → G) : ℝ := if ∀ j : Fin s, τ ≤ commonDeg g (S j) z then 1 else 0
  have hpointwise_union : ∀ z : Fin r → G, 1 - ∑ j : Fin s, bad j z ≤ good z := by
    intro z
    simp only [good, bad]
    split_ifs with hall
    · have hzero : ∑ j : Fin s, (if commonDeg g (S j) z < τ then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : ¬ commonDeg g (S j) z < τ := not_lt.mpr (hall j)
        simp [hj]
      linarith
    · rw [not_forall] at hall
      rcases hall with ⟨j₀, hj₀_nge⟩
      have hj₀ : commonDeg g (S j₀) z < τ := lt_of_not_ge hj₀_nge
      have hge1 : (1 : ℝ) ≤ ∑ j : Fin s, (if commonDeg g (S j) z < τ then (1 : ℝ) else 0) := by
        have hsingle := Finset.single_le_sum
          (f := fun j : Fin s => if commonDeg g (S j) z < τ then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
        simpa [hj₀] using hsingle
      linarith
  have hgood_mass : (1 / 2 : ℝ) * N ^ r ≤ ∑ z : Fin r → G, commonDeg g Finset.univ z * good z := by
    have h1 :
        ∑ z : Fin r → G, commonDeg g Finset.univ z * (1 - ∑ j : Fin s, bad j z) ≤
          ∑ z : Fin r → G, commonDeg g Finset.univ z * good z :=
      Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hpointwise_union z) (hd_nn Finset.univ z)
    have h2 :
        ∑ z : Fin r → G, commonDeg g Finset.univ z * (1 - ∑ j : Fin s, bad j z) =
          (∑ z : Fin r → G, commonDeg g Finset.univ z) -
            ∑ j : Fin s, ∑ z : Fin r → G, commonDeg g Finset.univ z * bad j z := by
      calc
        ∑ z : Fin r → G, commonDeg g Finset.univ z * (1 - ∑ j : Fin s, bad j z)
            = (∑ z : Fin r → G, commonDeg g Finset.univ z) -
                ∑ z : Fin r → G, ∑ j : Fin s, commonDeg g Finset.univ z * bad j z := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun z _ => by rw [mul_sub, mul_one, Finset.mul_sum]
        _ = (∑ z : Fin r → G, commonDeg g Finset.univ z) -
              ∑ j : Fin s, ∑ z : Fin r → G, commonDeg g Finset.univ z * bad j z := by
              rw [Finset.sum_comm]
    have hsum_bad :
        ∑ j : Fin s, ∑ z : Fin r → G, commonDeg g Finset.univ z * bad j z ≤
          (1 / 2 : ℝ) * N ^ r := by
      calc
        ∑ j : Fin s, ∑ z : Fin r → G, commonDeg g Finset.univ z * bad j z
            ≤ ∑ _j : Fin s, (τ * N ^ r) := Finset.sum_le_sum fun j _ => hbad_bound j
        _ = (s : ℝ) * (τ * N ^ r) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (1 / 2 : ℝ) * N ^ r := by dsimp only [τ]; field_simp [hs_pos.ne']
    linarith
  have hgood_sq : ∀ z : Fin r → G, (good z) ^ 2 = good z := by
    intro z; simp only [good]; split_ifs <;> norm_num
  have hgood_count : N ^ r / (4 * C) ≤ ∑ z : Fin r → G, good z := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r → G))
      (commonDeg g Finset.univ) good
    have hsq_lb : ((1 / 2 : ℝ) * N ^ r) ^ 2 ≤
        (∑ z : Fin r → G, commonDeg g Finset.univ z * good z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgood_mass 2
    have hgood_sum_sq : ∑ z : Fin r → G, (good z) ^ 2 = ∑ z : Fin r → G, good z :=
      Finset.sum_congr rfl fun z _ => hgood_sq z
    rw [hgood_sum_sq] at hcs
    have hgood_nn : 0 ≤ ∑ z : Fin r → G, good z :=
      Finset.sum_nonneg fun z _ => by simp only [good]; split_ifs <;> norm_num
    have hcomb : (1 / 4 : ℝ) * (N ^ r) ^ 2 ≤ (C * N ^ r) * (∑ z : Fin r → G, good z) := by
      calc
        (1 / 4 : ℝ) * (N ^ r) ^ 2 = ((1 / 2 : ℝ) * N ^ r) ^ 2 := by ring
        _ ≤ (∑ z : Fin r → G, commonDeg g Finset.univ z * good z) ^ 2 := hsq_lb
        _ ≤ (∑ z : Fin r → G, (commonDeg g Finset.univ z) ^ 2) * (∑ z : Fin r → G, good z) := hcs
        _ ≤ (C * N ^ r) * (∑ z : Fin r → G, good z) := mul_le_mul_of_nonneg_right hL2 hgood_nn
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hprod_lb : ∀ z : Fin r → G, τ ^ s * good z ≤ ∏ j : Fin s, commonDeg g (S j) z := by
    intro z
    by_cases hall : ∀ j : Fin s, τ ≤ commonDeg g (S j) z
    · have hg1 : good z = 1 := by simp [good, hall]
      rw [hg1, mul_one]
      calc
        τ ^ s = ∏ _j : Fin s, τ := by simp
        _ ≤ ∏ j : Fin s, commonDeg g (S j) z := by
              gcongr with j
              exact hall j
    · have hg0 : good z = 0 := by simp [good, hall]
      rw [hg0, mul_zero]
      exact Finset.prod_nonneg fun j _ => hd_nn (S j) z
  have hprod_id : ∀ z : Fin r → G,
      ∏ j : Fin s, commonDeg g (S j) z =
        (∑ w : Fin s → G, ∏ j : Fin s, ∏ i ∈ S j, g (z i + w j)) / (N ^ s) := by
    intro z
    unfold commonDeg
    rw [Finset.prod_div_distrib]
    congr 1
    · simpa [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : Fin s => (Finset.univ : Finset G))
          (fun j w => ∏ i ∈ S j, g (z i + w)))
    · simp [N]
  have hfinal_sum :
      τ ^ s * (N ^ r / (4 * C)) ≤ ∑ z : Fin r → G, ∏ j : Fin s, commonDeg g (S j) z := by
    calc
      τ ^ s * (N ^ r / (4 * C))
          ≤ τ ^ s * (∑ z : Fin r → G, good z) :=
            mul_le_mul_of_nonneg_left hgood_count (pow_nonneg hτ_nn s)
      _ = ∑ z : Fin r → G, τ ^ s * good z := Finset.mul_sum _ _ _
      _ ≤ ∑ z : Fin r → G, ∏ j : Fin s, commonDeg g (S j) z :=
            Finset.sum_le_sum fun z _ => hprod_lb z
  have hrhs_eq :
      (∑ z : Fin r → G, ∏ j : Fin s, commonDeg g (S j) z) / (N ^ r) =
        (∑ z : Fin r → G, ∑ w : Fin s → G,
          ∏ j : Fin s, ∏ i ∈ S j, g (z i + w j)) / (N ^ (r + s)) := by
    simp_rw [hprod_id, ← Finset.sum_div, div_div, ← pow_add, add_comm s r]
  rw [← hrhs_eq, le_div_iff₀ hNr_pos]
  calc
    (τ ^ s / (4 * C)) * N ^ r = τ ^ s * (N ^ r / (4 * C)) := by ring
    _ ≤ ∑ z : Fin r → G, ∏ j : Fin s, commonDeg g (S j) z := hfinal_sum
