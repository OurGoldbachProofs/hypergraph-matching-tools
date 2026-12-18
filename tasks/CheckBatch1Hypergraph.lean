import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Task 1: All-negative real-rootedness of the complete multi-multiplicity hypergraph matching
polynomial `P(z) = ∑_{j=0}^m (z^j / j!) * ∏_{i : Fin r} (n_i)_{a_i j}` (`m = min_i ⌊n_i / a_i⌋`). -/
theorem erdos_hypergraph_complete_multitype_real_rooted :
  letI := Classical.propDecidable;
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
        P = Polynomial.C (P.coeff m) * ∏ k : Fin m, (Polynomial.X - Polynomial.C (roots k)) := by
  sorry

/-- Task 2: Fuss–Catalan hypermatching saddle equation and exact power-series coefficients. -/
theorem erdos_hypergraph_fuss_catalan_saddle_and_moments :
  letI := Classical.propDecidable;
  ∀ (r : ℕ), 2 ≤ r →
    let fc : ℕ → ℚ := fun j =>
      if j = 0 then 0
      else ((-1 : ℚ) ^ (j - 1)) * ((Nat.choose (r * j) j : ℚ) / (((r - 1) * j + 1 : ℕ) : ℚ))
    let Y : PowerSeries ℚ := PowerSeries.mk fc
    (∀ j : ℕ, 1 ≤ j →
      (((r - 1) * j + 1 : ℕ) : ℚ) * ((Nat.choose (r * j) (j - 1) : ℚ) / (j : ℚ)) =
        (Nat.choose (r * j) j : ℚ)) ∧
    Y = PowerSeries.X * (1 - Y) ^ r ∧
    (∀ (z t : ℝ), 0 ≤ z → 0 ≤ t → t < 1 / (r : ℝ) →
      t = z * (1 / (r : ℝ) - t) ^ r →
      (r : ℝ) * t = (z / (r : ℝ) ^ (r - 1)) * (1 - (r : ℝ) * t) ^ r) := by
  sorry

/-- Task 3: Phase-averaged truncated-algebra hypergraph matching polynomial identity over any
finite field `Fq` of cardinality `q`. -/
theorem erdos_hypergraph_phase_averaged_frobenius_matching :
  letI := Classical.propDecidable;
  ∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (w : E → Fq),
    let q : ℕ := Fintype.card Fq
    let Lq : (E → Fq) → Fq := fun u =>
      ∑ k : E → Fin q,
        if ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => v ∈ inc e), (k e : ℕ)) < q then
          ∏ e : E, ((Nat.choose (q - 1) (k e : ℕ) : Fq) * (u e) ^ (k e : ℕ))
        else 0
    (∑ α : E → Units Fq, Lq (fun e => (α e : Fq) * w e)) =
      (((q - 1 : ℕ) : Fq) ^ Fintype.card E) *
        ∑ M : Finset E,
          if (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (inc e₁) (inc e₂)) then
            ∏ e ∈ M, (w e) ^ (q - 1)
          else 0 := by
  sorry

/-- Task 4: Minimal 4-edge 3-uniform hypergraph with non-real-rooted matching polynomial
`1 + 4z + 3z^2 + z^3` (discriminant `-31`, strictly positive derivative on `ℝ`). -/
theorem erdos_hypergraph_four_edge_three_uniform_non_real_rooted :
  letI := Classical.propDecidable;
  ∃ (E : Finset (Finset (Fin 9))),
    E.card = 4 ∧
    (∀ e ∈ E, e.card = 3) ∧
    let M : Polynomial ℝ :=
      ∑ S ∈ E.powerset,
        if (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂) then
          Polynomial.X ^ S.card
        else 0
    M = 1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 ∧
    (∀ x : ℝ, 0 < (Polynomial.derivative M).eval x) ∧
    (¬ ∃ r₁ r₂ r₃ : ℝ,
      M = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
          (Polynomial.X - Polynomial.C r₃)) := by
  sorry
