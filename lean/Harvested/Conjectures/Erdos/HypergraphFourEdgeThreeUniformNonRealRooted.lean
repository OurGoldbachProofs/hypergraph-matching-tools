import Mathlib
open Polynomial

theorem Conjectures.Erdos.HypergraphFourEdgeThreeUniformNonRealRooted :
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
  classical
  let e1 : Finset (Fin 9) := {0, 1, 2}
  let e2 : Finset (Fin 9) := {3, 4, 5}
  let e3 : Finset (Fin 9) := {6, 7, 8}
  let e4 : Finset (Fin 9) := {0, 3, 6}
  let E : Finset (Finset (Fin 9)) := {e1, e2, e3, e4}
  let f : Finset (Finset (Fin 9)) → Polynomial ℝ := fun S =>
    @ite _ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a b) (Classical.propDecidable _)
      (Polynomial.X ^ S.card) 0
  have d12 : Disjoint e1 e2 := by
    rw [Finset.disjoint_left]; intro x hx hy; simp [e1, e2] at hx hy; omega
  have d13 : Disjoint e1 e3 := by
    rw [Finset.disjoint_left]; intro x hx hy; simp [e1, e3] at hx hy; omega
  have d23 : Disjoint e2 e3 := by
    rw [Finset.disjoint_left]; intro x hx hy; simp [e2, e3] at hx hy; omega
  have nd14 : ¬ Disjoint e1 e4 := by
    rw [Finset.not_disjoint_iff]; exact ⟨0, by simp [e1], by simp [e4]⟩
  have nd24 : ¬ Disjoint e2 e4 := by
    rw [Finset.not_disjoint_iff]; exact ⟨3, by simp [e2], by simp [e4]⟩
  have nd34 : ¬ Disjoint e3 e4 := by
    rw [Finset.not_disjoint_iff]; exact ⟨6, by simp [e3], by simp [e4]⟩
  have hcond_no4 : ∀ S : Finset (Finset (Fin 9)),
      (∀ x ∈ S, x = e1 ∨ x = e2 ∨ x = e3) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a b) := by
    intro S hS a ha b hb hab
    have ha' := hS a ha
    have hb' := hS b hb
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | exact d12 | exact d13 | exact d23 |
        exact d12.symm | exact d13.symm | exact d23.symm
  have hf_empty : f ∅ = 1 := by
    dsimp only [f]
    rw [if_pos]
    · simp
    · intro a ha; simp at ha
  have hf_e4 : f (insert e4 ∅) = Polynomial.X := by
    dsimp only [f]
    rw [if_pos]
    · have hc : (insert e4 (∅ : Finset (Finset (Fin 9)))).card = 1 := by decide
      rw [hc, pow_one]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
      subst ha; subst hb; exact (hab rfl).elim
  have hf_e3 : f (insert e3 ∅) = Polynomial.X := by
    dsimp only [f]
    rw [if_pos]
    · have hc : (insert e3 (∅ : Finset (Finset (Fin 9)))).card = 1 := by decide
      rw [hc, pow_one]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
      subst ha; subst hb; exact (hab rfl).elim
  have hf_e2 : f (insert e2 ∅) = Polynomial.X := by
    dsimp only [f]
    rw [if_pos]
    · have hc : (insert e2 (∅ : Finset (Finset (Fin 9)))).card = 1 := by decide
      rw [hc, pow_one]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
      subst ha; subst hb; exact (hab rfl).elim
  have hf_e1 : f (insert e1 ∅) = Polynomial.X := by
    dsimp only [f]
    rw [if_pos]
    · have hc : (insert e1 (∅ : Finset (Finset (Fin 9)))).card = 1 := by decide
      rw [hc, pow_one]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
      subst ha; subst hb; exact (hab rfl).elim
  have hf_e2e3 : f (insert e2 (insert e3 ∅)) = Polynomial.X ^ 2 := by
    dsimp only [f]
    rw [if_pos]
    · have hc : (insert e2 (insert e3 (∅ : Finset (Finset (Fin 9))))).card = 2 := by decide
      rw [hc]
    · apply hcond_no4
      intro x hx
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hf_e1e3 : f (insert e1 (insert e3 ∅)) = Polynomial.X ^ 2 := by
    dsimp only [f]
    rw [if_pos]
    · have hc : (insert e1 (insert e3 (∅ : Finset (Finset (Fin 9))))).card = 2 := by decide
      rw [hc]
    · apply hcond_no4
      intro x hx
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  have hf_e1e2 : f (insert e1 (insert e2 ∅)) = Polynomial.X ^ 2 := by
    dsimp only [f]
    rw [if_pos]
    · have hc : (insert e1 (insert e2 (∅ : Finset (Finset (Fin 9))))).card = 2 := by decide
      rw [hc]
    · apply hcond_no4
      intro x hx
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hf_e1e2e3 : f (insert e1 (insert e2 (insert e3 ∅))) = Polynomial.X ^ 3 := by
    dsimp only [f]
    rw [if_pos]
    · have hc : (insert e1 (insert e2 (insert e3 (∅ : Finset (Finset (Fin 9)))))).card = 3 := by decide
      rw [hc]
    · apply hcond_no4
      intro x hx
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hf_e3e4 : f (insert e3 (insert e4 ∅)) = 0 := by
    dsimp only [f]
    rw [if_neg]
    intro h
    exact nd34 (h e3 (by decide) e4 (by decide) (by decide))
  have hf_e2e4 : f (insert e2 (insert e4 ∅)) = 0 := by
    dsimp only [f]
    rw [if_neg]
    intro h
    exact nd24 (h e2 (by decide) e4 (by decide) (by decide))
  have hf_e1e4 : f (insert e1 (insert e4 ∅)) = 0 := by
    dsimp only [f]
    rw [if_neg]
    intro h
    exact nd14 (h e1 (by decide) e4 (by decide) (by decide))
  have hf_e2e3e4 : f (insert e2 (insert e3 (insert e4 ∅))) = 0 := by
    dsimp only [f]
    rw [if_neg]
    intro h
    exact nd24 (h e2 (by decide) e4 (by decide) (by decide))
  have hf_e1e3e4 : f (insert e1 (insert e3 (insert e4 ∅))) = 0 := by
    dsimp only [f]
    rw [if_neg]
    intro h
    exact nd14 (h e1 (by decide) e4 (by decide) (by decide))
  have hf_e1e2e4 : f (insert e1 (insert e2 (insert e4 ∅))) = 0 := by
    dsimp only [f]
    rw [if_neg]
    intro h
    exact nd14 (h e1 (by decide) e4 (by decide) (by decide))
  have hf_e1e2e3e4 : f (insert e1 (insert e2 (insert e3 (insert e4 ∅)))) = 0 := by
    dsimp only [f]
    rw [if_neg]
    intro h
    exact nd14 (h e1 (by decide) e4 (by decide) (by decide))
  have hsum : (∑ S ∈ E.powerset, f S) = 1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    have hE : E = insert e1 (insert e2 (insert e3 (insert e4 ∅))) := by simp [E]
    rw [hE]
    have n1 : e1 ∉ insert e2 (insert e3 (insert e4 (∅ : Finset (Finset (Fin 9))))) := by decide
    have n2 : e2 ∉ insert e3 (insert e4 (∅ : Finset (Finset (Fin 9)))) := by decide
    have n3 : e3 ∉ insert e4 (∅ : Finset (Finset (Fin 9))) := by decide
    have n4 : e4 ∉ (∅ : Finset (Finset (Fin 9))) := by decide
    simp only [Finset.sum_powerset_insert n1]
    simp only [Finset.sum_powerset_insert n2]
    simp only [Finset.sum_powerset_insert n3]
    simp only [Finset.sum_powerset_insert n4]
    simp only [Finset.powerset_empty, Finset.sum_singleton]
    rw [hf_empty, hf_e4, hf_e3, hf_e3e4, hf_e2, hf_e2e4, hf_e2e3, hf_e2e3e4,
      hf_e1, hf_e1e4, hf_e1e3, hf_e1e3e4, hf_e1e2, hf_e1e2e4, hf_e1e2e3, hf_e1e2e3e4]
    ring
  refine ⟨E, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro e he
    simp [E, e1, e2, e3, e4] at he ⊢
    rcases he with rfl | rfl | rfl | rfl <;> decide
  · change (∑ S ∈ E.powerset, f S) = 1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3
    exact hsum
  · intro x
    change 0 < (Polynomial.derivative (∑ S ∈ E.powerset, f S)).eval x
    rw [hsum]
    have hd : Polynomial.derivative (1 + 4 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℝ) =
        4 + 6 * Polynomial.X + 3 * Polynomial.X ^ 2 := by
      simp [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_mul,
        Polynomial.derivative_X_pow, Polynomial.C_ofNat]
      ring
    rw [hd]
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
    nlinarith [sq_nonneg (x + 1)]
  · rintro ⟨r₁, r₂, r₃, h⟩
    change (∑ S ∈ E.powerset, f S) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) at h
    rw [hsum] at h
    have h2 : r₁ + r₂ + r₃ = -3 := by
      have := congrArg (fun p : Polynomial ℝ => p.coeff 2) h.symm
      simp [Polynomial.coeff_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow,
        Polynomial.coeff_one, Finset.Nat.antidiagonal_succ] at this
      linarith
    have h1 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 4 := by
      have := congrArg (fun p : Polynomial ℝ => p.coeff 1) h.symm
      simp [Polynomial.coeff_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow,
        Polynomial.coeff_one, Finset.Nat.antidiagonal_succ] at this
      linarith
    nlinarith [sq_nonneg (r₁ - r₂), sq_nonneg (r₂ - r₃), sq_nonneg (r₃ - r₁)]
