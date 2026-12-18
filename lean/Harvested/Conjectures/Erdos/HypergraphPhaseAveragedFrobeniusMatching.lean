import Mathlib

namespace Conjectures.Erdos.HypergraphPhaseAveragedFrobeniusMatchingAux

private lemma card_units_eq (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] :
    Fintype.card (Units Fq) = Fintype.card Fq - 1 := by
  exact Fintype.card_units Fq

private lemma two_le_card_field (Fq : Type) [Field Fq] [Fintype Fq] :
    2 ≤ Fintype.card Fq := by
  exact Fintype.one_lt_card

private lemma sum_units_pow (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (m : ℕ) (hm : m < Fintype.card Fq) :
    (∑ a : Units Fq, (a : Fq) ^ m) =
      if m = 0 ∨ m = Fintype.card Fq - 1 then ((Fintype.card Fq - 1 : ℕ) : Fq) else 0 := by
  have hcard : Fintype.card (Units Fq) = Fintype.card Fq - 1 := card_units_eq Fq
  by_cases h0 : m = 0
  · subst h0
    simp only [true_or, ↓reduceIte, pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, hcard]
  · by_cases htop : m = Fintype.card Fq - 1
    · subst htop
      simp only [or_true, ↓reduceIte]
      have h1 : ∀ a : Units Fq, (a : Fq) ^ (Fintype.card Fq - 1) = 1 := by
        intro a
        have ha : a ^ Fintype.card (Units Fq) = 1 := pow_card_eq_one
        rw [hcard] at ha
        have := congrArg (fun u : Units Fq => (u : Fq)) ha
        simpa using this
      simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    · have hcond : ¬ (m = 0 ∨ m = Fintype.card Fq - 1) := by
        rintro (rfl | rfl)
        · exact h0 rfl
        · exact htop rfl
      rw [ite_eq_right hcond]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero h0
      have hm_lt : m < Fintype.card (Units Fq) := by
        rw [hcard]
        omega
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Units Fq)
      have hord : orderOf g = Fintype.card (Units Fq) := by
        rw [← Nat.card_eq_fintype_card]
        exact orderOf_eq_card_of_forall_mem_zpowers hg
      have hgm_ne : g ^ m ≠ 1 := by
        intro h1
        have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one h1
        have hle : orderOf g ≤ m := Nat.le_of_dvd hm_pos hdvd
        omega
      have hgm_val_ne : (g : Fq) ^ m ≠ 1 := by
        intro hval
        apply hgm_ne
        apply Units.ext
        simpa using hval
      set S : Fq := ∑ a : Units Fq, (a : Fq) ^ m
      have hmul : (g : Fq) ^ m * S = S := by
        dsimp only [S]
        rw [Finset.mul_sum]
        have hrew :
            (∑ a : Units Fq, (g : Fq) ^ m * (a : Fq) ^ m) =
              ∑ a : Units Fq, ((g * a : Units Fq) : Fq) ^ m := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Units.val_mul, mul_pow]
        rw [hrew]
        exact Equiv.sum_comp (Equiv.mulLeft g) (fun a : Units Fq => (a : Fq) ^ m)
      have hzero : ((g : Fq) ^ m - 1) * S = 0 := by
        rw [sub_mul, one_mul, hmul, sub_self]
      have hsub_ne : (g : Fq) ^ m - 1 ≠ 0 := sub_ne_zero.mpr hgm_val_ne
      exact (mul_eq_zero.mp hzero).resolve_left hsub_ne

private lemma matching_iff_card_le_one
    {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (inc : E → Finset V) (M : Finset E) :
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (inc e₁) (inc e₂)) ↔
      ∀ v : V, (M.filter (fun e => v ∈ inc e)).card ≤ 1 := by
  constructor
  · intro hM v
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    simp only [Finset.mem_filter] at he₁ he₂
    by_contra hne
    have hdisj := hM e₁ he₁.1 e₂ he₂.1 hne
    exact Finset.disjoint_left.mp hdisj he₁.2 he₂.2
  · intro hcard e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : e₁ ∈ M.filter (fun e => v ∈ inc e) := Finset.mem_filter.mpr ⟨he₁, hv1⟩
    have h2 : e₂ ∈ M.filter (fun e => v ∈ inc e) := Finset.mem_filter.mpr ⟨he₂, hv2⟩
    have heq := Finset.card_le_one.mp (hcard v) e₁ h1 e₂ h2
    exact hne heq

end Conjectures.Erdos.HypergraphPhaseAveragedFrobeniusMatchingAux

open Conjectures.Erdos.HypergraphPhaseAveragedFrobeniusMatchingAux in
theorem Conjectures.Erdos.HypergraphPhaseAveragedFrobeniusMatching : (letI := Classical.propDecidable;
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
          else 0) := by
  intro Fq _ _ _ V E _ _ _ _ inc w
  dsimp only
  set q : ℕ := Fintype.card Fq
  have hq2 : 2 ≤ q := two_le_card_field Fq
  have hq_pos : 0 < q := by omega
  have hq_sub_lt : q - 1 < q := by omega
  let P : (E → Fin q) → Prop := fun k =>
    ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => v ∈ inc e), (k e : ℕ)) < q
  let Q : Finset E → Prop := fun M =>
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint (inc e₁) (inc e₂)
  -- Swap sum over α and sum over k
  rw [Finset.sum_comm]
  -- Evaluate inner sum over α for each k
  have hinner : ∀ k : E → Fin q,
      (∑ α : E → Units Fq,
        @ite Fq (P k) (Classical.propDecidable _)
          (∏ e : E, ((Nat.choose (q - 1) (k e : ℕ) : Fq) * ((α e : Fq) * w e) ^ (k e : ℕ))) 0) =
      if (∀ e : E, (k e : ℕ) = 0 ∨ (k e : ℕ) = q - 1) then
        @ite Fq (P k) (Classical.propDecidable _)
          ((((q - 1 : ℕ) : Fq) ^ Fintype.card E) *
            ∏ e ∈ Finset.univ.filter (fun e => (k e : ℕ) = q - 1), (w e) ^ (q - 1)) 0
      else 0 := by
    intro k
    by_cases hPk : P k
    · have h1 :
          (∑ α : E → Units Fq,
            @ite Fq (P k) (Classical.propDecidable _)
              (∏ e : E, ((Nat.choose (q - 1) (k e : ℕ) : Fq) * ((α e : Fq) * w e) ^ (k e : ℕ))) 0) =
          (∏ e : E, ((Nat.choose (q - 1) (k e : ℕ) : Fq) * (w e) ^ (k e : ℕ))) *
            (∑ α : E → Units Fq, ∏ e : E, (α e : Fq) ^ (k e : ℕ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro α _
        rw [ite_eq_left hPk, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro e _
        rw [mul_pow]
        ring
      rw [h1]
      have hfactor :
          (∑ α : E → Units Fq, ∏ e : E, (α e : Fq) ^ (k e : ℕ)) =
            ∏ e : E, ∑ a : Units Fq, (a : Fq) ^ (k e : ℕ) := by
        symm
        exact Fintype.prod_sum (fun e (a : Units Fq) => (a : Fq) ^ (k e : ℕ))
      rw [hfactor]
      by_cases hbin : ∀ e : E, (k e : ℕ) = 0 ∨ (k e : ℕ) = q - 1
      · rw [ite_eq_left hbin, ite_eq_left hPk]
        have hsum_e : ∀ e : E, (∑ a : Units Fq, (a : Fq) ^ (k e : ℕ)) = ((q - 1 : ℕ) : Fq) := by
          intro e
          rw [sum_units_pow Fq (k e : ℕ) (k e).isLt, ite_eq_left (hbin e)]
        have hprod_sum :
            (∏ e : E, ∑ a : Units Fq, (a : Fq) ^ (k e : ℕ)) =
              ((q - 1 : ℕ) : Fq) ^ Fintype.card E := by
          simp only [hsum_e, Finset.prod_const, Finset.card_univ]
        rw [hprod_sum, mul_comm]
        congr 1
        have hprod_w :
            (∏ e : E, ((Nat.choose (q - 1) (k e : ℕ) : Fq) * (w e) ^ (k e : ℕ))) =
              ∏ e ∈ Finset.univ.filter (fun e => (k e : ℕ) = q - 1), (w e) ^ (q - 1) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => (k e : ℕ) = q - 1)]
          have hleft :
              (∏ e ∈ Finset.univ.filter (fun e => (k e : ℕ) = q - 1),
                ((Nat.choose (q - 1) (k e : ℕ) : Fq) * (w e) ^ (k e : ℕ))) =
              ∏ e ∈ Finset.univ.filter (fun e => (k e : ℕ) = q - 1), (w e) ^ (q - 1) := by
            apply Finset.prod_congr rfl
            intro e he
            have hke : (k e : ℕ) = q - 1 := (Finset.mem_filter.mp he).2
            rw [hke, Nat.choose_self, Nat.cast_one, one_mul]
          have hright :
              (∏ e ∈ Finset.univ.filter (fun e => ¬ (k e : ℕ) = q - 1),
                ((Nat.choose (q - 1) (k e : ℕ) : Fq) * (w e) ^ (k e : ℕ))) = 1 := by
            apply Finset.prod_eq_one
            intro e he
            have hne : (k e : ℕ) ≠ q - 1 := (Finset.mem_filter.mp he).2
            have hke0 : (k e : ℕ) = 0 := (hbin e).resolve_right hne
            rw [hke0, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
          rw [hleft, hright, mul_one]
        exact hprod_w
      · rw [ite_eq_right hbin]
        push Not at hbin
        obtain ⟨e₀, hne0, hnetop⟩ := hbin
        have hzero : (∏ e : E, ∑ a : Units Fq, (a : Fq) ^ (k e : ℕ)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ e₀)
          rw [sum_units_pow Fq (k e₀ : ℕ) (k e₀).isLt]
          have hnot : ¬ ((k e₀ : ℕ) = 0 ∨ (k e₀ : ℕ) = q - 1) := by
            rintro (h | h)
            · exact hne0 h
            · exact hnetop h
          exact ite_eq_right hnot
        rw [hzero, mul_zero]
    · have hzero :
          (∑ α : E → Units Fq,
            @ite Fq (P k) (Classical.propDecidable _)
              (∏ e : E, ((Nat.choose (q - 1) (k e : ℕ) : Fq) * ((α e : Fq) * w e) ^ (k e : ℕ))) 0) = 0 := by
        apply Finset.sum_eq_zero
        intro α _
        exact ite_eq_right hPk
      rw [hzero]
      by_cases hbin : ∀ e : E, (k e : ℕ) = 0 ∨ (k e : ℕ) = q - 1
      · rw [ite_eq_left hbin, ite_eq_right hPk]
      · rw [ite_eq_right hbin]
  have hcalc :
      (∑ k : E → Fin q,
        ∑ α : E → Units Fq,
          @ite Fq (P k) (Classical.propDecidable _)
            (∏ e : E, ((Nat.choose (q - 1) (k e : ℕ) : Fq) * ((α e : Fq) * w e) ^ (k e : ℕ))) 0) =
      (((q - 1 : ℕ) : Fq) ^ Fintype.card E) *
        ∑ M : Finset E,
          @ite Fq (Q M) (Classical.propDecidable _) (∏ e ∈ M, (w e) ^ (q - 1)) 0 := by
    calc
      (∑ k : E → Fin q,
        ∑ α : E → Units Fq,
          @ite Fq (P k) (Classical.propDecidable _)
            (∏ e : E, ((Nat.choose (q - 1) (k e : ℕ) : Fq) * ((α e : Fq) * w e) ^ (k e : ℕ))) 0)
        = ∑ k : E → Fin q,
            if (∀ e : E, (k e : ℕ) = 0 ∨ (k e : ℕ) = q - 1) then
              @ite Fq (P k) (Classical.propDecidable _)
                ((((q - 1 : ℕ) : Fq) ^ Fintype.card E) *
                  ∏ e ∈ Finset.univ.filter (fun e => (k e : ℕ) = q - 1), (w e) ^ (q - 1)) 0
            else 0 := by
          apply Finset.sum_congr rfl
          intro k _
          exact hinner k
      _ = ∑ k ∈ Finset.univ.filter (fun k : E → Fin q => ∀ e : E, (k e : ℕ) = 0 ∨ (k e : ℕ) = q - 1),
            @ite Fq (P k) (Classical.propDecidable _)
              ((((q - 1 : ℕ) : Fq) ^ Fintype.card E) *
                ∏ e ∈ Finset.univ.filter (fun e => (k e : ℕ) = q - 1), (w e) ^ (q - 1)) 0 := by
          rw [Finset.sum_filter]
      _ = ∑ M : Finset E,
            @ite Fq (Q M) (Classical.propDecidable _)
              ((((q - 1 : ℕ) : Fq) ^ Fintype.card E) * ∏ e ∈ M, (w e) ^ (q - 1)) 0 := by
          let kOf : Finset E → (E → Fin q) := fun M e =>
            if e ∈ M then ⟨q - 1, hq_sub_lt⟩ else ⟨0, hq_pos⟩
          symm
          refine Finset.sum_nbij kOf ?_ ?_ ?_ ?_
          · intro M _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro e
            by_cases he : e ∈ M
            · right; simp [kOf, he]
            · left; simp [kOf, he]
          · intro M₁ _ M₂ _ heq
            ext e
            have h := congrArg (fun f : E → Fin q => (f e : ℕ)) heq
            by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂
            · simp [h1, h2]
            · simp [kOf, h1, h2] at h; omega
            · simp [kOf, h1, h2] at h; omega
            · simp [h1, h2]
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine ⟨Finset.univ.filter (fun e => (k e : ℕ) = q - 1), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            funext e
            apply Fin.ext
            by_cases he : (k e : ℕ) = q - 1
            · simp [kOf, he]
            · have h0 : (k e : ℕ) = 0 := (hk e).resolve_right he
              have h0ne : 0 ≠ q - 1 := by omega
              simp [kOf, h0, h0ne]
          · intro M _
            have hfilt : Finset.univ.filter (fun e => (kOf M e : ℕ) = q - 1) = M := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, kOf]
              by_cases he : e ∈ M
              · simp [he]
              · simp [he]
                omega
            have hsum_v : ∀ v : V,
                (∑ e ∈ Finset.univ.filter (fun e => v ∈ inc e), (kOf M e : ℕ)) =
                  (M.filter (fun e => v ∈ inc e)).card * (q - 1) := by
              intro v
              have hsplit :
                  (∑ e ∈ Finset.univ.filter (fun e => v ∈ inc e), (kOf M e : ℕ)) =
                    ∑ e ∈ (Finset.univ.filter (fun e => v ∈ inc e)).filter (fun e => e ∈ M), (q - 1) := by
                symm
                rw [Finset.sum_filter]
                apply Finset.sum_congr rfl
                intro e _
                by_cases he : e ∈ M <;> simp [kOf, he]
              rw [hsplit, Finset.sum_const, smul_eq_mul]
              congr 1
              congr 1
              ext e
              simp [and_comm]
            have hPQ : Q M ↔ P (kOf M) := by
              dsimp only [Q, P]
              rw [matching_iff_card_le_one inc M]
              constructor
              · intro hcard v
                rw [hsum_v v]
                have hv := hcard v
                have hmul_le : (M.filter (fun e => v ∈ inc e)).card * (q - 1) ≤ 1 * (q - 1) :=
                  Nat.mul_le_mul_right (q - 1) hv
                omega
              · intro hP v
                have hlt := hP v
                rw [hsum_v v] at hlt
                by_contra hgt
                have h2le : 2 ≤ (M.filter (fun e => v ∈ inc e)).card := by omega
                have hmul_ge : 2 * (q - 1) ≤ (M.filter (fun e => v ∈ inc e)).card * (q - 1) :=
                  Nat.mul_le_mul_right (q - 1) h2le
                omega
            rw [hfilt]
            by_cases hQM : Q M
            · rw [ite_eq_left hQM, ite_eq_left (hPQ.mp hQM)]
            · rw [ite_eq_right hQM, ite_eq_right (fun h => hQM (hPQ.mpr h))]
      _ = (((q - 1 : ℕ) : Fq) ^ Fintype.card E) *
            ∑ M : Finset E,
              @ite Fq (Q M) (Classical.propDecidable _) (∏ e ∈ M, (w e) ^ (q - 1)) 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro M _
          by_cases hQM : Q M
          · rw [ite_eq_left hQM, ite_eq_left hQM]
          · rw [ite_eq_right hQM, ite_eq_right hQM, mul_zero]
  refine Eq.trans ?_ hcalc
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro α _
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    apply h2
    intro v
    have heq : @Finset.filter E (fun e => v ∈ inc e) (fun e => Classical.propDecidable _) Finset.univ =
        Finset.univ.filter (fun e => v ∈ inc e) := by
      ext e
      simp
    rw [← heq]
    exact h1 v
  · exfalso
    apply h1
    intro v
    have heq : @Finset.filter E (fun e => v ∈ inc e) (fun e => Classical.propDecidable _) Finset.univ =
        Finset.univ.filter (fun e => v ∈ inc e) := by
      ext e
      simp
    rw [heq]
    exact h2 v
  · rfl
