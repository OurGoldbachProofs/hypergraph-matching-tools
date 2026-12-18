import Mathlib

namespace Conjectures.Erdos.HypergraphFussCatalanSaddleAndMomentsAux

private def wt (r : ℕ) (b : Bool) : ℤ :=
  if b then (r : ℤ) - 1 else -1

private def listWt (r : ℕ) (l : List Bool) : ℤ :=
  (l.map (wt r)).sum

private lemma listWt_nil (r : ℕ) : listWt r [] = 0 := rfl

private lemma listWt_cons (r : ℕ) (b : Bool) (l : List Bool) :
    listWt r (b :: l) = wt r b + listWt r l := by
  simp [listWt]

private lemma listWt_append (r : ℕ) (l₁ l₂ : List Bool) :
    listWt r (l₁ ++ l₂) = listWt r l₁ + listWt r l₂ := by
  simp [listWt]

private lemma listWt_count (r : ℕ) (l : List Bool) :
    listWt r l = (l.count true : ℤ) * (r : ℤ) - (l.length : ℤ) := by
  induction l with
  | nil => simp [listWt]
  | cons b t ih =>
    rw [listWt_cons, ih]
    cases b <;> simp [wt] <;> ring

private def isValid (r m : ℕ) (l : List Bool) : Prop :=
  listWt r l = -(m : ℤ) ∧ ∀ k < l.length, -(m : ℤ) < listWt r (l.take k)

private instance (r m : ℕ) (l : List Bool) : Decidable (isValid r m l) := by
  unfold isValid
  infer_instance

private lemma listWt_take_succ_ge (r : ℕ) (l : List Bool) (k : ℕ) (hk : k < l.length) :
    listWt r (l.take k) - 1 ≤ listWt r (l.take (k + 1)) := by
  have htake : l.take (k + 1) = l.take k ++ [l[k]] := List.take_succ_eq_append_getElem hk
  rw [htake, listWt_append, listWt_cons, listWt_nil, add_zero]
  cases l[k]
  · simp [wt]
  · simp [wt]; omega

private lemma exists_first_neg_one (r m : ℕ) (hm : 1 ≤ m) (l : List Bool)
    (hval : isValid r (m + 1) l) :
    ∃ k, 0 < k ∧ k < l.length ∧
      listWt r (l.take k) = -1 ∧
      ∀ j < k, -1 < listWt r (l.take j) := by
  have hex : ∃ k ≤ l.length, listWt r (l.take k) ≤ -1 := by
    refine ⟨l.length, le_rfl, ?_⟩
    rw [List.take_length, hval.1]
    omega
  classical
  let k := Nat.find hex
  have hk_spec : k ≤ l.length ∧ listWt r (l.take k) ≤ -1 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hle := hk_spec.2
    rw [hk0, List.take_zero, listWt_nil] at hle
    omega
  have hmin : ∀ j < k, -1 < listWt r (l.take j) := by
    intro j hj
    have hnot := Nat.find_min hex hj
    push Not at hnot
    exact hnot (by omega)
  have hk_eq : listWt r (l.take k) = -1 := by
    have hprev := hmin (k - 1) (by omega)
    have hstep := listWt_take_succ_ge r l (k - 1) (by omega)
    have hsub : k - 1 + 1 = k := by omega
    rw [hsub] at hstep
    omega
  have hk_lt : k < l.length := by
    by_contra hge
    have hkeq : k = l.length := by omega
    have h1 := hval.1
    rw [← List.take_length (l := l), ← hkeq, hk_eq] at h1
    omega
  exact ⟨k, hk_pos, hk_lt, hk_eq, hmin⟩

private def validFinset (r m n : ℕ) : Finset (Fin (r * n + m) → Bool) :=
  Finset.univ.filter (fun f => isValid r m (List.ofFn f))

private lemma validFinset_count_true {r m n : ℕ} (hr : 2 ≤ r) {f : Fin (r * n + m) → Bool}
    (hf : f ∈ validFinset r m n) :
    (List.ofFn f).count true = n := by
  have hval : isValid r m (List.ofFn f) := (Finset.mem_filter.mp hf).2
  have hwt := listWt_count r (List.ofFn f)
  rw [hval.1, List.length_ofFn] at hwt
  have hmul : ((List.ofFn f).count true : ℤ) * (r : ℤ) = (n : ℤ) * (r : ℤ) := by
    push_cast at hwt
    linarith
  have hr0 : (r : ℤ) ≠ 0 := by omega
  have heq : ((List.ofFn f).count true : ℤ) = (n : ℤ) := mul_right_cancel₀ hr0 hmul
  exact_mod_cast heq

private lemma validFinset_one_zero (r : ℕ) (hr : 2 ≤ r) : (validFinset r 1 0).card = 1 := by
  have hcard : validFinset r 1 0 = {fun _ => false} := by
    ext f
    simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hval
      funext i
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      have hlen : (List.ofFn f).length = 1 := by simp
      have hlist : List.ofFn f = [f ⟨0, by omega⟩] := by
        simp [List.ofFn_succ]
      have hwt := hval.1
      rw [hlist, listWt_cons, listWt_nil, add_zero] at hwt
      cases hb : f ⟨0, by omega⟩
      · rfl
      · rw [hb] at hwt
        simp [wt] at hwt
        omega
    · rintro rfl
      refine ⟨?_, ?_⟩
      · have hlist : List.ofFn (fun _ : Fin (r * 0 + 1) => false) = [false] := by
          simp [List.ofFn_succ]
        rw [hlist]
        simp [listWt, wt]
      · intro k hk
        simp only [List.length_ofFn, mul_zero, zero_add] at hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp [listWt]
  rw [hcard, Finset.card_singleton]

private lemma validFinset_one_succ (r n : ℕ) (hr : 2 ≤ r) :
    (validFinset r 1 (n + 1)).card = (validFinset r r n).card := by
  have hlen : r * (n + 1) + 1 = (r * n + r) + 1 := by ring
  refine Finset.card_bij
    (fun (f : Fin (r * (n + 1) + 1) → Bool) _ =>
      fun (i : Fin (r * n + r)) => f ⟨i.1 + 1, by omega⟩)
    ?_ ?_ ?_
  · intro f hf
    have hval : isValid r 1 (List.ofFn f) := (Finset.mem_filter.mp hf).2
    have hhead : f ⟨0, by omega⟩ = true := by
      by_contra hfalse
      have hf0 : f ⟨0, by omega⟩ = false := by
        cases h : f ⟨0, by omega⟩ <;> simp_all
      have h1 := hval.2 1 (by simp; omega)
      have htake1 : (List.ofFn f).take 1 = [f ⟨0, by omega⟩] := by
        rw [List.take_one]
        simp
      rw [htake1, hf0] at h1
      simp [listWt, wt] at h1
    have hcons : List.ofFn f = true :: List.ofFn (fun i : Fin (r * n + r) => f ⟨i.1 + 1, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        cases i with
        | zero =>
          simp only [List.getElem_ofFn, List.getElem_cons_zero]
          exact hhead
        | succ j => simp
    simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · have hwt := hval.1
      rw [hcons, listWt_cons] at hwt
      simp only [wt, ↓reduceIte] at hwt
      omega
    · intro k hk
      simp only [List.length_ofFn] at hk
      have hlt := hval.2 (k + 1) (by simp; omega)
      rw [hcons, List.take_succ_cons, listWt_cons] at hlt
      simp only [wt, ↓reduceIte] at hlt
      omega
  · intro f₁ hf₁ f₂ hf₂ heq
    have hhead₁ : f₁ ⟨0, by omega⟩ = true := by
      have hval : isValid r 1 (List.ofFn f₁) := (Finset.mem_filter.mp hf₁).2
      by_contra hfalse
      have hf0 : f₁ ⟨0, by omega⟩ = false := by cases h : f₁ ⟨0, by omega⟩ <;> simp_all
      have h1 := hval.2 1 (by simp; omega)
      have htake1 : (List.ofFn f₁).take 1 = [f₁ ⟨0, by omega⟩] := by rw [List.take_one]; simp
      rw [htake1, hf0] at h1; simp [listWt, wt] at h1
    have hhead₂ : f₂ ⟨0, by omega⟩ = true := by
      have hval : isValid r 1 (List.ofFn f₂) := (Finset.mem_filter.mp hf₂).2
      by_contra hfalse
      have hf0 : f₂ ⟨0, by omega⟩ = false := by cases h : f₂ ⟨0, by omega⟩ <;> simp_all
      have h1 := hval.2 1 (by simp; omega)
      have htake1 : (List.ofFn f₂).take 1 = [f₂ ⟨0, by omega⟩] := by rw [List.take_one]; simp
      rw [htake1, hf0] at h1; simp [listWt, wt] at h1
    funext i
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => exact hhead₁.trans hhead₂.symm
    | succ j =>
      have hj : j < r * n + r := by omega
      exact congrFun heq ⟨j, hj⟩
  · intro g hg
    have hval : isValid r r (List.ofFn g) := (Finset.mem_filter.mp hg).2
    let f : Fin (r * (n + 1) + 1) → Bool := fun i =>
      if h : i.1 = 0 then true else g ⟨i.1 - 1, by omega⟩
    have hcons : List.ofFn f = true :: List.ofFn g := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        cases i with
        | zero => simp [f]
        | succ j => simp [f]
    refine ⟨f, ?_, ?_⟩
    · simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [hcons, listWt_cons, hval.1]
        simp only [wt, ↓reduceIte]
        ring
      · intro k hk
        cases k with
        | zero => simp [listWt]
        | succ j =>
          simp only [List.length_ofFn] at hk
          rw [hcons, List.take_succ_cons, listWt_cons]
          have hlt := hval.2 j (by simp; omega)
          simp only [wt, ↓reduceIte]
          omega
    · funext i
      simp [f]

private lemma validFinset_succ_m (r m n : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m) :
    (validFinset r (m + 1) n).card =
      ∑ k ∈ Finset.range (n + 1),
        (validFinset r 1 k).card * (validFinset r m (n - k)).card := by
  classical
  -- Bijection between validFinset r (m + 1) n and Sigma k ∈ range (n + 1), validFinset r 1 k × validFinset r m (n - k)
  let rhsSet : Finset ((k : ℕ) × (Fin (r * k + 1) → Bool) × (Fin (r * (n - k) + m) → Bool)) :=
    (Finset.range (n + 1)).sigma fun k => validFinset r 1 k ×ˢ validFinset r m (n - k)
  have hrhs_card :
      rhsSet.card =
        ∑ k ∈ Finset.range (n + 1),
          (validFinset r 1 k).card * (validFinset r m (n - k)).card := by
    simp only [rhsSet, Finset.card_sigma, Finset.card_product]
  rw [← hrhs_card]
  symm
  refine Finset.card_bij
    (fun (p : (k : ℕ) × (Fin (r * k + 1) → Bool) × (Fin (r * (n - k) + m) → Bool))
      (hp : p ∈ rhsSet) =>
      fun (i : Fin (r * n + (m + 1))) =>
        if h : i.1 < r * p.1 + 1 then p.2.1 ⟨i.1, h⟩
        else
          have hk_le : p.1 ≤ n := by
            have := (Finset.mem_sigma.mp hp).1
            simp only [Finset.mem_range] at this
            omega
          p.2.2 ⟨i.1 - (r * p.1 + 1), by
            have hmul : r * p.1 + r * (n - p.1) = r * n := by
              rw [← Nat.mul_add, Nat.add_sub_of_le hk_le]
            omega⟩)
    ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨k, u, v⟩
    simp only [rhsSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hp
    rcases hp with ⟨hk, hu, hv⟩
    have hu_val : isValid r 1 (List.ofFn u) := (Finset.mem_filter.mp hu).2
    have hv_val : isValid r m (List.ofFn v) := (Finset.mem_filter.mp hv).2
    have hmul : r * k + r * (n - k) = r * n := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    have hcat :
        List.ofFn (fun i : Fin (r * n + (m + 1)) =>
          if h : i.1 < r * k + 1 then u ⟨i.1, h⟩
          else v ⟨i.1 - (r * k + 1), by omega⟩) =
        List.ofFn u ++ List.ofFn v := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.getElem_ofFn]
        by_cases hlt : i < r * k + 1
        · rw [dite_eq_left hlt, List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn]
        · rw [dite_eq_right hlt, List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_ofFn, List.length_ofFn]
    simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [hcat, listWt_append, hu_val.1, hv_val.1]
      push_cast; ring
    · intro j hj
      rw [hcat] at hj ⊢
      by_cases hlt : j < (List.ofFn u).length
      · rw [List.take_append_of_le_length (le_of_lt hlt)]
        have h1 := hu_val.2 j hlt
        omega
      · rw [List.take_append, List.take_of_length_le (by omega), listWt_append, hu_val.1]
        have hj2 : j - (List.ofFn u).length < (List.ofFn v).length := by
          simp only [List.length_append] at hj
          omega
        have h2 := hv_val.2 (j - (List.ofFn u).length) hj2
        omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨k₁, u₁, v₁⟩
    rcases p₂ with ⟨k₂, u₂, v₂⟩
    simp only [rhsSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hp₁ hp₂
    rcases hp₁ with ⟨hk₁, hu₁, hv₁⟩
    rcases hp₂ with ⟨hk₂, hu₂, hv₂⟩
    have hu₁_val : isValid r 1 (List.ofFn u₁) := (Finset.mem_filter.mp hu₁).2
    have hu₂_val : isValid r 1 (List.ofFn u₂) := (Finset.mem_filter.mp hu₂).2
    have hmul₁ : r * k₁ + r * (n - k₁) = r * n := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    have hmul₂ : r * k₂ + r * (n - k₂) = r * n := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
    have hcat₁ :
        List.ofFn (fun i : Fin (r * n + (m + 1)) =>
          if h : i.1 < r * k₁ + 1 then u₁ ⟨i.1, h⟩
          else v₁ ⟨i.1 - (r * k₁ + 1), by omega⟩) =
        List.ofFn u₁ ++ List.ofFn v₁ := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.getElem_ofFn]
        by_cases hlt : i < r * k₁ + 1
        · rw [dite_eq_left hlt, List.getElem_append_left (by simp; omega)]; simp only [List.getElem_ofFn]
        · rw [dite_eq_right hlt, List.getElem_append_right (by simp; omega)]; simp only [List.getElem_ofFn, List.length_ofFn]
    have hcat₂ :
        List.ofFn (fun i : Fin (r * n + (m + 1)) =>
          if h : i.1 < r * k₂ + 1 then u₂ ⟨i.1, h⟩
          else v₂ ⟨i.1 - (r * k₂ + 1), by omega⟩) =
        List.ofFn u₂ ++ List.ofFn v₂ := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.getElem_ofFn]
        by_cases hlt : i < r * k₂ + 1
        · rw [dite_eq_left hlt, List.getElem_append_left (by simp; omega)]; simp only [List.getElem_ofFn]
        · rw [dite_eq_right hlt, List.getElem_append_right (by simp; omega)]; simp only [List.getElem_ofFn, List.length_ofFn]
    have hlist_eq : List.ofFn u₁ ++ List.ofFn v₁ = List.ofFn u₂ ++ List.ofFn v₂ := by
      rw [← hcat₁, ← hcat₂]
      exact congrArg List.ofFn heq
    have hk_eq : k₁ = k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlen_lt : (List.ofFn u₁).length < (List.ofFn u₂).length := by
          simp only [List.length_ofFn]; nlinarith
        have htake := congrArg (fun l => l.take (List.ofFn u₁).length) hlist_eq
        rw [List.take_left, List.take_append_of_le_length (le_of_lt hlen_lt)] at htake
        have hwt1 := hu₁_val.1
        have hwt2 := hu₂_val.2 (List.ofFn u₁).length hlen_lt
        rw [htake] at hwt1
        omega
      · have hlen_lt : (List.ofFn u₂).length < (List.ofFn u₁).length := by
          simp only [List.length_ofFn]; nlinarith
        have htake := congrArg (fun l => l.take (List.ofFn u₂).length) hlist_eq
        rw [List.take_left, List.take_append_of_le_length (le_of_lt hlen_lt)] at htake
        have hwt2 := hu₂_val.1
        have hwt1 := hu₁_val.2 (List.ofFn u₂).length hlen_lt
        rw [← htake] at hwt2
        omega
    subst hk_eq
    have huv : List.ofFn u₁ = List.ofFn u₂ ∧ List.ofFn v₁ = List.ofFn v₂ :=
      List.append_inj hlist_eq (by simp)
    have hu_eq : u₁ = u₂ := by
      funext i
      have := congrArg (fun l => l[i.1]?) huv.1
      simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at this
      exact this
    have hv_eq : v₁ = v₂ := by
      funext i
      have := congrArg (fun l => l[i.1]?) huv.2
      simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at this
      exact this
    subst hu_eq hv_eq
    rfl
  · intro f hf
    have hval : isValid r (m + 1) (List.ofFn f) := (Finset.mem_filter.mp hf).2
    obtain ⟨L, hL_pos, hL_lt, hL_wt, hL_min⟩ := exists_first_neg_one r m hm (List.ofFn f) hval
    have hlen_f : (List.ofFn f).length = r * n + (m + 1) := List.length_ofFn
    let uL := (List.ofFn f).take L
    let k := uL.count true
    have huL_len : uL.length = L := List.length_take_of_le (le_of_lt hL_lt)
    have hwt_u : listWt r uL = (k : ℤ) * (r : ℤ) - (L : ℤ) := by
      rw [listWt_count, huL_len]
    have hL_eq : L = r * k + 1 := by
      have : (k : ℤ) * (r : ℤ) - (L : ℤ) = -1 := by rw [← hwt_u]; exact hL_wt
      have : (L : ℤ) = (r * k + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast this
    have hk_le : k ≤ n := by
      have htot := validFinset_count_true hr hf
      have hle_cnt : uL.count true ≤ (List.ofFn f).count true := by
        have hsplit : List.ofFn f = uL ++ (List.ofFn f).drop L := (List.take_append_drop L _).symm
        rw [hsplit, List.count_append]
        omega
      omega
    have hmul : r * k + r * (n - k) = r * n := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hk_le]
    let u : Fin (r * k + 1) → Bool := fun i => f ⟨i.1, by omega⟩
    let v : Fin (r * (n - k) + m) → Bool := fun i => f ⟨r * k + 1 + i.1, by omega⟩
    have hu_list : List.ofFn u = uL := by
      apply List.ext_getElem
      · simp [huL_len, hL_eq]
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_take, u, uL]
    have hv_list : List.ofFn v = (List.ofFn f).drop L := by
      apply List.ext_getElem
      · simp [hL_eq]; omega
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_drop, v, hL_eq]
    have hu_mem : u ∈ validFinset r 1 k := by
      simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and, hu_list]
      refine ⟨hL_wt, ?_⟩
      intro j hj
      rw [huL_len] at hj
      have htake : uL.take j = (List.ofFn f).take j := by
        simp [uL, List.take_take, Nat.min_eq_left (le_of_lt hj)]
      rw [htake]
      exact hL_min j hj
    have hv_mem : v ∈ validFinset r m (n - k) := by
      simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and, hv_list]
      refine ⟨?_, ?_⟩
      · have hsplit := List.take_append_drop L (List.ofFn f)
        have hwt_all := congrArg (listWt r) hsplit
        rw [listWt_append, hval.1] at hwt_all
        have h1 : listWt r ((List.ofFn f).take L) = -1 := hL_wt
        omega
      · intro j hj
        have hj' : L + j < (List.ofFn f).length := by
          simp only [List.length_drop] at hj
          omega
        have hlt := hval.2 (L + j) hj'
        have hsplit : (List.ofFn f).take (L + j) = (List.ofFn f).take L ++ ((List.ofFn f).drop L).take j := by
          rw [List.take_add]
        rw [hsplit, listWt_append, hL_wt] at hlt
        omega
    refine ⟨⟨k, u, v⟩, ?_, ?_⟩
    · simp only [rhsSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
      exact ⟨by omega, hu_mem, hv_mem⟩
    · funext i
      dsimp only
      by_cases hlt : i.1 < r * k + 1
      · simp [hlt, u]
      · simp [hlt, v, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]

private lemma count_ofFn_eq_card_filter {m : ℕ} (h : Fin m → Bool) :
    (List.ofFn h).count true = (Finset.univ.filter (fun i : Fin m => h i = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih]
    conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ]
    rw [← Finset.card_filter]
    cases h 0
    · simp
    · simp; ring

private lemma raney_card (r n : ℕ) (hr : 2 ≤ r) :
    (validFinset r 1 n).card * (r * n + 1) = Nat.choose (r * n + 1) n := by
  classical
  let L := r * n + 1
  have hL_pos : 0 < L := by omega
  have : NeZero L := ⟨by omega⟩
  let S : Finset (Fin L → Bool) :=
    Finset.univ.filter (fun f => (Finset.univ.filter (fun i => f i = true)).card = n)
  have hS_card : S.card = Nat.choose L n := by
    have hbij : S.card = (Finset.univ.powersetCard n : Finset (Finset (Fin L))).card := by
      refine Finset.card_bij
        (fun f _ => Finset.univ.filter (fun i => f i = true))
        ?_ ?_ ?_
      · intro f hf
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf⟩
      · intro f₁ _ f₂ _ heq
        funext i
        have hi := congrArg (fun s : Finset (Fin L) => i ∈ s) heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : f₁ i <;> cases h2 : f₂ i <;> simp_all
      · intro A hA
        have hAcard : A.card = n := (Finset.mem_powersetCard.mp hA).2
        refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          convert hAcard using 2
          ext i
          simp
        · ext i
          simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hS_card]
  have hprod_card : (validFinset r 1 n ×ˢ (Finset.univ : Finset (Fin L))).card =
      (validFinset r 1 n).card * L := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hprod_card]
  let pref : (Fin L → Bool) → ℕ → ℤ := fun f k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < k), wt r (f i)
  have hpref_eq : ∀ (f : Fin L → Bool) (k : ℕ), k ≤ L →
      listWt r ((List.ofFn f).take k) = pref f k := by
    intro f k hk
    induction k with
    | zero =>
      simp [pref, listWt]
    | succ k ih =>
      have hlt : k < (List.ofFn f).length := by simp; omega
      have htake : (List.ofFn f).take (k + 1) = (List.ofFn f).take k ++ [(List.ofFn f)[k]] :=
        List.take_succ_eq_append_getElem hlt
      rw [htake, listWt_append, listWt_cons, listWt_nil, add_zero, ih (by omega)]
      simp only [List.getElem_ofFn, pref]
      have hfilt : Finset.univ.filter (fun i : Fin L => i.1 < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin L => i.1 < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert (by simp)]
      ring
  have hpref_total : ∀ f ∈ S, pref f L = -1 := by
    intro f hf
    have hcnt : (Finset.univ.filter (fun i : Fin L => f i = true)).card = n :=
      (Finset.mem_filter.mp hf).2
    rw [← hpref_eq f L le_rfl, show (List.ofFn f).take L = List.ofFn f from
      List.take_of_length_le (by simp [L]), listWt_count, List.length_ofFn,
      count_ofFn_eq_card_filter, hcnt]
    push_cast [L]
    ring
  -- Rotation map: (g, j) ↦ fun i => g (i - j)
  refine Finset.card_bij
    (fun (p : (Fin L → Bool) × Fin L) _ => fun i : Fin L => p.1 (i - p.2))
    ?_ ?_ ?_
  · rintro ⟨g, j⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hcnt : (List.ofFn g).count true = n := validFinset_count_true hr hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hbij : (Finset.univ.filter (fun i : Fin L => g (i - j) = true)).card =
        (Finset.univ.filter (fun i : Fin L => g i = true)).card := by
      refine Finset.card_bij (fun i _ => i - j) ?_ ?_ ?_
      · intro i hi; simp_all
      · intro i₁ _ i₂ _ h; exact sub_left_inj.mp h
      · intro i hi; exact ⟨i + j, by simp_all, by simp⟩
    rw [hbij, ← count_ofFn_eq_card_filter, hcnt]
  · rintro ⟨g₁, j₁⟩ hp₁ ⟨g₂, j₂⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hp₁ hp₂
    have hval₁ : isValid r 1 (List.ofFn g₁) := (Finset.mem_filter.mp hp₁).2
    have hval₂ : isValid r 1 (List.ofFn g₂) := (Finset.mem_filter.mp hp₂).2
    -- Show j₁ = j₂
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      let d : Fin L := j₂ - j₁
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hd_pos : 0 < d.1 := Nat.pos_of_ne_zero (fun h0 => hd_ne (Fin.ext h0))
      have hrel : ∀ i : Fin L, g₂ i = g₁ (i + d) := by
        intro i
        have := congrFun heq (i + j₂)
        simp only [add_sub_cancel_right] at this
        rw [← this]
        congr 1
        dsimp only [d]
        abel
      -- Compute listWt of g₁.take d.1 and g₂.take (L - d.1)
      have h1 : -1 < pref g₁ d.1 := by
        rw [← hpref_eq g₁ d.1 (le_of_lt d.2)]
        exact hval₁.2 d.1 (by simp only [List.length_ofFn]; exact d.2)
      have h2 : -1 < pref g₂ (L - d.1) := by
        rw [← hpref_eq g₂ (L - d.1) (by omega)]
        exact hval₂.2 (L - d.1) (by simp; omega)
      -- Sum of pref g₁ d.1 and pref g₂ (L - d.1) equals total weight of g₁, which is -1
      have hsum_tot : pref g₁ d.1 + pref g₂ (L - d.1) = pref g₁ L := by
        dsimp only [pref]
        have hpart : (Finset.univ.filter (fun i : Fin L => i.1 < L)) =
            Finset.univ.filter (fun i : Fin L => i.1 < d.1) ∪
            Finset.univ.filter (fun i : Fin L => d.1 ≤ i.1) := by
          ext i; simp; omega
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin L => i.1 < d.1))
            (Finset.univ.filter (fun i : Fin L => d.1 ≤ i.1)) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
        congr 1
        refine Finset.sum_bij (fun (i : Fin L) _ => i + d) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hval_add : (i + d).1 = i.1 + d.1 := by
            change (i.1 + d.1) % L = i.1 + d.1
            exact Nat.mod_eq_of_lt (by omega)
          omega
        · intro i₁ _ i₂ _ h; exact add_right_cancel h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨⟨i.1 - d.1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · apply Fin.ext
            change ((i.1 - d.1) + d.1) % L = i.1
            rw [Nat.sub_add_cancel hi, Nat.mod_eq_of_lt i.2]
        · intro i _
          rw [hrel i]
      have htot : pref g₁ L = -1 := by
        rw [← hpref_eq g₁ L le_rfl, show (List.ofFn g₁).take L = List.ofFn g₁ from
          List.take_of_length_le (by simp [L])]
        exact hval₁.1
      omega
    subst hj_eq
    have hg_eq : g₁ = g₂ := by
      funext i
      have := congrFun heq (i + j₁)
      simpa using this
    subst hg_eq
    rfl
  · intro f hf
    -- Find the first index j : Fin L minimizing pref f j.1
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL_pos⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin L => pref f j.1) hne
    let minVal := pref f j₀.1
    let minSet : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => pref f j.1 = minVal)
    have hminSet_ne : minSet.Nonempty := ⟨j₀, by simp [minSet, minVal]⟩
    let j : Fin L := minSet.min' hminSet_ne
    have hj_mem : j ∈ minSet := Finset.min'_mem minSet hminSet_ne
    have hj_val : pref f j.1 = minVal := (Finset.mem_filter.mp hj_mem).2
    have hj_le : ∀ t : Fin L, pref f j.1 ≤ pref f t.1 := by
      intro t; rw [hj_val]; exact hj₀_min t (Finset.mem_univ t)
    have hj_lt : ∀ t : Fin L, t.1 < j.1 → pref f j.1 < pref f t.1 := by
      intro t ht
      have hle := hj_le t
      have hne_val : pref f t.1 ≠ minVal := by
        intro heq_v
        have ht_mem : t ∈ minSet := Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq_v⟩
        have hle_j : j ≤ t := Finset.min'_le minSet t ht_mem
        exact absurd ht (not_lt.mpr hle_j)
      omega
    let g : Fin L → Bool := fun i => f (i + j)
    have hg_mem : g ∈ validFinset r 1 n := by
      simp only [validFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      have htot_f : pref f L = -1 := hpref_total f hf
      have htot_g : pref g L = pref f L := by
        dsimp only [pref, g]
        refine Finset.sum_bij (fun (i : Fin L) _ => i + j) ?_ ?_ ?_ ?_
        · intro i _; simp
        · intro i₁ _ i₂ _ h; exact add_right_cancel h
        · intro i _; exact ⟨i - j, by simp, by simp⟩
        · intro i _; rfl
      refine ⟨?_, ?_⟩
      · rw [show List.ofFn g = (List.ofFn g).take L from (List.take_of_length_le (by simp [L])).symm,
            hpref_eq g L le_rfl, htot_g, htot_f]
        simp
      · intro k hk
        simp only [List.length_ofFn] at hk
        rw [hpref_eq g k (le_of_lt hk)]
        by_cases hkj : j.1 + k < L
        · have hdiff : pref g k = pref f (j.1 + k) - pref f j.1 := by
            have hadd : pref f j.1 + pref g k = pref f (j.1 + k) := by
              dsimp only [pref, g]
              have hpart : Finset.univ.filter (fun i : Fin L => i.1 < j.1 + k) =
                  Finset.univ.filter (fun i : Fin L => i.1 < j.1) ∪
                  Finset.univ.filter (fun i : Fin L => j.1 ≤ i.1 ∧ i.1 < j.1 + k) := by
                ext i; simp; omega
              have hdisj : Disjoint (Finset.univ.filter (fun i : Fin L => i.1 < j.1))
                  (Finset.univ.filter (fun i : Fin L => j.1 ≤ i.1 ∧ i.1 < j.1 + k)) := by
                rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
              rw [hpart, Finset.sum_union hdisj]
              congr 1
              refine Finset.sum_bij (fun (i : Fin L) _ => i + j) ?_ ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                have hval_add : (i + j).1 = i.1 + j.1 := by
                  change (i.1 + j.1) % L = i.1 + j.1
                  exact Nat.mod_eq_of_lt (by omega)
                omega
              · intro i₁ _ i₂ _ h; exact add_right_cancel h
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                refine ⟨⟨i.1 - j.1, by omega⟩, ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                · apply Fin.ext
                  change ((i.1 - j.1) + j.1) % L = i.1
                  rw [Nat.sub_add_cancel hi.1, Nat.mod_eq_of_lt i.2]
              · intro i _; rfl
            omega
          rw [hdiff]
          have hle_jk := hj_le ⟨j.1 + k, hkj⟩
          dsimp only at hle_jk
          omega
        · -- j.1 + k ≥ L, so wraps around to t = j.1 + k - L < j.1
          let t : ℕ := j.1 + k - L
          have ht_lt : t < j.1 := by omega
          have hdiff : pref g k = pref f L - pref f j.1 + pref f t := by
            have hadd : pref f j.1 + pref g k = pref f L + pref f t := by
              dsimp only [pref, g]
              -- Split {i < k} into {i < L - j.1} and {L - j.1 ≤ i < k}
              have hpart1 : Finset.univ.filter (fun i : Fin L => i.1 < k) =
                  Finset.univ.filter (fun i : Fin L => i.1 < L - j.1) ∪
                  Finset.univ.filter (fun i : Fin L => L - j.1 ≤ i.1 ∧ i.1 < k) := by
                ext i; simp; omega
              have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin L => i.1 < L - j.1))
                  (Finset.univ.filter (fun i : Fin L => L - j.1 ≤ i.1 ∧ i.1 < k)) := by
                rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
              have hpart2 : Finset.univ.filter (fun i : Fin L => i.1 < L) =
                  Finset.univ.filter (fun i : Fin L => i.1 < j.1) ∪
                  Finset.univ.filter (fun i : Fin L => j.1 ≤ i.1) := by
                ext i; simp; omega
              have hdisj2 : Disjoint (Finset.univ.filter (fun i : Fin L => i.1 < j.1))
                  (Finset.univ.filter (fun i : Fin L => j.1 ≤ i.1)) := by
                rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; omega
              rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_union hdisj2, ← add_assoc]
              have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < L - j.1), wt r (f (i + j)) =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin L => j.1 ≤ i.1), wt r (f i) := by
                refine Finset.sum_bij (fun (i : Fin L) _ => i + j) ?_ ?_ ?_ ?_
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  have hval_add : (i + j).1 = i.1 + j.1 := by
                    change (i.1 + j.1) % L = i.1 + j.1
                    exact Nat.mod_eq_of_lt (by omega)
                  omega
                · intro i₁ _ i₂ _ h; exact add_right_cancel h
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  refine ⟨⟨i.1 - j.1, by omega⟩, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                  · apply Fin.ext
                    change ((i.1 - j.1) + j.1) % L = i.1
                    rw [Nat.sub_add_cancel hi, Nat.mod_eq_of_lt i.2]
                · intro i _; rfl
              have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin L => L - j.1 ≤ i.1 ∧ i.1 < k), wt r (f (i + j)) =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.1 < t), wt r (f i) := by
                refine Finset.sum_bij (fun (i : Fin L) _ => i + j) ?_ ?_ ?_ ?_
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  have hval_add : (i + j).1 = i.1 + j.1 - L := by
                    change (i.1 + j.1) % L = i.1 + j.1 - L
                    have hge : L ≤ i.1 + j.1 := by omega
                    have hlt2 : i.1 + j.1 - L < L := by omega
                    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
                  omega
                · intro i₁ _ i₂ _ h; exact add_right_cancel h
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  refine ⟨⟨i.1 + (L - j.1), by omega⟩, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                  · apply Fin.ext
                    change (i.1 + (L - j.1) + j.1) % L = i.1
                    have heq_sum : i.1 + (L - j.1) + j.1 = i.1 + L := by omega
                    rw [heq_sum, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
                · intro i _; rfl
              rw [hA, hB]
            omega
          rw [hdiff, htot_f]
          have hlt_t := hj_lt ⟨t, by omega⟩ ht_lt
          dsimp only at hlt_t
          omega
    refine ⟨(g, j), Finset.mem_product.mpr ⟨hg_mem, Finset.mem_univ j⟩, ?_⟩
    funext i
    simp [g]

private lemma valid_card_eq_fc_abs (r n : ℕ) (hr : 2 ≤ r) :
    ((validFinset r 1 n).card : ℚ) =
      (Nat.choose (r * n) n : ℚ) / (((r - 1) * n + 1 : ℕ) : ℚ) := by
  have hraney := raney_card r n hr
  have hcho : (r * n + 1) * Nat.choose (r * n) n = ((r - 1) * n + 1) * Nat.choose (r * n + 1) n := by
    have hsub : r * n + 1 - n = (r - 1) * n + 1 := by
      have : r * n = (r - 1) * n + n := by
        calc r * n = ((r - 1) + 1) * n := by congr 1; omega
          _ = (r - 1) * n + n := by ring
      omega
    cases n with
    | zero => simp
    | succ k =>
      have h1 : Nat.choose (r * (k + 1) + 1) (k + 1) =
          Nat.choose (r * (k + 1)) (k + 1) + Nat.choose (r * (k + 1)) k := by
        rw [Nat.choose_succ_succ, add_comm]
      have h2 := Nat.choose_succ_right_eq (r * (k + 1)) k
      have hmul_r : r * (k + 1) = (r - 1) * (k + 1) + (k + 1) := by
        calc r * (k + 1) = ((r - 1) + 1) * (k + 1) := by congr 1; omega
          _ = (r - 1) * (k + 1) + (k + 1) := by ring
      have h3 : r * (k + 1) - k = (r - 1) * (k + 1) + 1 := by omega
      rw [h3] at h2
      rw [h1]
      nlinarith
  have hden1 : ((r * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hden2 : (((r - 1) * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h1q : ((validFinset r 1 n).card : ℚ) * ((r * n + 1 : ℕ) : ℚ) = (Nat.choose (r * n + 1) n : ℚ) := by
    exact_mod_cast hraney
  have h2q : ((r * n + 1 : ℕ) : ℚ) * (Nat.choose (r * n) n : ℚ) =
      (((r - 1) * n + 1 : ℕ) : ℚ) * (Nat.choose (r * n + 1) n : ℚ) := by
    exact_mod_cast hcho
  rw [eq_div_iff hden2]
  apply mul_right_cancel₀ hden1
  calc ((validFinset r 1 n).card : ℚ) * (((r - 1) * n + 1 : ℕ) : ℚ) * ((r * n + 1 : ℕ) : ℚ)
      = (((r - 1) * n + 1 : ℕ) : ℚ) * (((validFinset r 1 n).card : ℚ) * ((r * n + 1 : ℕ) : ℚ)) := by ring
    _ = (((r - 1) * n + 1 : ℕ) : ℚ) * (Nat.choose (r * n + 1) n : ℚ) := by rw [h1q]
    _ = ((r * n + 1 : ℕ) : ℚ) * (Nat.choose (r * n) n : ℚ) := h2q.symm
    _ = (Nat.choose (r * n) n : ℚ) * ((r * n + 1 : ℕ) : ℚ) := by ring

private lemma powerSeries_valid_pow (r m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m) :
    PowerSeries.mk (fun n => ((validFinset r m n).card : ℚ)) =
      (PowerSeries.mk (fun n => ((validFinset r 1 n).card : ℚ))) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have hm' : 1 ≤ m' + 1 := by omega
      rw [pow_succ', ← ih hm']
      ext n
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (PowerSeries.mk (fun n => ((validFinset r 1 n).card : ℚ))) *
        PowerSeries.coeff j (PowerSeries.mk (fun n => ((validFinset r (m' + 1) n).card : ℚ))))]
      simp only [PowerSeries.coeff_mk]
      have hcard := validFinset_succ_m r (m' + 1) n hr hm'
      exact_mod_cast hcard

end Conjectures.Erdos.HypergraphFussCatalanSaddleAndMomentsAux

open Conjectures.Erdos.HypergraphFussCatalanSaddleAndMomentsAux in
theorem Conjectures.Erdos.HypergraphFussCatalanSaddleAndMoments : (letI := Classical.propDecidable;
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
      (r : ℝ) * t = (z / (r : ℝ) ^ (r - 1)) * (1 - (r : ℝ) * t) ^ r)) := by
  intro r hr
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: ((r - 1) * j + 1) * (C(r * j, j - 1) / j) = C(r * j, j)
    intro j hj
    have hj0 : (j : ℚ) ≠ 0 := by positivity
    have hnat : ((r - 1) * j + 1) * Nat.choose (r * j) (j - 1) = j * Nat.choose (r * j) j := by
      have h1 := Nat.choose_succ_right_eq (r * j) (j - 1)
      have hsub1 : j - 1 + 1 = j := by omega
      rw [hsub1] at h1
      have hsub2 : r * j - (j - 1) = (r - 1) * j + 1 := by
        have hmul : r * j = (r - 1) * j + j := by
          calc r * j = ((r - 1) + 1) * j := by congr 1; omega
            _ = (r - 1) * j + j := by ring
        omega
      rw [hsub2] at h1
      linarith
    have hq : (((r - 1) * j + 1 : ℕ) : ℚ) * (Nat.choose (r * j) (j - 1) : ℚ) =
        (j : ℚ) * (Nat.choose (r * j) j : ℚ) := by
      exact_mod_cast hnat
    field_simp [hj0]
    linarith
  · -- Part 2: Y = X * (1 - Y) ^ r
    let fc : ℕ → ℚ := fun j =>
      if j = 0 then 0
      else ((-1 : ℚ) ^ (j - 1)) * ((Nat.choose (r * j) j : ℚ) / (((r - 1) * j + 1 : ℕ) : ℚ))
    let Y : PowerSeries ℚ := PowerSeries.mk fc
    let A : PowerSeries ℚ := PowerSeries.mk (fun n => ((validFinset r 1 n).card : ℚ))
    have hA_eq : A = 1 + PowerSeries.X * A ^ r := by
      rw [← powerSeries_valid_pow r r hr (by omega)]
      ext n
      cases n with
      | zero =>
        simp only [A, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, ↓reduceIte,
          PowerSeries.coeff_zero_X_mul, add_zero]
        rw [validFinset_one_zero r hr]
        simp
      | succ n =>
        simp only [A, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
          Nat.succ_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_succ_X_mul]
        exact_mod_cast validFinset_one_succ r n hr
    -- Relate (1 - Y) to A via sign flip X ↦ -X: coeff n (1 - Y) = (-1)^n * coeff n A
    have h1mY_coeff : ∀ n : ℕ, PowerSeries.coeff n (1 - Y) = (-1 : ℚ) ^ n * PowerSeries.coeff n A := by
      intro n
      cases n with
      | zero =>
        simp only [Y, A, map_sub, PowerSeries.coeff_one, ↓reduceIte, PowerSeries.coeff_mk,
          fc, sub_zero, pow_zero, one_mul]
        rw [validFinset_one_zero r hr]
        simp
      | succ n =>
        simp only [Y, A, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
          zero_sub, PowerSeries.coeff_mk, fc, Nat.add_sub_cancel]
        rw [valid_card_eq_fc_abs r (n + 1) hr]
        rw [pow_succ']
        ring
    -- By induction on m, coeff n ((1 - Y)^m) = (-1)^n * coeff n (A^m)
    have hpow_coeff : ∀ (m n : ℕ),
        PowerSeries.coeff n ((1 - Y) ^ m) = (-1 : ℚ) ^ n * PowerSeries.coeff n (A ^ m) := by
      intro m
      induction m with
      | zero =>
        intro n
        cases n <;> simp
      | succ m ih =>
        intro n
        rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p.1 + p.2 = n := by simpa using hp
        rw [h1mY_coeff p.1, ih p.2, ← hp', pow_add]
        ring
    have hY_eq : Y = PowerSeries.X * (1 - Y) ^ r := by
      ext n
      cases n with
      | zero =>
        simp [Y, fc]
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, hpow_coeff r n]
        have hA_succ : PowerSeries.coeff (n + 1) A = PowerSeries.coeff n (A ^ r) := by
          have h1 := congrArg (PowerSeries.coeff (n + 1)) hA_eq
          simp only [map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
            PowerSeries.coeff_succ_X_mul] at h1
          exact h1
        rw [← hA_succ]
        simp only [Y, A, PowerSeries.coeff_mk, fc, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [valid_card_eq_fc_abs r (n + 1) hr]
    have hfc_eq :
        (fun j : ℕ =>
          @ite ℚ (j = 0) (Classical.propDecidable _) 0
            (((-1 : ℚ) ^ (j - 1)) * ((Nat.choose (r * j) j : ℚ) / (((r - 1) * j + 1 : ℕ) : ℚ)))) = fc := by
      funext j
      by_cases hj : j = 0 <;> simp [fc, hj]
    rw [hfc_eq]
    exact hY_eq
  · -- Part 3: real saddle scaling
    intro z t _ _ _ ht
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    have hsub : 1 / (r : ℝ) - t = (1 - (r : ℝ) * t) / (r : ℝ) := by
      field_simp [hr_ne]
    rw [hsub, div_pow] at ht
    have hrpow : (r : ℝ) ^ r = (r : ℝ) * (r : ℝ) ^ (r - 1) := by
      have hr1 : (r - 1) + 1 = r := by omega
      calc (r : ℝ) ^ r = (r : ℝ) ^ ((r - 1) + 1) := by rw [hr1]
        _ = (r : ℝ) * (r : ℝ) ^ (r - 1) := pow_succ' _ _
    calc (r : ℝ) * t
        = (r : ℝ) * (z * ((1 - (r : ℝ) * t) ^ r / (r : ℝ) ^ r)) := by conv_lhs => rw [ht]
      _ = (r : ℝ) * (z * ((1 - (r : ℝ) * t) ^ r / ((r : ℝ) * (r : ℝ) ^ (r - 1)))) := by rw [hrpow]
      _ = (z / (r : ℝ) ^ (r - 1)) * (1 - (r : ℝ) * t) ^ r := by
          have hrpow_ne : (r : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hr_ne
          field_simp [hr_ne, hrpow_ne]
