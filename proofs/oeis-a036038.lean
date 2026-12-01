import OMAStatements.S_oeis_a036038
import Mathlib

namespace OMA.A036038Proof

open OMA.S_oeis_a036038

lemma partsAux_sum : ∀ f n m : ℕ, ∀ l ∈ partsAux f n m, l.sum = n
  | 0, n, _, l, hl => by
    unfold partsAux at hl
    split_ifs at hl with hn
    · simp only [List.mem_singleton] at hl
      subst hl; simpa using hn.symm
    · simp at hl
  | f + 1, n, m, l, hl => by
    unfold partsAux at hl
    split_ifs at hl with hn
    · simp only [List.mem_singleton] at hl
      subst hl; simpa using hn.symm
    · simp only [List.mem_flatMap, List.mem_reverse, List.mem_range', List.mem_map] at hl
      rcases hl with ⟨j, ⟨hj1, hj2, _⟩, r, hr, rfl⟩
      have hsum : r.sum = n - j := partsAux_sum f (n - j) j r hr
      simp only [List.sum_cons, hsum]
      omega

lemma asParts_sum {n : ℕ} {l : List ℕ} (hl : l ∈ asParts n) : l.sum = n := by
  have hperm : (asParts n).Perm (partsAux n n n) := List.mergeSort_perm _ _
  exact partsAux_sum n n n l (hperm.mem_iff.mp hl)

lemma list_sum_eq_fin_sum (l : List ℕ) :
    (∑ i : Fin l.length, l[i]) = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (∑ i : Fin (t.length + 1), (a :: t)[i]) = a + t.sum
    rw [Fin.sum_univ_succ]
    simpa using congrArg (a + ·) ih

lemma list_map_prod_eq_fin_prod (f : ℕ → ℕ) (l : List ℕ) :
    (∏ i : Fin l.length, f l[i]) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (∏ i : Fin (t.length + 1), f (a :: t)[i]) = f a * (t.map f).prod
    rw [Fin.prod_univ_succ]
    simpa using congrArg (f a * ·) ih

lemma coeff_mul_X_eq {m : ℕ} (P : MvPolynomial (Fin m) ℕ) (j : Fin m) (d : Fin m →₀ ℕ) :
    MvPolynomial.coeff d (P * MvPolynomial.X j) =
      if d j = 0 then 0 else MvPolynomial.coeff (d - Finsupp.single j 1) P := by
  rw [MvPolynomial.coeff_mul_X']
  by_cases h0 : d j = 0
  · rw [if_pos h0, if_neg]
    simp [Finsupp.mem_support_iff, h0]
  · rw [if_neg h0, if_pos]
    simp [Finsupp.mem_support_iff, h0]

lemma prod_factorial_sub_single {m : ℕ} (d : Fin m →₀ ℕ) (j : Fin m) (hdj : d j ≠ 0) :
    (∏ i : Fin m, (d i).factorial) =
      d j * ∏ i : Fin m, ((d - Finsupp.single j (1 : ℕ) : Fin m →₀ ℕ) i).factorial := by
  let d' : Fin m →₀ ℕ := d - Finsupp.single j 1
  change (∏ i : Fin m, (d i).factorial) = d j * ∏ i : Fin m, (d' i).factorial
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (d i).factorial) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => (d' i).factorial) (Finset.mem_univ j)]
  have hrest :
      ∏ i ∈ Finset.univ.erase j, (d' i).factorial =
        ∏ i ∈ Finset.univ.erase j, (d i).factorial := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [d', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [d', Finsupp.tsub_apply, Finsupp.single_eq_same]
  exact (Nat.mul_factorial_pred hdj).symm

lemma sum_sub_single {m : ℕ} (d : Fin m →₀ ℕ) (j : Fin m) (hdj : d j ≠ 0) :
    (∑ i : Fin m, (d - Finsupp.single j (1 : ℕ) : Fin m →₀ ℕ) i) + 1 = ∑ i : Fin m, d i := by
  let d' : Fin m →₀ ℕ := d - Finsupp.single j 1
  change (∑ i : Fin m, d' i) + 1 = ∑ i : Fin m, d i
  rw [← Finset.add_sum_erase Finset.univ (fun i => d' i) (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun i => d i) (Finset.mem_univ j)]
  have hrest :
      ∑ i ∈ Finset.univ.erase j, d' i =
        ∑ i ∈ Finset.univ.erase j, d i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [d', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij]
  rw [hrest]
  simp only [d', Finsupp.tsub_apply, Finsupp.single_eq_same]
  omega

lemma coeff_sum_X_pow_mul_prod_factorial (m : ℕ) :
    ∀ (n : ℕ) (d : Fin m →₀ ℕ),
      (∑ i : Fin m, d i) = n →
      MvPolynomial.coeff d ((∑ i : Fin m, MvPolynomial.X i) ^ n : MvPolynomial (Fin m) ℕ) *
        (∏ i : Fin m, (d i).factorial) = n.factorial
  | 0, d, hsum => by
    have hd0 : d = 0 := by
      ext i
      have h0 : d i = 0 := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      simpa using h0
    subst hd0
    simp
  | n + 1, d, hsum => by
    rw [pow_succ, Finset.mul_sum, MvPolynomial.coeff_sum, Finset.sum_mul]
    have hterm : ∀ j : Fin m,
        MvPolynomial.coeff d
          (((∑ i : Fin m, MvPolynomial.X i) ^ n : MvPolynomial (Fin m) ℕ) * MvPolynomial.X j) *
          (∏ i : Fin m, (d i).factorial) = d j * n.factorial := by
      intro j
      rw [coeff_mul_X_eq]
      by_cases hdj : d j = 0
      · simp [hdj]
      · rw [if_neg hdj, prod_factorial_sub_single d j hdj]
        let d' : Fin m →₀ ℕ := d - Finsupp.single j 1
        have hsum' : (∑ i : Fin m, d' i) = n := by
          have := sum_sub_single d j hdj; dsimp only [d']; omega
        have ih := coeff_sum_X_pow_mul_prod_factorial m n d' hsum'
        calc MvPolynomial.coeff d' ((∑ i : Fin m, MvPolynomial.X i) ^ n) *
              (d j * ∏ i : Fin m, (d' i).factorial)
            = d j * (MvPolynomial.coeff d'
                ((∑ i : Fin m, MvPolynomial.X i) ^ n) *
                ∏ i : Fin m, (d' i).factorial) := by ring
          _ = d j * n.factorial := by rw [ih]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul, hsum, Nat.factorial_succ]

end OMA.A036038Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a036038.main := by
  intro n _ k _ l hl
  have hmem : l ∈ OMA.S_oeis_a036038.asParts n := List.mem_of_getElem? hl
  have hsum : l.sum = n := OMA.A036038Proof.asParts_sum hmem
  have hT : OMA.S_oeis_a036038.T n k = n.factorial / (l.map Nat.factorial).prod := by
    unfold OMA.S_oeis_a036038.T OMA.S_oeis_a036038.asRow
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hl]
    rfl
  rw [hT]
  let d : Fin l.length →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin l.length => l[i])
  have hd_apply : ∀ i : Fin l.length, d i = l[i] := fun i => rfl
  have hd_sum : (∑ i : Fin l.length, d i) = n := by
    simpa only [hd_apply, hsum] using OMA.A036038Proof.list_sum_eq_fin_sum l
  have hd_prod : (∏ i : Fin l.length, (d i).factorial) = (l.map Nat.factorial).prod := by
    simpa only [hd_apply] using OMA.A036038Proof.list_map_prod_eq_fin_prod Nat.factorial l
  have hmul := OMA.A036038Proof.coeff_sum_X_pow_mul_prod_factorial l.length n d hd_sum
  rw [hd_prod] at hmul
  have hpos : 0 < (l.map Nat.factorial).prod := by
    rw [← hd_prod]
    exact Finset.prod_pos fun i _ => Nat.factorial_pos _
  exact (Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) hmul).symm
