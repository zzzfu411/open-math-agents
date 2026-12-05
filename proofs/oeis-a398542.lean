import OMAStatements.S_oeis_a398542

open PowerSeries Finset

namespace OMA.Proof_oeis_a398542

private lemma coeff_X_mul_zero (f : PowerSeries ℚ) : coeff 0 (X * f) = 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i X * coeff j f)]
  simp [coeff_X]

private lemma coeff_X_mul_succ (f : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 1) (X * f) = coeff n f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i X * coeff j f)]
  rw [Finset.sum_eq_single 1]
  · simp [coeff_X]
  · intro k _ hk
    simp [coeff_X, hk]
  · intro h1
    exfalso
    exact h1 (Finset.mem_range.mpr (by omega))

private noncomputable def D (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f

private lemma coeff_D (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (D f) = ((n + 1 : ℕ) : ℚ) * coeff (n + 1) f := by
  simp [D]

private lemma D_sub (f g : PowerSeries ℚ) : D (f - g) = D f - D g := by
  ext n
  simp [coeff_D]
  ring

private lemma D_smul (c : ℚ) (f : PowerSeries ℚ) : D (c • f) = c • D f := by
  ext n
  simp [coeff_D]
  ring

private lemma D_one : D 1 = 0 := by
  ext n
  simp [coeff_D, coeff_one]

private lemma D_X : D X = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_D, coeff_X, coeff_one]
  | succ n => simp [coeff_D, coeff_X, coeff_one]

private lemma D_mul (f g : PowerSeries ℚ) : D (f * g) = D f * g + f * D g := by
  ext n
  rw [coeff_D, map_add, coeff_mul, coeff_mul, coeff_mul]
  rw [Finset.mul_sum]
  have hsplit :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
          ((n + 1 : ℕ) : ℚ) * (coeff x.1 f * coeff x.2 g) =
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
          ((x.1 : ℕ) : ℚ) * coeff x.1 f * coeff x.2 g) +
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
          coeff x.1 f * (((x.2 : ℕ) : ℚ) * coeff x.2 g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hq : ((n + 1 : ℕ) : ℚ) = ((x.1 : ℕ) : ℚ) + ((x.2 : ℕ) : ℚ) := by
      exact_mod_cast hsum.symm
    rw [hq]
    ring
  rw [hsplit]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((i : ℕ) : ℚ) * coeff i f * coeff j g)]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (D f) * coeff j g)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_D, Nat.succ_sub_succ]
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * (((j : ℕ) : ℚ) * coeff j g))]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j (D g))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_D, show n + 1 - k = n - k + 1 by omega]

private lemma D_pow_succ (f : PowerSeries ℚ) (r : ℕ) :
    D (f ^ (r + 1)) = ((r + 1 : ℕ) : ℚ) • (f ^ r * D f) := by
  induction r with
  | zero =>
    simp [pow_one]
  | succ r ih =>
    rw [pow_succ, D_mul, ih]
    have hcast : ((r + 2 : ℕ) : ℚ) = ((r + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
    rw [show r + 1 + 1 = r + 2 by omega, hcast, add_smul, one_smul, smul_mul_assoc]
    congr 1
    congr 1
    rw [pow_succ]
    ring

private lemma eq_of_D_eq {f g : PowerSeries ℚ}
    (h0 : constantCoeff f = constantCoeff g) (hD : D f = D g) : f = g := by
  ext n
  cases n with
  | zero => simpa using h0
  | succ n =>
    have h := congrArg (coeff n) hD
    simp only [coeff_D] at h
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hne h

private noncomputable def S : PowerSeries ℚ :=
  PowerSeries.mk fun k => (Nat.choose (2 * k) k : ℚ)

private lemma coeff_S (k : ℕ) : coeff k S = (Nat.choose (2 * k) k : ℚ) := by
  simp [S]

private lemma add_one_mul_choose_eq :
    ∀ n k : ℕ, (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.choose_zero_succ, mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ n k, Nat.choose_succ_succ (n + 1) (k + 1)]
      have h1 := ih k
      have h2 := ih (k + 1)
      calc (n + 1 + 1) * (n.choose k + n.choose (k + 1))
          = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) +
              (n.choose k + n.choose (k + 1)) := by ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
              (n + 1).choose (k + 1) := by rw [h1, h2, ← Nat.choose_succ_succ n k]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring

private lemma central_binom_step (k : ℕ) :
    (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
  have h1 : (2 * k + 2) * Nat.choose (2 * k + 1) k =
      Nat.choose (2 * k + 2) (k + 1) * (k + 1) :=
    add_one_mul_choose_eq (2 * k + 1) k
  have h2 : (2 * k + 1) * Nat.choose (2 * k) k =
      Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
    add_one_mul_choose_eq (2 * k) k
  have h3 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k :=
    Nat.choose_symm_of_eq_add (by omega)
  have h4 : (k + 1) * (Nat.choose (2 * k + 2) (k + 1) * (k + 1)) =
      (k + 1) * ((4 * k + 2) * Nat.choose (2 * k) k) := by
    calc (k + 1) * (Nat.choose (2 * k + 2) (k + 1) * (k + 1))
        = (k + 1) * ((2 * k + 2) * Nat.choose (2 * k + 1) k) := by rw [← h1]
      _ = (2 * k + 2) * (Nat.choose (2 * k + 1) k * (k + 1)) := by ring
      _ = (2 * k + 2) * (Nat.choose (2 * k + 1) (k + 1) * (k + 1)) := by rw [h3]
      _ = (2 * k + 2) * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [← h2]
      _ = (k + 1) * ((4 * k + 2) * Nat.choose (2 * k) k) := by ring
  have h5 := Nat.mul_left_cancel (Nat.succ_pos k) h4
  simpa [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.mul_comm] using h5

private lemma coeff_one_sub_four_X_mul (f : PowerSeries ℚ) (n : ℕ) :
    coeff n ((1 - (4 : ℚ) • X) * f) =
      coeff n f - if n = 0 then 0 else 4 * coeff (n - 1) f := by
  rw [sub_mul, one_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul]
  cases n with
  | zero => simp [coeff_X_mul_zero]
  | succ n => simp [coeff_X_mul_succ]

private lemma one_sub_four_X_mul_D_S : (1 - (4 : ℚ) • X) * D S = (2 : ℚ) • S := by
  ext n
  rw [coeff_one_sub_four_X_mul, map_smul, smul_eq_mul, coeff_D, coeff_S]
  cases n with
  | zero =>
    simp [coeff_S]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, coeff_D, coeff_S]
    have hq : ((n + 2 : ℕ) : ℚ) * (Nat.choose (2 * (n + 2)) (n + 2) : ℚ) =
        ((4 * (n + 1) + 2 : ℕ) : ℚ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) := by
      exact_mod_cast central_binom_step (n + 1)
    rw [hq]
    push_cast
    ring

private lemma S_sq_mul_one_sub_four_X : S ^ 2 * (1 - (4 : ℚ) • X) = 1 := by
  apply eq_of_D_eq
  · simp [S, map_sub, map_pow]
  · rw [D_one, D_mul, D_pow_succ S 1, D_sub, D_one, D_smul, D_X]
    simp only [pow_one, zero_sub]
    have h2 : (((1 + 1 : ℕ) : ℚ)) = (2 : ℚ) := by norm_num
    rw [h2]
    have h1 : ((2 : ℚ) • (S * D S)) * (1 - (4 : ℚ) • X) = (4 : ℚ) • S ^ 2 := by
      calc ((2 : ℚ) • (S * D S)) * (1 - (4 : ℚ) • X)
          = (2 : ℚ) • (S * ((1 - (4 : ℚ) • X) * D S)) := by
            rw [smul_mul_assoc]; congr 1; ring
        _ = (2 : ℚ) • (S * ((2 : ℚ) • S)) := by rw [one_sub_four_X_mul_D_S]
        _ = (4 : ℚ) • S ^ 2 := by
            rw [mul_smul_comm, smul_smul, sq]; norm_num
    rw [h1, mul_neg, mul_smul_comm, mul_one, add_neg_cancel]

private lemma coeff_S_sq (k : ℕ) : coeff k (S ^ 2) = (4 : ℚ) ^ k := by
  let G : PowerSeries ℚ := PowerSeries.mk fun n => (4 : ℚ) ^ n
  have hG : (1 - (4 : ℚ) • X) * G = 1 := by
    ext n
    rw [coeff_one_sub_four_X_mul]
    cases n with
    | zero => simp [G, coeff_one]
    | succ n => simp [G, coeff_one, pow_succ]; ring
  have hEq : S ^ 2 = G := by
    calc S ^ 2 = S ^ 2 * 1 := (mul_one _).symm
      _ = S ^ 2 * ((1 - (4 : ℚ) • X) * G) := by rw [hG]
      _ = (S ^ 2 * (1 - (4 : ℚ) • X)) * G := by rw [mul_assoc]
      _ = 1 * G := by rw [S_sq_mul_one_sub_four_X]
      _ = G := one_mul G
  rw [hEq]
  simp [G]

private lemma X_mul_S_sq : X * S ^ 2 = (1 / 4 : ℚ) • (S ^ 2 - 1) := by
  have h := S_sq_mul_one_sub_four_X
  rw [mul_sub, mul_one, mul_smul_comm, mul_comm (S ^ 2) X] at h
  have h2 : (4 : ℚ) • (X * S ^ 2) = S ^ 2 - 1 := by
    calc (4 : ℚ) • (X * S ^ 2) = S ^ 2 - (S ^ 2 - (4 : ℚ) • (X * S ^ 2)) := by abel
      _ = S ^ 2 - 1 := by rw [h]
  rw [← h2, smul_smul]
  norm_num

private lemma coeff_X_mul_D (f : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * D f) = (k : ℚ) * coeff k f := by
  cases k with
  | zero => simp [coeff_X_mul_zero]
  | succ k => simp [coeff_X_mul_succ, coeff_D]

private lemma coeff_S_pow_step (r k : ℕ) :
    coeff k (S ^ (r + 3)) = (1 + (2 / ((r + 1 : ℕ) : ℚ)) * (k : ℚ)) * coeff k (S ^ (r + 1)) := by
  have h1 : (1 - (4 : ℚ) • X) * D (S ^ (r + 1)) = (2 * ((r + 1 : ℕ) : ℚ)) • S ^ (r + 1) := by
    rw [D_pow_succ, mul_smul_comm]
    calc ((r + 1 : ℕ) : ℚ) • ((1 - (4 : ℚ) • X) * (S ^ r * D S))
        = ((r + 1 : ℕ) : ℚ) • (S ^ r * ((1 - (4 : ℚ) • X) * D S)) := by
          congr 1; ring
      _ = ((r + 1 : ℕ) : ℚ) • (S ^ r * ((2 : ℚ) • S)) := by rw [one_sub_four_X_mul_D_S]
      _ = (2 * ((r + 1 : ℕ) : ℚ)) • S ^ (r + 1) := by
          rw [mul_smul_comm, smul_smul, ← pow_succ, mul_comm]
  have h2 : D (S ^ (r + 1)) = (2 * ((r + 1 : ℕ) : ℚ)) • S ^ (r + 3) := by
    calc D (S ^ (r + 1)) = 1 * D (S ^ (r + 1)) := (one_mul _).symm
      _ = (S ^ 2 * (1 - (4 : ℚ) • X)) * D (S ^ (r + 1)) := by rw [S_sq_mul_one_sub_four_X]
      _ = S ^ 2 * ((1 - (4 : ℚ) • X) * D (S ^ (r + 1))) := by rw [mul_assoc]
      _ = S ^ 2 * ((2 * ((r + 1 : ℕ) : ℚ)) • S ^ (r + 1)) := by rw [h1]
      _ = (2 * ((r + 1 : ℕ) : ℚ)) • S ^ (r + 3) := by
          rw [mul_smul_comm, ← pow_add, show 2 + (r + 1) = r + 3 by omega]
  have h3 : X * D (S ^ (r + 1)) = (((r + 1 : ℕ) : ℚ) / 2) • (S ^ (r + 3) - S ^ (r + 1)) := by
    rw [h2, mul_smul_comm]
    have hpow : X * S ^ (r + 3) = (X * S ^ 2) * S ^ (r + 1) := by
      rw [mul_assoc, ← pow_add, show 2 + (r + 1) = r + 3 by omega]
    rw [hpow, X_mul_S_sq, smul_mul_assoc, smul_smul, sub_mul, one_mul, ← pow_add,
      show 2 + (r + 1) = r + 3 by omega]
    congr 1
    ring
  have hk := congrArg (coeff k) h3
  rw [coeff_X_mul_D, map_smul, map_sub, smul_eq_mul] at hk
  have hr : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hr] at hk ⊢
  linarith

private lemma odd_pow_S_form (t : ℕ) :
    ∃ p : Polynomial ℚ, (∀ e, t < e → p.coeff e = 0) ∧
      ∀ k, coeff k (S ^ (2 * t + 1)) = p.eval (k : ℚ) * (Nat.choose (2 * k) k : ℚ) := by
  induction t with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · intro e he
      rw [Polynomial.coeff_one]
      simp [Nat.ne_of_gt he]
    · intro k
      simp [pow_one, coeff_S]
  | succ t ih =>
    obtain ⟨p, hdeg, heval⟩ := ih
    let lin : Polynomial ℚ := Polynomial.C 1 + Polynomial.C (2 / ((2 * t + 1 : ℕ) : ℚ)) * Polynomial.X
    refine ⟨lin * p, ?_, ?_⟩
    · intro e he
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 ≤ 1
      · have hx2 : t < x.2 := by omega
        rw [hdeg x.2 hx2, mul_zero]
      · have hlin : lin.coeff x.1 = 0 := by
          simp only [lin, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
          have h0 : x.1 ≠ 0 := by omega
          have h1 : x.1 ≠ 1 := by omega
          simp [h0, h1]
        rw [hlin, zero_mul]
    · intro k
      have hstep := coeff_S_pow_step (2 * t) k
      rw [show 2 * (t + 1) + 1 = 2 * t + 3 by omega, hstep, heval k]
      simp only [lin, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      ring

private lemma even_pow_S_form (t : ℕ) :
    ∃ q : Polynomial ℚ, (∀ e, t < e → q.coeff e = 0) ∧
      ∀ k, coeff k (S ^ (2 * t + 2)) = q.eval (k : ℚ) * (4 : ℚ) ^ k := by
  induction t with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · intro e he
      rw [Polynomial.coeff_one]
      simp [Nat.ne_of_gt he]
    · intro k
      simp [coeff_S_sq]
  | succ t ih =>
    obtain ⟨q, hdeg, heval⟩ := ih
    let lin : Polynomial ℚ := Polynomial.C 1 + Polynomial.C (2 / ((2 * t + 2 : ℕ) : ℚ)) * Polynomial.X
    refine ⟨lin * q, ?_, ?_⟩
    · intro e he
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 ≤ 1
      · have hx2 : t < x.2 := by omega
        rw [hdeg x.2 hx2, mul_zero]
      · have hlin : lin.coeff x.1 = 0 := by
          simp only [lin, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
          have h0 : x.1 ≠ 0 := by omega
          have h1 : x.1 ≠ 1 := by omega
          simp [h0, h1]
        rw [hlin, zero_mul]
    · intro k
      have hstep := coeff_S_pow_step (2 * t + 1) k
      rw [show 2 * (t + 1) + 2 = (2 * t + 1) + 3 by omega, hstep]
      rw [show (2 * t + 1) + 1 = 2 * t + 2 by omega, heval k]
      simp only [lin, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      ring

private def catNum : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    ∑ v ∈ (Finset.HasAntidiagonal.antidiagonal n).attach, catNum v.val.1 * catNum v.val.2
termination_by k => k
decreasing_by
  all_goals have h := Finset.HasAntidiagonal.mem_antidiagonal.mp v.property; omega

private lemma catNum_succ (n : ℕ) :
    catNum (n + 1) = ∑ v ∈ Finset.HasAntidiagonal.antidiagonal n, catNum v.1 * catNum v.2 := by
  rw [catNum, Finset.sum_attach (f := fun v : ℕ × ℕ => catNum v.1 * catNum v.2)]

private noncomputable def C : PowerSeries ℚ :=
  PowerSeries.mk fun k => (catNum k : ℚ)

private lemma coeff_C (k : ℕ) : coeff k C = (catNum k : ℚ) := by
  simp [C]

private lemma C_eq : C = 1 + X * C ^ 2 := by
  ext n
  cases n with
  | zero => simp [C, catNum, coeff_X_mul_zero]
  | succ n =>
    rw [coeff_C, catNum_succ, map_add, coeff_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    rw [coeff_X_mul_succ, sq, coeff_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [coeff_C]

private lemma S_mul_one_sub_two_X_C : S * (1 - (2 : ℚ) • (X * C)) = 1 := by
  have hsq1 : (1 - (2 : ℚ) • (X * C)) ^ 2 = 1 - (4 : ℚ) • X := by
    have hXC2 : X * C ^ 2 = C - 1 := by
      have := C_eq
      exact eq_sub_of_add_eq' this.symm
    have h1 : ((2 : ℚ) • (X * C)) ^ 2 = (4 : ℚ) • (X * (X * C ^ 2)) := by
      rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul]
      have h4 : (2 : ℚ) * 2 = 4 := by norm_num
      rw [h4]
      congr 1
      ring
    have h2 : (2 : PowerSeries ℚ) * ((2 : ℚ) • (X * C)) = (4 : ℚ) • (X * C) := by
      rw [show (2 : PowerSeries ℚ) = (2 : ℚ) • (1 : PowerSeries ℚ) by
        rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul, one_add_one_eq_two]]
      rw [smul_mul_assoc, one_mul, smul_smul]
      norm_num
    calc (1 - (2 : ℚ) • (X * C)) ^ 2
        = 1 - (4 : ℚ) • (X * C) + ((2 : ℚ) • (X * C)) ^ 2 := by
          rw [sub_sq, one_pow, mul_one, h2]
      _ = 1 - (4 : ℚ) • (X * C) + (4 : ℚ) • (X * (C - 1)) := by rw [h1, hXC2]
      _ = 1 - (4 : ℚ) • X := by
          rw [mul_sub, mul_one, smul_sub]
          abel
  have hsq : (S * (1 - (2 : ℚ) • (X * C))) ^ 2 = 1 := by
    rw [mul_pow, hsq1, S_sq_mul_one_sub_four_X]
  set U := S * (1 - (2 : ℚ) • (X * C))
  have hfac : (U - 1) * (U + 1) = 0 := by
    calc (U - 1) * (U + 1) = U ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hc := congrArg constantCoeff h
    have hU : constantCoeff U = 1 := by
      have hS0 : constantCoeff S = 1 := by simp [S]
      simp [U, hS0]
    rw [map_add, map_one, map_zero, hU] at hc
    norm_num at hc

private lemma S_mul_X_mul_C : S * X * C = (1 / 2 : ℚ) • (S - 1) := by
  have h := S_mul_one_sub_two_X_C
  rw [mul_sub, mul_one, mul_smul_comm] at h
  have h2 : (2 : ℚ) • (S * X * C) = S - 1 := by
    have ha : S * (X * C) = S * X * C := (mul_assoc _ _ _).symm
    rw [ha] at h
    calc (2 : ℚ) • (S * X * C) = S - (S - (2 : ℚ) • (S * X * C)) := by abel
      _ = S - 1 := by rw [h]
  rw [← h2, smul_smul]
  norm_num

private noncomputable def F (u : ℕ → ℕ) (i j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (OMA.S_oeis_a398542.count u i j k : ℚ)

private lemma coeff_F (u : ℕ → ℕ) (i j k : ℕ) :
    coeff k (F u i j) = (OMA.S_oeis_a398542.count u i j k : ℚ) := by
  simp [F]

private lemma count_diag (u : ℕ → ℕ) (hu : ∀ h, h ≤ u h) (i : ℕ) :
    ∀ k : ℕ, OMA.S_oeis_a398542.count u i i k = catNum k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [OMA.S_oeis_a398542.count, catNum]
    | succ n =>
      rw [OMA.S_oeis_a398542.count, catNum_succ]
      rw [Finset.Icc_self, Finset.sum_singleton]
      rw [Finset.sum_attach (f := fun v : ℕ × ℕ =>
        OMA.S_oeis_a398542.count u i i v.1 * OMA.S_oeis_a398542.count u i (min i (u i)) v.2)]
      rw [min_eq_left (hu i)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
      rw [ih v.1 (by omega), ih v.2 (by omega)]

private lemma F_diag (u : ℕ → ℕ) (hu : ∀ h, h ≤ u h) (i : ℕ) : F u i i = C := by
  ext k
  simp [coeff_F, coeff_C, count_diag u hu i k]

private lemma F_eq_one_add (u : ℕ → ℕ) (i j : ℕ) :
    F u i j = 1 + X * ∑ h ∈ Finset.Icc i j, F u i h * F u h (min j (u h)) := by
  ext k
  cases k with
  | zero =>
    simp [coeff_F, OMA.S_oeis_a398542.count]
  | succ n =>
    rw [coeff_F, OMA.S_oeis_a398542.count, map_add, coeff_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    rw [coeff_X_mul_succ, map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_attach (f := fun v : ℕ × ℕ =>
      OMA.S_oeis_a398542.count u i h v.1 * OMA.S_oeis_a398542.count u h (min j (u h)) v.2)]
    rw [coeff_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [coeff_F]

private lemma sum_Icc_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {i j : ℕ} (hij : i < j) :
    ∑ h ∈ Finset.Icc i j, f h = f i + f j + ∑ h ∈ Finset.Ioo i j, f h := by
  have h1 : Finset.Icc i j = insert i (Finset.Ioc i j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have h2 : Finset.Ioc i j = insert j (Finset.Ioo i j) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp), add_assoc]

private lemma F_recurrence (u : ℕ → ℕ) (hu : ∀ h, h ≤ u h) {i j : ℕ}
    (hij : i < j) (hju : j ≤ u i) :
    F u i j = S + ∑ h ∈ Finset.Ioo i j, S * X * F u i h * F u h (min j (u h)) := by
  have heq := F_eq_one_add u i j
  rw [sum_Icc_split _ hij] at heq
  rw [F_diag u hu i, min_eq_left hju, min_eq_left (hu j), F_diag u hu j] at heq
  have h1 : (1 - (2 : ℚ) • (X * C)) * F u i j =
      1 + X * ∑ h ∈ Finset.Ioo i j, F u i h * F u h (min j (u h)) := by
    have h2term : (2 : ℚ) • (X * C) * F u i j = X * (C * F u i j) + X * (F u i j * C) := by
      rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul, add_mul]
      ring
    have hmul : X * (C * F u i j + F u i j * C + ∑ h ∈ Finset.Ioo i j, F u i h * F u h (min j (u h))) =
        (2 : ℚ) • (X * C) * F u i j + X * ∑ h ∈ Finset.Ioo i j, F u i h * F u h (min j (u h)) := by
      rw [mul_add, mul_add, h2term]
    rw [hmul] at heq
    rw [sub_mul, one_mul]
    calc F u i j - (2 : ℚ) • (X * C) * F u i j
        = (1 + ((2 : ℚ) • (X * C) * F u i j + X * ∑ h ∈ Finset.Ioo i j, F u i h * F u h (min j (u h)))) -
            (2 : ℚ) • (X * C) * F u i j := by rw [← heq]
      _ = 1 + X * ∑ h ∈ Finset.Ioo i j, F u i h * F u h (min j (u h)) := by abel
  calc F u i j = 1 * F u i j := (one_mul _).symm
    _ = (S * (1 - (2 : ℚ) • (X * C))) * F u i j := by rw [S_mul_one_sub_two_X_C]
    _ = S * ((1 - (2 : ℚ) • (X * C)) * F u i j) := by rw [mul_assoc]
    _ = S * (1 + X * ∑ h ∈ Finset.Ioo i j, F u i h * F u h (min j (u h))) := by rw [h1]
    _ = S + ∑ h ∈ Finset.Ioo i j, S * X * F u i h * F u h (min j (u h)) := by
        rw [mul_add, mul_one, ← mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        ring

private lemma coeff_mul_zero_of_bound {P Q : Polynomial ℚ} {a b : ℕ}
    (hP : ∀ e, a ≤ e → P.coeff e = 0) (hQ : ∀ e, b ≤ e → Q.coeff e = 0)
    {e : ℕ} (he : a + b ≤ e + 1) (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    (P * Q).coeff e = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : a ≤ x.1
  · rw [hP x.1 h1, zero_mul]
  · have h2 : b ≤ x.2 := by omega
    rw [hQ x.2 h2, mul_zero]

private lemma F_poly_in_S (u : ℕ → ℕ) (hu : ∀ h, h ≤ u h) :
    ∀ L : ℕ, 1 ≤ L → ∀ i j : ℕ, j - i = L → i < j → j ≤ u i →
      ∃ P : Polynomial ℚ, P.coeff 0 = 0 ∧ (∀ e, 2 * L ≤ e → P.coeff e = 0) ∧
        F u i j = Polynomial.aeval S P := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro hL i j hji hij hju
    have hterm : ∀ h ∈ Finset.Ioo i j,
        ∃ Ph : Polynomial ℚ, Ph.coeff 0 = 0 ∧ (∀ e, 2 * L ≤ e → Ph.coeff e = 0) ∧
          S * X * F u i h * F u h (min j (u h)) = Polynomial.aeval S Ph := by
      intro h hh
      obtain ⟨hih, hhj⟩ := Finset.mem_Ioo.mp hh
      have hL1 : 1 ≤ h - i := by omega
      have hL1lt : h - i < L := by omega
      have hhu : h ≤ u i := by omega
      obtain ⟨P1, hP10, hP1deg, hF1⟩ := ih (h - i) hL1lt hL1 i h rfl hih hhu
      set r := min j (u h)
      have hhr : h ≤ r := le_min (le_of_lt hhj) (hu h)
      by_cases heq : r = h
      · have hF2 : F u h r = C := by rw [heq]; exact F_diag u hu h
        let Ph : Polynomial ℚ := (1 / 2 : ℚ) • ((Polynomial.X - 1) * P1)
        refine ⟨Ph, ?_, ?_, ?_⟩
        · simp [Ph, Polynomial.coeff_sub, hP10]
        · intro e he
          simp only [Ph, Polynomial.coeff_smul, smul_eq_mul]
          have hxm : ((Polynomial.X - 1) * P1).coeff e = 0 := by
            rw [sub_mul, one_mul, Polynomial.coeff_sub]
            have he2 : 2 * (h - i) ≤ e := by omega
            rw [hP1deg e he2, sub_zero]
            cases e with
            | zero => simp
            | succ e =>
              rw [Polynomial.coeff_X_mul]
              exact hP1deg e (by omega)
          rw [hxm, mul_zero]
        · rw [hF1, hF2]
          have hrearr : S * X * Polynomial.aeval S P1 * C = (S * X * C) * Polynomial.aeval S P1 := by ring
          rw [hrearr, S_mul_X_mul_C]
          simp [Ph, map_smul, map_mul, map_sub]
      · have hhrlt : h < r := lt_of_le_of_ne hhr (Ne.symm heq)
        have hL2 : 1 ≤ r - h := by omega
        have hL2lt : r - h < L := by
          have : r ≤ j := min_le_left _ _
          omega
        have hru : r ≤ u h := min_le_right _ _
        obtain ⟨P2, hP20, hP2deg, hF2⟩ := ih (r - h) hL2lt hL2 h r rfl hhrlt hru
        let Q1 := P1.divX
        let Q2 := P2.divX
        have hP1X : P1 = Polynomial.X * Q1 := by
          have h := Polynomial.X_mul_divX_add P1
          rw [hP10, map_zero, add_zero] at h
          exact h.symm
        have hP2X : P2 = Polynomial.X * Q2 := by
          have h := Polynomial.X_mul_divX_add P2
          rw [hP20, map_zero, add_zero] at h
          exact h.symm
        have hQ1deg : ∀ e, 2 * (h - i) - 1 ≤ e → Q1.coeff e = 0 := by
          intro e he
          rw [Polynomial.coeff_divX]
          exact hP1deg (e + 1) (by omega)
        have hQ2deg : ∀ e, 2 * (r - h) - 1 ≤ e → Q2.coeff e = 0 := by
          intro e he
          rw [Polynomial.coeff_divX]
          exact hP2deg (e + 1) (by omega)
        let Ph : Polynomial ℚ := (1 / 4 : ℚ) • (Polynomial.X * ((Polynomial.X ^ 2 - 1) * (Q1 * Q2)))
        refine ⟨Ph, ?_, ?_, ?_⟩
        · simp [Ph]
        · intro e he
          simp only [Ph, Polynomial.coeff_smul, smul_eq_mul]
          have hQ12 : ∀ e', 2 * L - 3 ≤ e' → (Q1 * Q2).coeff e' = 0 := by
            intro e' he'
            have hrj : r ≤ j := min_le_left _ _
            have hsumL : (2 * (h - i) - 1) + (2 * (r - h) - 1) ≤ e' + 1 := by omega
            exact coeff_mul_zero_of_bound hQ1deg hQ2deg hsumL (by omega) (by omega)
          have hmul : (Polynomial.X * ((Polynomial.X ^ 2 - 1) * (Q1 * Q2))).coeff e = 0 := by
            cases e with
            | zero => simp
            | succ e =>
              rw [Polynomial.coeff_X_mul, sub_mul, one_mul, Polynomial.coeff_sub]
              have hsub2 : (Q1 * Q2).coeff e = 0 := hQ12 e (by omega)
              rw [hsub2, sub_zero, sq, mul_assoc]
              cases e with
              | zero => simp
              | succ e =>
                rw [Polynomial.coeff_X_mul]
                cases e with
                | zero => simp
                | succ e =>
                  rw [Polynomial.coeff_X_mul]
                  exact hQ12 e (by omega)
          rw [hmul, mul_zero]
        · rw [hF1, hF2, hP1X, hP2X]
          simp only [Ph, map_smul, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X]
          have hrearr :
              S * X * (S * Polynomial.aeval S Q1) * (S * Polynomial.aeval S Q2) =
              S * ((X * S ^ 2) * (Polynomial.aeval S Q1 * Polynomial.aeval S Q2)) := by ring
          rw [hrearr, X_mul_S_sq]
          rw [smul_mul_assoc, mul_smul_comm]
    choose Pfun hPfun using hterm
    let Ptot : Polynomial ℚ := Polynomial.X + ∑ h ∈ (Finset.Ioo i j).attach, Pfun h.1 h.2
    refine ⟨Ptot, ?_, ?_, ?_⟩
    · simp only [Ptot, Polynomial.coeff_add, Polynomial.coeff_X_zero, zero_add,
        Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun h _ => (hPfun h.1 h.2).1
    · intro e he
      simp only [Ptot, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
      have hXe : (Polynomial.X : Polynomial ℚ).coeff e = 0 := by
        rw [Polynomial.coeff_X]
        simp [show 1 ≠ e by omega]
      rw [hXe, zero_add]
      exact Finset.sum_eq_zero fun h _ => (hPfun h.1 h.2).2.1 e he
    · rw [F_recurrence u hu hij hju]
      simp only [Ptot, map_add, Polynomial.aeval_X, map_sum]
      congr 1
      rw [← Finset.sum_attach (s := Finset.Ioo i j)
        (f := fun h => S * X * F u i h * F u h (min j (u h)))]
      refine Finset.sum_congr rfl fun h _ => (hPfun h.1 h.2).2.2

private lemma poly_in_S_to_pq (m : ℕ) (_hm : 1 ≤ m) (P : Polynomial ℚ)
    (hP0 : P.coeff 0 = 0) (hPdeg : ∀ e, 2 * m ≤ e → P.coeff e = 0) :
    ∃ p q : Polynomial ℚ,
      (∀ e, m ≤ e → p.coeff e = 0) ∧
      (∀ e, m ≤ e + 1 → q.coeff e = 0) ∧
      ∀ k, coeff k (Polynomial.aeval S P) =
        p.eval (k : ℚ) * (Nat.choose (2 * k) k : ℚ) + q.eval (k : ℚ) * (4 : ℚ) ^ k := by
  have hPeq : P = ∑ r ∈ Finset.Ico 1 (2 * m), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
    ext e
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases he0 : e = 0
    · subst he0
      rw [hP0]
      symm
      exact Finset.sum_eq_zero fun r hr => by
        have := (Finset.mem_Ico.mp hr).1
        simp [show 0 ≠ r by omega]
    · by_cases hem : e < 2 * m
      · rw [Finset.sum_eq_single e]
        · simp
        · intro r _ hre; simp [hre.symm]
        · intro hemem; exfalso; exact hemem (Finset.mem_Ico.mpr ⟨by omega, hem⟩)
      · rw [hPdeg e (by omega)]
        symm
        exact Finset.sum_eq_zero fun r hr => by
          have := (Finset.mem_Ico.mp hr).2
          simp [show e ≠ r by omega]
  have haeval : Polynomial.aeval S P = ∑ r ∈ Finset.Ico 1 (2 * m), (P.coeff r) • S ^ r := by
    conv_lhs => rw [hPeq]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hterm : ∀ r ∈ Finset.Ico 1 (2 * m),
      ∃ p q : Polynomial ℚ,
        (∀ e, m ≤ e → p.coeff e = 0) ∧
        (∀ e, m ≤ e + 1 → q.coeff e = 0) ∧
        ∀ k, coeff k ((P.coeff r) • S ^ r) =
          p.eval (k : ℚ) * (Nat.choose (2 * k) k : ℚ) + q.eval (k : ℚ) * (4 : ℚ) ^ k := by
    intro r hr
    obtain ⟨hr1, hrm⟩ := Finset.mem_Ico.mp hr
    by_cases hodd : r % 2 = 1
    · set t := r / 2
      have hrt : r = 2 * t + 1 := by omega
      obtain ⟨p, hpdeg, hpeval⟩ := odd_pow_S_form t
      refine ⟨Polynomial.C (P.coeff r) * p, 0, ?_, ?_, ?_⟩
      · intro e he
        rw [Polynomial.coeff_C_mul, hpdeg e (by omega), mul_zero]
      · intro e _; simp
      · intro k
        rw [map_smul, smul_eq_mul, hrt, hpeval k]
        simp [mul_assoc]
    · set t := r / 2 - 1
      have hrt : r = 2 * t + 2 := by omega
      obtain ⟨q, hqdeg, hqeval⟩ := even_pow_S_form t
      refine ⟨0, Polynomial.C (P.coeff r) * q, ?_, ?_, ?_⟩
      · intro e _; simp
      · intro e he
        rw [Polynomial.coeff_C_mul, hqdeg e (by omega), mul_zero]
      · intro k
        rw [map_smul, smul_eq_mul, hrt, hqeval k]
        simp [mul_assoc]
  choose pfun qfun hpq using hterm
  refine ⟨∑ r ∈ (Finset.Ico 1 (2 * m)).attach, pfun r.1 r.2,
          ∑ r ∈ (Finset.Ico 1 (2 * m)).attach, qfun r.1 r.2, ?_, ?_, ?_⟩
  · intro e he
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun r _ => (hpq r.1 r.2).1 e he
  · intro e he
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun r _ => (hpq r.1 r.2).2.1 e he
  · intro k
    rw [haeval, map_sum, ← Finset.sum_attach (s := Finset.Ico 1 (2 * m))]
    simp only [Polynomial.eval_finsetSum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => (hpq r.1 r.2).2.2 k

private lemma cutoff_ge (b : List ℕ) (h : ℕ) : h ≤ OMA.S_oeis_a398542.cutoff b h :=
  Nat.le_add_right _ _

private lemma cutoff_zero (b : List ℕ) : OMA.S_oeis_a398542.cutoff b 0 = b.length := by
  simp [OMA.S_oeis_a398542.cutoff]

end OMA.Proof_oeis_a398542

theorem OMA.solution : type_of% @OMA.S_oeis_a398542.main := by
  intro b hb _ _
  have hu : ∀ h, h ≤ OMA.S_oeis_a398542.cutoff b h := OMA.Proof_oeis_a398542.cutoff_ge b
  have hu0 : b.length ≤ OMA.S_oeis_a398542.cutoff b 0 := by
    rw [OMA.Proof_oeis_a398542.cutoff_zero]
  obtain ⟨P, hP0, hPdeg, hF⟩ :=
    OMA.Proof_oeis_a398542.F_poly_in_S (OMA.S_oeis_a398542.cutoff b) hu
      b.length hb 0 b.length (by omega) (by omega) hu0
  obtain ⟨p, q, hp, hq, heval⟩ :=
    OMA.Proof_oeis_a398542.poly_in_S_to_pq b.length hb P hP0 hPdeg
  refine ⟨p, q, hp, hq, fun k => ?_⟩
  have hk := congrArg (PowerSeries.coeff k) hF
  rw [OMA.Proof_oeis_a398542.coeff_F] at hk
  simpa [OMA.S_oeis_a398542.d, hk] using heval k
