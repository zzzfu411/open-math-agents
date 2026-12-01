import OMAStatements.S_oeis_a284849
import Mathlib

open Complex Real Polynomial Metric Set Filter Topology
open scoped Nat

namespace OMA.S_oeis_a284849_proof

/-! ### Part 1: Cauchy estimate for Bernoulli polynomials -/

/-- `2 * π * I` as a single abbreviation to keep negation syntax uniform. -/
noncomputable abbrev p2pi : ℂ := 2 * (π : ℂ) * I

/-- Complex evaluation of the `n`-th Bernoulli polynomial. -/
noncomputable def B_c (n : ℕ) (z : ℂ) : ℂ :=
  ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval z

/-- `(exp t - 1) / t`, extended by `1` at `0`. -/
noncomputable def eSlope (t : ℂ) : ℂ :=
  dslope (fun w : ℂ => Complex.exp w - 1) 0 t

lemma differentiable_eSlope : Differentiable ℂ eSlope := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => Complex.exp w - 1) univ :=
    (Complex.differentiable_exp.sub (differentiable_const 1)).differentiableOn
  exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hd)

lemma eSlope_zero : eSlope 0 = 1 := by
  rw [eSlope, dslope_same]
  have h : HasDerivAt (fun w : ℂ => Complex.exp w - 1) (Complex.exp 0 - 0) 0 :=
    (Complex.hasDerivAt_exp 0).sub (hasDerivAt_const 0 (1 : ℂ))
  have hd := h.deriv
  change deriv (fun w : ℂ => Complex.exp w - 1) 0 = Complex.exp 0 - 0 at hd
  rw [hd]
  simp

lemma mul_eSlope (t : ℂ) : t * eSlope t = Complex.exp t - 1 := by
  have h := sub_smul_dslope (fun w : ℂ => Complex.exp w - 1) 0 t
  simpa [eSlope] using h

lemma norm_p2pi : ‖p2pi‖ = 2 * π := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  simp [p2pi, Complex.norm_real, abs_of_pos hpi]

lemma p2pi_ne_zero : p2pi ≠ 0 := by
  intro h
  have := norm_p2pi
  rw [h, norm_zero] at this
  linarith [Real.pi_pos]

lemma eSlope_ne_zero_of_norm_le {t : ℂ} (ht : ‖t‖ ≤ 3 * π)
    (h1 : t ≠ p2pi) (h2 : t ≠ -p2pi) : eSlope t ≠ 0 := by
  by_cases ht0 : t = 0
  · subst ht0; rw [eSlope_zero]; exact one_ne_zero
  intro hzero
  have hexp : Complex.exp t = 1 := by
    have := mul_eSlope t
    rw [hzero, mul_zero] at this
    exact sub_eq_zero.mp this.symm
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hnorm : ‖t‖ = |(k : ℝ)| * (2 * π) := by
    rw [hk]
    have hmul : (k : ℂ) * (2 * (π : ℂ) * I) = (k : ℂ) * p2pi := rfl
    rw [hmul, norm_mul, norm_p2pi, Complex.norm_intCast]
  rw [hnorm] at ht
  have hk_lt : |(k : ℝ)| < 2 := by nlinarith
  have hk_int : |k| < 2 := by exact_mod_cast hk_lt
  have hk_le : -1 ≤ k ∧ k ≤ 1 := by
    have h1' := abs_lt.mp hk_int
    omega
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · apply h2; rw [hk]; simp [p2pi]
  · apply ht0; rw [hk]; simp
  · apply h1; rw [hk]; simp [p2pi]

lemma eSlope_ne_zero_of_norm_lt {t : ℂ} (ht : ‖t‖ < 2 * π) : eSlope t ≠ 0 := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  refine eSlope_ne_zero_of_norm_le (by linarith) ?_ ?_
  · intro h; rw [h, norm_p2pi] at ht; linarith
  · intro h; rw [h, norm_neg, norm_p2pi] at ht; linarith

/-- The exponential generating function `exp (z * t) / eSlope t`. -/
noncomputable def fGen (z t : ℂ) : ℂ :=
  Complex.exp (z * t) / eSlope t

lemma fGen_differentiableOn (z : ℂ) :
    DifferentiableOn ℂ (fGen z) (ball 0 (2 * π)) := by
  intro t ht
  have hnorm : ‖t‖ < 2 * π := by simpa [mem_ball_zero_iff] using ht
  exact ((Complex.differentiable_exp.comp
    ((differentiable_const z).mul differentiable_id)).differentiableAt.div
    differentiable_eSlope.differentiableAt
    (eSlope_ne_zero_of_norm_lt hnorm)).differentiableWithinAt

lemma fGen_mul_exp_sub_one (z t : ℂ) (ht : ‖t‖ < 2 * π) :
    fGen z t * (Complex.exp t - 1) = t * Complex.exp (z * t) := by
  rw [← mul_eSlope t, fGen]
  have hne : eSlope t ≠ 0 := eSlope_ne_zero_of_norm_lt ht
  field_simp [hne]

lemma iteratedDeriv_exp_mul (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => Complex.exp (z * t)) = fun t => z ^ n * Complex.exp (z * t) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have h : HasDerivAt (fun w : ℂ => z ^ n * Complex.exp (z * w))
        (z ^ n * (Complex.exp (z * t) * (z * 1))) t := by
      refine HasDerivAt.const_mul (z ^ n) ?_
      exact (Complex.hasDerivAt_exp (z * t)).comp t ((hasDerivAt_id t).const_mul z)
    rw [h.deriv]; ring

lemma iteratedDeriv_exp_sub_one_zero (m : ℕ) :
    iteratedDeriv m (fun t : ℂ => Complex.exp t - 1) 0 = if m = 0 then 0 else 1 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun t : ℂ => Complex.exp t - 1) = Complex.exp := by
      ext t
      have h := (Complex.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℂ))
      have hd := h.deriv
      change deriv (fun w : ℂ => Complex.exp w - 1) t = Complex.exp t - 0 at hd
      simp [hd]
    rw [hderiv]
    have hexp : iteratedDeriv m Complex.exp = Complex.exp := by
      simpa using iteratedDeriv_exp_mul 1 m
    simp [hexp]

lemma iteratedDeriv_id_mul_exp_zero (z : ℂ) (n : ℕ) :
    iteratedDeriv (n + 1) (fun t : ℂ => t * Complex.exp (z * t)) 0 = (n + 1 : ℂ) * z ^ n := by
  have hid : ContDiffAt ℂ (n + 1) (fun t : ℂ => t) 0 := contDiffAt_id
  have hexp : ContDiffAt ℂ (n + 1) (fun t : ℂ => Complex.exp (z * t)) 0 :=
    (Complex.differentiable_exp.comp
      ((differentiable_const z).mul differentiable_id)).contDiff.contDiffAt
  change iteratedDeriv (n + 1) ((fun t : ℂ => t) * (fun t : ℂ => Complex.exp (z * t))) 0 = _
  rw [iteratedDeriv_mul hid hexp]
  rw [Finset.sum_range_succ']
  simp only [iteratedDeriv_zero, zero_mul, Nat.choose_zero_right, Nat.cast_one, one_mul,
    add_zero]
  rw [Finset.sum_range_succ']
  have h0 : ∀ k ∈ Finset.range n,
      ((n + 1).choose (k + 1 + 1) : ℂ) * iteratedDeriv (k + 1 + 1) (fun t : ℂ => t) 0 *
        iteratedDeriv (n + 1 - (k + 1 + 1)) (fun t : ℂ => Complex.exp (z * t)) 0 = 0 := by
    intro k _
    have hd2 : iteratedDeriv (k + 1 + 1) (fun t : ℂ => t) 0 = 0 := by
      rw [iteratedDeriv_succ', show deriv (fun t : ℂ => t) = fun _ => (1 : ℂ) from by ext; simp]
      rw [iteratedDeriv_succ',
        show deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => (0 : ℂ) from by ext; simp]
      simp
    rw [hd2]; ring
  rw [Finset.sum_eq_zero h0, zero_add]
  have hd1 : iteratedDeriv 1 (fun t : ℂ => t) 0 = 1 := by
    rw [iteratedDeriv_one]; simp
  rw [hd1, iteratedDeriv_exp_mul]
  simp

lemma sum_bernoulli_c (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℂ) * B_c k z = (n + 1 : ℂ) * z ^ n := by
  have hq := Polynomial.sum_bernoulli n
  have hc := congr_arg (Polynomial.aeval z) hq
  simp only [map_sum, map_smul, Polynomial.aeval_monomial] at hc
  have hrew : ∀ k, (Polynomial.aeval z) (Polynomial.bernoulli k) = B_c k z := fun k => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, B_c]
  simpa [hrew, Algebra.smul_def, Nat.cast_add, Nat.cast_one] using hc

lemma iteratedDeriv_fGen_zero (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fGen z) 0 = B_c n z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hball : ball (0 : ℂ) (2 * π) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    have hfg_eq : (fun t : ℂ => fGen z t * (Complex.exp t - 1)) =ᶠ[𝓝 0]
        (fun t : ℂ => t * Complex.exp (z * t)) := by
      filter_upwards [hball] with t ht
      exact fGen_mul_exp_sub_one z t (by simpa [mem_ball_zero_iff] using ht)
    have h_lhs : iteratedDeriv (n + 1)
        ((fGen z) * (fun t : ℂ => Complex.exp t - 1)) 0 = (n + 1 : ℂ) * z ^ n := by
      change iteratedDeriv (n + 1) (fun t : ℂ => fGen z t * (Complex.exp t - 1)) 0 = _
      rw [hfg_eq.iteratedDeriv_eq (n + 1), iteratedDeriv_id_mul_exp_zero]
    have hf_cd : ContDiffAt ℂ (n + 1) (fGen z) 0 :=
      ((fGen_differentiableOn z).contDiffOn isOpen_ball).contDiffAt hball
    have he_cd : ContDiffAt ℂ (n + 1) (fun t : ℂ => Complex.exp t - 1) 0 :=
      (Complex.differentiable_exp.sub (differentiable_const 1)).contDiff.contDiffAt
    rw [iteratedDeriv_mul hf_cd he_cd] at h_lhs
    rw [Finset.sum_range_succ] at h_lhs
    simp only [Nat.sub_self, iteratedDeriv_exp_sub_one_zero, ↓reduceIte, mul_zero,
      add_zero] at h_lhs
    have h_simp : ∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose k : ℂ) * iteratedDeriv k (fGen z) 0 *
          (if n + 1 - k = 0 then (0 : ℂ) else 1) =
        ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℂ) * iteratedDeriv k (fGen z) 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : n + 1 - k ≠ 0 := by
        have := Finset.mem_range.mp hk; omega
      rw [if_neg hk', mul_one]
    rw [h_simp, Finset.sum_range_succ] at h_lhs
    have h_sum_eq : ∑ k ∈ Finset.range n, ((n + 1).choose k : ℂ) * iteratedDeriv k (fGen z) 0 =
        ∑ k ∈ Finset.range n, ((n + 1).choose k : ℂ) * B_c k z := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ih k (Finset.mem_range.mp hk)]
    rw [h_sum_eq] at h_lhs
    have h_bern := sum_bernoulli_c n z
    rw [Finset.sum_range_succ] at h_bern
    have h_eq : ((n + 1).choose n : ℂ) * iteratedDeriv n (fGen z) 0 =
        ((n + 1).choose n : ℂ) * B_c n z := by
      linear_combination h_lhs - h_bern
    have hne : ((n + 1).choose n : ℂ) ≠ 0 := by
      rw [Nat.choose_succ_self_right]
      exact_mod_cast Nat.succ_ne_zero n
    exact mul_left_cancel₀ hne h_eq

lemma iteratedDeriv_inv_sub (a : ℂ) (n : ℕ) :
    ∀ t : ℂ, t ≠ a →
      iteratedDeriv n (fun w : ℂ => (w - a)⁻¹) t =
        (-1 : ℂ) ^ n * (n ! : ℂ) * (t - a)⁻¹ ^ (n + 1) := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t hta
    rw [iteratedDeriv_succ]
    have h_ev : iteratedDeriv n (fun w : ℂ => (w - a)⁻¹) =ᶠ[𝓝 t]
        fun w : ℂ => (-1 : ℂ) ^ n * (n ! : ℂ) * (w - a)⁻¹ ^ (n + 1) := by
      filter_upwards [isOpen_ne.mem_nhds hta] with w hw
      exact ih w hw
    rw [h_ev.deriv_eq]
    have hsub : t - a ≠ 0 := sub_ne_zero.mpr hta
    have hd1 : HasDerivAt (fun w : ℂ => (w - a)⁻¹) (-((t - a) ^ 2)⁻¹) t := by
      have h : HasDerivAt (fun w : ℂ => (w - a)⁻¹) (-1 / (t - a) ^ 2) t :=
        ((hasDerivAt_id t).sub_const a).inv hsub
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun w : ℂ => (w - a)⁻¹ ^ (n + 1))
        ((n + 1 : ℂ) * (t - a)⁻¹ ^ n * (-((t - a) ^ 2)⁻¹)) t := by
      exact (hd1.pow (n + 1)).congr_deriv (by simp)
    have hd3 := hd2.const_mul ((-1 : ℂ) ^ n * (n ! : ℂ))
    rw [hd3.deriv, Nat.factorial_succ]
    push_cast
    have : ((t - a) ^ 2)⁻¹ = (t - a)⁻¹ ^ 2 := by rw [inv_pow]
    rw [this]
    ring

/-- The two `dslope` helpers for the poles at `± p2pi`. -/
noncomputable def gPlus (t : ℂ) : ℂ := dslope (fun w : ℂ => Complex.exp w - 1) p2pi t
noncomputable def gMinus (t : ℂ) : ℂ := dslope (fun w : ℂ => Complex.exp w - 1) (-p2pi) t

lemma differentiable_gPlus : Differentiable ℂ gPlus :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
    (Complex.differentiable_exp.sub (differentiable_const 1)).differentiableOn)

lemma differentiable_gMinus : Differentiable ℂ gMinus :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
    (Complex.differentiable_exp.sub (differentiable_const 1)).differentiableOn)

lemma exp_p2pi : Complex.exp p2pi = 1 := Complex.exp_two_pi_mul_I

lemma exp_neg_p2pi : Complex.exp (-p2pi) = 1 := by
  rw [Complex.exp_neg, exp_p2pi, inv_one]

lemma gPlus_at : gPlus p2pi = 1 := by
  rw [gPlus, dslope_same]
  have h := (Complex.hasDerivAt_exp p2pi).sub (hasDerivAt_const p2pi (1 : ℂ))
  have hd := h.deriv
  change deriv (fun w : ℂ => Complex.exp w - 1) p2pi = Complex.exp p2pi - 0 at hd
  rw [hd, sub_zero, exp_p2pi]

lemma gMinus_at : gMinus (-p2pi) = 1 := by
  rw [gMinus, dslope_same]
  have h := (Complex.hasDerivAt_exp (-p2pi)).sub (hasDerivAt_const (-p2pi) (1 : ℂ))
  have hd := h.deriv
  change deriv (fun w : ℂ => Complex.exp w - 1) (-p2pi) = Complex.exp (-p2pi) - 0 at hd
  rw [hd, sub_zero, exp_neg_p2pi]

lemma mul_gPlus (t : ℂ) : (t - p2pi) * gPlus t = Complex.exp t - 1 := by
  have h := sub_smul_dslope (fun w : ℂ => Complex.exp w - 1) p2pi t
  simpa [gPlus, exp_p2pi] using h

lemma mul_gMinus (t : ℂ) : (t + p2pi) * gMinus t = Complex.exp t - 1 := by
  have h := sub_smul_dslope (fun w : ℂ => Complex.exp w - 1) (-p2pi) t
  simpa [gMinus, exp_neg_p2pi, sub_neg_eq_add] using h

lemma gPlus_ne_zero_of_ball {t : ℂ} (ht : t ∈ ball p2pi π) : gPlus t ≠ 0 := by
  by_cases h : t = p2pi
  · subst h; rw [gPlus_at]; exact one_ne_zero
  intro hzero
  have hexp : Complex.exp t = 1 := by
    have := mul_gPlus t
    rw [hzero, mul_zero] at this
    exact sub_eq_zero.mp this.symm
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have hdist : ‖t - p2pi‖ < π := by simpa [mem_ball, dist_eq_norm] using ht
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hnorm : ‖t - p2pi‖ = |(k - 1 : ℝ)| * (2 * π) := by
    have hsub : t - p2pi = ((k - 1 : ℤ) : ℂ) * p2pi := by
      rw [hk]; push_cast; ring
    rw [hsub, norm_mul, norm_p2pi, Complex.norm_intCast]
    push_cast; rfl
  rw [hnorm] at hdist
  have hk1 : |(k - 1 : ℝ)| < 1 := by nlinarith
  have hk_int : |k - 1| < 1 := by exact_mod_cast hk1
  have hk_eq : k = 1 := by
    have h1' := abs_lt.mp hk_int
    omega
  apply h; rw [hk, hk_eq]; simp [p2pi]

lemma gMinus_ne_zero_of_ball {t : ℂ} (ht : t ∈ ball (-p2pi) π) : gMinus t ≠ 0 := by
  by_cases h : t = -p2pi
  · subst h; rw [gMinus_at]; exact one_ne_zero
  intro hzero
  have hexp : Complex.exp t = 1 := by
    have := mul_gMinus t
    rw [hzero, mul_zero] at this
    exact sub_eq_zero.mp this.symm
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have hdist : ‖t - (-p2pi)‖ < π := by simpa [mem_ball, dist_eq_norm] using ht
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hnorm : ‖t - (-p2pi)‖ = |(k + 1 : ℝ)| * (2 * π) := by
    have hsub : t - (-p2pi) = ((k + 1 : ℤ) : ℂ) * p2pi := by
      rw [hk]; push_cast; ring
    rw [hsub, norm_mul, norm_p2pi, Complex.norm_intCast]
    push_cast; rfl
  rw [hnorm] at hdist
  have hk1 : |(k + 1 : ℝ)| < 1 := by nlinarith
  have hk_int : |k + 1| < 1 := by exact_mod_cast hk1
  have hk_eq : k = -1 := by
    have h1' := abs_lt.mp hk_int
    omega
  apply h; rw [hk, hk_eq]; simp [p2pi]

/-- Raw and extended versions of `H(z, t)`. -/
noncomputable def H_raw (z t : ℂ) : ℂ :=
  fGen z t
    - (p2pi * Complex.exp (p2pi * z)) / (t - p2pi)
    - ((-p2pi) * Complex.exp ((-p2pi) * z)) / (t + p2pi)

noncomputable def H_plus (z t : ℂ) : ℂ :=
  dslope (fun w : ℂ => w * Complex.exp (z * w) / gPlus w) p2pi t
    - ((-p2pi) * Complex.exp ((-p2pi) * z)) / (t + p2pi)

noncomputable def H_minus (z t : ℂ) : ℂ :=
  dslope (fun w : ℂ => w * Complex.exp (z * w) / gMinus w) (-p2pi) t
    - (p2pi * Complex.exp (p2pi * z)) / (t - p2pi)

noncomputable def H_ext (z t : ℂ) : ℂ :=
  if t = p2pi then H_plus z t
  else if t = -p2pi then H_minus z t
  else H_raw z t

lemma norm_two_p2pi : ‖p2pi + p2pi‖ = 4 * π := by
  have : p2pi + p2pi = (2 : ℂ) * p2pi := by ring
  rw [this, norm_mul, norm_p2pi]; norm_num; ring

lemma H_ext_eq_H_plus {z t : ℂ} (ht : t ∈ ball p2pi π) :
    H_ext z t = H_plus z t := by
  by_cases h1 : t = p2pi
  · simp [H_ext, h1]
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hdist : ‖t - p2pi‖ < π := by simpa [mem_ball, dist_eq_norm] using ht
  have h2 : t ≠ -p2pi := by
    intro heq
    rw [heq] at hdist
    have h4 : ‖-p2pi - p2pi‖ = 4 * π := by
      rw [show -p2pi - p2pi = -(p2pi + p2pi) by ring, norm_neg, norm_two_p2pi]
    linarith
  have ht0 : t ≠ 0 := by
    intro heq
    rw [heq, zero_sub, norm_neg, norm_p2pi] at hdist
    linarith
  simp only [H_ext, if_neg h1, if_neg h2, H_raw, H_plus]
  congr 1
  rw [dslope_of_ne _ h1, slope_def_field, gPlus_at, div_one]
  have hgp : gPlus t ≠ 0 := gPlus_ne_zero_of_ball ht
  have hes : eSlope t ≠ 0 := by
    intro h0
    have hmul := mul_eSlope t
    rw [h0, mul_zero] at hmul
    have hmul2 := mul_gPlus t
    rw [← hmul] at hmul2
    rcases mul_eq_zero.mp hmul2 with hsub | hg0
    · exact h1 (sub_eq_zero.mp hsub)
    · exact hgp hg0
  have heq_den : (t - p2pi) * gPlus t = t * eSlope t := by
    rw [mul_gPlus, mul_eSlope]
  have hsub_ne : t - p2pi ≠ 0 := sub_ne_zero.mpr h1
  rw [fGen]
  have h1' : Complex.exp (z * t) / eSlope t = t * Complex.exp (z * t) / ((t - p2pi) * gPlus t) := by
    rw [heq_den]; field_simp [ht0, hes]
  rw [h1', show z * p2pi = p2pi * z by ring]
  field_simp [hsub_ne, hgp]

lemma H_ext_eq_H_minus {z t : ℂ} (ht : t ∈ ball (-p2pi) π) :
    H_ext z t = H_minus z t := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hdist : ‖t - (-p2pi)‖ < π := by simpa [mem_ball, dist_eq_norm] using ht
  have h1 : t ≠ p2pi := by
    intro heq
    rw [heq, sub_neg_eq_add, norm_two_p2pi] at hdist
    linarith
  by_cases h2 : t = -p2pi
  · subst h2; simp [H_ext, h1]
  have ht0 : t ≠ 0 := by
    intro heq
    rw [heq, zero_sub, neg_neg, norm_p2pi] at hdist
    linarith
  simp only [H_ext, if_neg h1, if_neg h2, H_raw, H_minus]
  rw [sub_right_comm]
  congr 1
  rw [dslope_of_ne _ h2, slope_def_field, gMinus_at, div_one, sub_neg_eq_add]
  have hgm : gMinus t ≠ 0 := gMinus_ne_zero_of_ball ht
  have hes : eSlope t ≠ 0 := by
    intro h0
    have hmul := mul_eSlope t
    rw [h0, mul_zero] at hmul
    have hmul2 := mul_gMinus t
    rw [← hmul] at hmul2
    rcases mul_eq_zero.mp hmul2 with hadd | hg0
    · exact h2 (eq_neg_of_add_eq_zero_left hadd)
    · exact hgm hg0
  have heq_den : (t + p2pi) * gMinus t = t * eSlope t := by
    rw [mul_gMinus, mul_eSlope]
  have hadd_ne : t + p2pi ≠ 0 := by
    intro h; exact h2 (eq_neg_of_add_eq_zero_left h)
  rw [fGen]
  have h1' : Complex.exp (z * t) / eSlope t = t * Complex.exp (z * t) / ((t + p2pi) * gMinus t) := by
    rw [heq_den]; field_simp [ht0, hes]
  rw [h1', show z * (-p2pi) = (-p2pi) * z by ring]
  field_simp [hadd_ne, hgm]

lemma H_ext_differentiableOn (z : ℂ) :
    DifferentiableOn ℂ (H_ext z) (closedBall 0 (3 * π)) := by
  intro t ht
  have hnorm : ‖t‖ ≤ 3 * π := by simpa [mem_closedBall_zero_iff] using ht
  by_cases h1 : t = p2pi
  · subst h1
    have hmem : ball p2pi π ∈ 𝓝 p2pi := Metric.ball_mem_nhds _ Real.pi_pos
    have h_eq : H_ext z =ᶠ[𝓝 p2pi] H_plus z := by
      filter_upwards [hmem] with w hw; exact H_ext_eq_H_plus hw
    have hd_num : DifferentiableOn ℂ (fun w : ℂ => w * Complex.exp (z * w) / gPlus w)
        (ball p2pi π) := by
      intro w hw
      exact ((differentiableAt_id.mul
        (Complex.differentiable_exp.comp
          ((differentiable_const z).mul differentiable_id)).differentiableAt).div
        differentiable_gPlus.differentiableAt (gPlus_ne_zero_of_ball hw)).differentiableWithinAt
    have hd_ds : DifferentiableAt ℂ
        (dslope (fun w : ℂ => w * Complex.exp (z * w) / gPlus w) p2pi) p2pi :=
      ((Complex.differentiableOn_dslope hmem).mpr hd_num).differentiableAt hmem
    have hadd_ne : p2pi + p2pi ≠ 0 := by
      intro h
      have := norm_two_p2pi
      rw [h, norm_zero] at this
      linarith [Real.pi_pos]
    have hd_term : DifferentiableAt ℂ
        (fun w : ℂ => ((-p2pi) * Complex.exp ((-p2pi) * z)) / (w + p2pi)) p2pi :=
      (differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _)) hadd_ne
    exact ((hd_ds.sub hd_term).congr_of_eventuallyEq h_eq).differentiableWithinAt
  · by_cases h2 : t = -p2pi
    · subst h2
      have hmem : ball (-p2pi) π ∈ 𝓝 (-p2pi) := Metric.ball_mem_nhds _ Real.pi_pos
      have h_eq : H_ext z =ᶠ[𝓝 (-p2pi)] H_minus z := by
        filter_upwards [hmem] with w hw; exact H_ext_eq_H_minus hw
      have hd_num : DifferentiableOn ℂ (fun w : ℂ => w * Complex.exp (z * w) / gMinus w)
          (ball (-p2pi) π) := by
        intro w hw
        exact ((differentiableAt_id.mul
          (Complex.differentiable_exp.comp
            ((differentiable_const z).mul differentiable_id)).differentiableAt).div
          differentiable_gMinus.differentiableAt (gMinus_ne_zero_of_ball hw)).differentiableWithinAt
      have hd_ds : DifferentiableAt ℂ
          (dslope (fun w : ℂ => w * Complex.exp (z * w) / gMinus w) (-p2pi)) (-p2pi) :=
        ((Complex.differentiableOn_dslope hmem).mpr hd_num).differentiableAt hmem
      have hsub_ne : (-p2pi) - p2pi ≠ 0 := by
        intro h
        have h4 : ‖-p2pi - p2pi‖ = 4 * π := by
          rw [show -p2pi - p2pi = -(p2pi + p2pi) by ring, norm_neg, norm_two_p2pi]
        rw [h, norm_zero] at h4
        linarith [Real.pi_pos]
      have hd_term : DifferentiableAt ℂ
          (fun w : ℂ => (p2pi * Complex.exp (p2pi * z)) / (w - p2pi)) (-p2pi) :=
        (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _)) hsub_ne
      exact ((hd_ds.sub hd_term).congr_of_eventuallyEq h_eq).differentiableWithinAt
    · have h_ev : H_ext z =ᶠ[𝓝 t] H_raw z := by
        have hopen : IsOpen ({p2pi, -p2pi}ᶜ : Set ℂ) :=
          (Set.toFinite _).isClosed.isOpen_compl
        have ht_in : t ∈ ({p2pi, -p2pi}ᶜ : Set ℂ) := by simp [h1, h2]
        filter_upwards [hopen.mem_nhds ht_in] with w hw
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw
        simp [H_ext, hw.1, hw.2]
      have hd_raw : DifferentiableAt ℂ (H_raw z) t := by
        have hd_f : DifferentiableAt ℂ (fGen z) t :=
          (Complex.differentiable_exp.comp
            ((differentiable_const z).mul differentiable_id)).differentiableAt.div
            differentiable_eSlope.differentiableAt (eSlope_ne_zero_of_norm_le hnorm h1 h2)
        have hd_1 : DifferentiableAt ℂ
            (fun w : ℂ => (p2pi * Complex.exp (p2pi * z)) / (w - p2pi)) t :=
          (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
            (sub_ne_zero.mpr h1)
        have hd_2 : DifferentiableAt ℂ
            (fun w : ℂ => ((-p2pi) * Complex.exp ((-p2pi) * z)) / (w + p2pi)) t :=
          (differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _))
            (by intro h; exact h2 (eq_neg_of_add_eq_zero_left h))
        exact (hd_f.sub hd_1).sub hd_2
      exact (hd_raw.congr_of_eventuallyEq h_ev).differentiableWithinAt

lemma iteratedDeriv_H_ext_zero (z : ℂ) (n : ℕ) :
    iteratedDeriv n (H_ext z) 0 =
      B_c n z
      + (n ! : ℂ) * Complex.exp (p2pi * z) / p2pi ^ n
      + (n ! : ℂ) * Complex.exp ((-p2pi) * z) / (-p2pi) ^ n := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hball : ball (0 : ℂ) (2 * π) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 (by positivity)
  have h_eq : H_ext z =ᶠ[𝓝 0] H_raw z := by
    filter_upwards [hball] with w hw
    have hnorm : ‖w‖ < 2 * π := by simpa [mem_ball_zero_iff] using hw
    have h1 : w ≠ p2pi := by intro h; rw [h, norm_p2pi] at hnorm; linarith
    have h2 : w ≠ -p2pi := by intro h; rw [h, norm_neg, norm_p2pi] at hnorm; linarith
    simp [H_ext, h1, h2]
  rw [h_eq.iteratedDeriv_eq n]
  have h2pi_ne : p2pi ≠ 0 := p2pi_ne_zero
  have hm2pi_ne : -p2pi ≠ 0 := neg_ne_zero.mpr h2pi_ne
  let F1 : ℂ → ℂ := fun w => (p2pi * Complex.exp (p2pi * z)) * (w - p2pi)⁻¹
  let F2 : ℂ → ℂ := fun w => ((-p2pi) * Complex.exp ((-p2pi) * z)) * (w - (-p2pi))⁻¹
  have hcd_f : ContDiffAt ℂ n (fGen z) 0 :=
    ((fGen_differentiableOn z).contDiffOn isOpen_ball).contDiffAt hball
  have hcd_1 : ContDiffAt ℂ n F1 0 :=
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv (by simp [h2pi_ne]))
  have hcd_2 : ContDiffAt ℂ n F2 0 :=
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv (by simp))
  have hrew : H_raw z = (fun w => fGen z w - F1 w) - F2 := by
    ext w; simp [H_raw, F1, F2, div_eq_mul_inv, sub_neg_eq_add]
  rw [hrew, iteratedDeriv_sub (hcd_f.sub hcd_1) hcd_2]
  change iteratedDeriv n (fGen z - F1) 0 - iteratedDeriv n F2 0 = _
  rw [iteratedDeriv_sub hcd_f hcd_1, iteratedDeriv_fGen_zero]
  change B_c n z - iteratedDeriv n (fun w => (p2pi * Complex.exp (p2pi * z)) * (w - p2pi)⁻¹) 0 -
      iteratedDeriv n (fun w => ((-p2pi) * Complex.exp ((-p2pi) * z)) * (w - (-p2pi))⁻¹) 0 = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_inv_sub p2pi n 0 h2pi_ne.symm]
  rw [iteratedDeriv_inv_sub (-p2pi) n 0 hm2pi_ne.symm]
  have hpow1 : (0 - p2pi)⁻¹ ^ (n + 1) = (-1 : ℂ) ^ (n + 1) / p2pi ^ (n + 1) := by
    rw [zero_sub, inv_neg, neg_eq_neg_one_mul, mul_pow, inv_pow, div_eq_mul_inv]
  have hpow2 : (0 - (-p2pi))⁻¹ ^ (n + 1) = (-1 : ℂ) ^ (n + 1) / (-p2pi) ^ (n + 1) := by
    rw [zero_sub, inv_neg, neg_eq_neg_one_mul, mul_pow, inv_pow, div_eq_mul_inv]
  rw [hpow1, hpow2]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul]; norm_num
  have ht1 : (p2pi * Complex.exp (p2pi * z)) *
      ((-1 : ℂ) ^ n * (n ! : ℂ) * ((-1 : ℂ) ^ (n + 1) / p2pi ^ (n + 1))) =
      -((n ! : ℂ) * Complex.exp (p2pi * z) / p2pi ^ n) := by
    have hpow : p2pi ^ (n + 1) = p2pi * p2pi ^ n := by ring
    rw [hpow]
    field_simp [h2pi_ne]
    linear_combination (n ! : ℂ) * hsign
  have ht2 : ((-p2pi) * Complex.exp ((-p2pi) * z)) *
      ((-1 : ℂ) ^ n * (n ! : ℂ) * ((-1 : ℂ) ^ (n + 1) / (-p2pi) ^ (n + 1))) =
      -((n ! : ℂ) * Complex.exp ((-p2pi) * z) / (-p2pi) ^ n) := by
    have hpow : (-p2pi) ^ (n + 1) = (-p2pi) * (-p2pi) ^ n := by ring
    rw [hpow]
    field_simp [hm2pi_ne]
    linear_combination (n ! : ℂ) * hsign
  rw [ht1, ht2]
  ring

/-- Lower bound `‖exp t - 1‖ ≥ 1 / 2` on the circle `‖t‖ = 3 * π`. -/
lemma norm_exp_sub_one_ge_half {t : ℂ} (ht : ‖t‖ = 3 * π) : (1 : ℝ) / 2 ≤ ‖Complex.exp t - 1‖ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hx1 : 1 ≤ t.re
  · have htri := norm_sub_norm_le (Complex.exp t) 1
    rw [Complex.norm_exp, norm_one] at htri
    have he : (2 : ℝ) ≤ Real.exp t.re := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h1.trans (Real.exp_le_exp.mpr hx1)
    linarith
  · by_cases hx2 : t.re ≤ -1
    · have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp t)
      rw [norm_sub_rev, Complex.norm_exp, norm_one] at htri
      have he : Real.exp t.re ≤ 1 / 2 := by
        have h1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        exact (Real.exp_le_exp.mpr hx2).trans h1
      linarith
    · push Not at hx1 hx2
      have hsq : t.re ^ 2 + t.im ^ 2 = (3 * π) ^ 2 := by
        have h1 := Complex.sq_norm t
        rw [ht, Complex.normSq_apply] at h1
        nlinarith
      have hx_sq : t.re ^ 2 < 1 := by nlinarith
      have hy_sq_gt : (5 * π / 2) ^ 2 < t.im ^ 2 := by nlinarith
      have hy_sq_le : t.im ^ 2 ≤ (3 * π) ^ 2 := by nlinarith
      have habs_gt : 5 * π / 2 < |t.im| := by
        have h1 : 0 ≤ 5 * π / 2 := by linarith
        have h2 : (5 * π / 2) ^ 2 < |t.im| ^ 2 := by simpa [sq_abs] using hy_sq_gt
        nlinarith [abs_nonneg t.im]
      have habs_le : |t.im| ≤ 3 * π := by
        have h2 : |t.im| ^ 2 ≤ (3 * π) ^ 2 := by simpa [sq_abs] using hy_sq_le
        nlinarith [abs_nonneg t.im]
      have hcos_nonpos : Real.cos t.im ≤ 0 := by
        rw [← Real.cos_abs]
        have hshift : Real.cos |t.im| = Real.cos (|t.im| - 2 * π) := by
          conv_lhs => rw [show |t.im| = (|t.im| - 2 * π) + 2 * π by ring, Real.cos_add_two_pi]
        rw [hshift]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      have hre_nonpos : (Complex.exp t).re ≤ 0 := by
        rw [Complex.exp_re]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos_nonpos
      have hge1 : (1 : ℝ) ≤ ‖Complex.exp t - 1‖ := by
        have h1 : (1 - Complex.exp t).re ≤ ‖1 - Complex.exp t‖ := Complex.re_le_norm _
        rw [norm_sub_rev] at h1
        simp only [sub_re, one_re] at h1
        linarith
      linarith

/-- Uniform crude bound `M_bound` for `‖H_ext z t‖` on `‖z‖ ≤ 5 / 4`, `‖t‖ = 3 * π`. -/
noncomputable def M_bound : ℝ :=
  6 * π * Real.exp (15 * π / 4) + 4 * Real.exp (5 * π / 2)

lemma norm_H_ext_le_M_bound {z t : ℂ} (hz : ‖z‖ ≤ 5 / 4) (ht : ‖t‖ = 3 * π) :
    ‖H_ext z t‖ ≤ M_bound := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have h1 : t ≠ p2pi := by intro h; rw [h, norm_p2pi] at ht; linarith
  have h2 : t ≠ -p2pi := by intro h; rw [h, norm_neg, norm_p2pi] at ht; linarith
  have ht0 : t ≠ 0 := by intro h; rw [h, norm_zero] at ht; linarith
  have heq : H_ext z t = H_raw z t := by simp [H_ext, h1, h2]
  rw [heq, H_raw]
  have hf_rew : fGen z t = t * Complex.exp (z * t) / (Complex.exp t - 1) := by
    rw [fGen, ← mul_eSlope t]
    have hes : eSlope t ≠ 0 := eSlope_ne_zero_of_norm_le (le_of_eq ht) h1 h2
    field_simp [ht0, hes]
  have hterm1 : ‖fGen z t‖ ≤ 6 * π * Real.exp (15 * π / 4) := by
    rw [hf_rew, norm_div, norm_mul, ht, Complex.norm_exp]
    have hre : (z * t).re ≤ 15 * π / 4 := by
      calc (z * t).re ≤ ‖z * t‖ := Complex.re_le_norm _
        _ = ‖z‖ * ‖t‖ := norm_mul z t
        _ ≤ (5 / 4) * (3 * π) := by rw [ht]; exact mul_le_mul_of_nonneg_right hz (by positivity)
        _ = 15 * π / 4 := by ring
    have hexp_le : Real.exp (z * t).re ≤ Real.exp (15 * π / 4) := Real.exp_le_exp.mpr hre
    have hden : (1 : ℝ) / 2 ≤ ‖Complex.exp t - 1‖ := norm_exp_sub_one_ge_half ht
    calc 3 * π * Real.exp (z * t).re / ‖Complex.exp t - 1‖
        ≤ 3 * π * Real.exp (15 * π / 4) / (1 / 2) := by
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by norm_num) hden
      _ = 6 * π * Real.exp (15 * π / 4) := by ring
  have hterm2 : ‖(p2pi * Complex.exp (p2pi * z)) / (t - p2pi)‖ ≤ 2 * Real.exp (5 * π / 2) := by
    rw [norm_div, norm_mul, norm_p2pi, Complex.norm_exp]
    have hre : (p2pi * z).re ≤ 5 * π / 2 := by
      calc (p2pi * z).re ≤ ‖p2pi * z‖ := Complex.re_le_norm _
        _ = 2 * π * ‖z‖ := by rw [norm_mul, norm_p2pi]
        _ ≤ 2 * π * (5 / 4) := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = 5 * π / 2 := by ring
    have hden : π ≤ ‖t - p2pi‖ := by
      have := norm_sub_norm_le t p2pi
      rw [ht, norm_p2pi] at this; linarith
    calc 2 * π * Real.exp (p2pi * z).re / ‖t - p2pi‖
        ≤ 2 * π * Real.exp (5 * π / 2) / π := by
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)) hpi hden
      _ = 2 * Real.exp (5 * π / 2) := by field_simp [hpi.ne']
  have hterm3 : ‖((-p2pi) * Complex.exp ((-p2pi) * z)) / (t + p2pi)‖ ≤ 2 * Real.exp (5 * π / 2) := by
    rw [norm_div, norm_mul, norm_neg, norm_p2pi, Complex.norm_exp]
    have hre : ((-p2pi) * z).re ≤ 5 * π / 2 := by
      calc ((-p2pi) * z).re ≤ ‖(-p2pi) * z‖ := Complex.re_le_norm _
        _ = 2 * π * ‖z‖ := by rw [norm_mul, norm_neg, norm_p2pi]
        _ ≤ 2 * π * (5 / 4) := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = 5 * π / 2 := by ring
    have hden : π ≤ ‖t + p2pi‖ := by
      have := norm_sub_norm_le t (-p2pi)
      rw [sub_neg_eq_add, ht, norm_neg, norm_p2pi] at this; linarith
    calc 2 * π * Real.exp ((-p2pi) * z).re / ‖t + p2pi‖
        ≤ 2 * π * Real.exp (5 * π / 2) / π := by
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)) hpi hden
      _ = 2 * Real.exp (5 * π / 2) := by field_simp [hpi.ne']
  calc ‖fGen z t - (p2pi * Complex.exp (p2pi * z)) / (t - p2pi)
        - ((-p2pi) * Complex.exp ((-p2pi) * z)) / (t + p2pi)‖
      ≤ ‖fGen z t - (p2pi * Complex.exp (p2pi * z)) / (t - p2pi)‖
        + ‖((-p2pi) * Complex.exp ((-p2pi) * z)) / (t + p2pi)‖ := norm_sub_le _ _
    _ ≤ ‖fGen z t‖ + ‖(p2pi * Complex.exp (p2pi * z)) / (t - p2pi)‖
        + ‖((-p2pi) * Complex.exp ((-p2pi) * z)) / (t + p2pi)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 6 * π * Real.exp (15 * π / 4) + 2 * Real.exp (5 * π / 2) + 2 * Real.exp (5 * π / 2) := by
        linarith
    _ = M_bound := by unfold M_bound; ring

/-- The trigonometric approximation `g_n n z = (exp(p2pi * z)/I^n + exp(-p2pi * z)/(-I)^n)/2`. -/
noncomputable def g_approx (n : ℕ) (z : ℂ) : ℂ :=
  (Complex.exp (p2pi * z) / I ^ n + Complex.exp ((-p2pi) * z) / (-I) ^ n) / 2

/-- The rescaled Bernoulli polynomial `P_n n z = -(2*π)^n / (2 * n!) * B_n(z)`. -/
noncomputable def P_scaled (n : ℕ) : ℂ[X] :=
  Polynomial.C (-(2 * (π : ℂ)) ^ n / (2 * (n ! : ℂ))) *
    ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ))

lemma norm_P_scaled_sub_g_approx_le (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 5 / 4) :
    ‖(P_scaled n).eval z - g_approx n z‖ ≤ (M_bound / 2) * ((2 : ℝ) / 3) ^ n := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  let R : NNReal := ⟨3 * π, by positivity⟩
  have hR_pos : (0 : NNReal) < R := by exact_mod_cast (show (0 : ℝ) < 3 * π by positivity)
  have hps : HasFPowerSeriesOnBall (H_ext z) (cauchyPowerSeries (H_ext z) 0 R) 0 R :=
    (H_ext_differentiableOn z).hasFPowerSeriesOnBall hR_pos
  have hfact := hps.factorial_smul (1 : ℂ) n
  have hiter : iteratedFDeriv ℂ n (H_ext z) 0 (fun _ => (1 : ℂ)) = iteratedDeriv n (H_ext z) 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [hiter] at hfact
  have hnorm_coeff : ‖iteratedDeriv n (H_ext z) 0‖ / (n ! : ℝ) ≤ M_bound * (3 * π)⁻¹ ^ n := by
    have h1 : ‖cauchyPowerSeries (H_ext z) 0 (3 * π) n (fun _ => (1 : ℂ))‖ ≤
        ‖cauchyPowerSeries (H_ext z) 0 (3 * π) n‖ := by
      have hle := (cauchyPowerSeries (H_ext z) 0 (3 * π) n).le_opNorm (fun _ => (1 : ℂ))
      have hprod : (∏ _ : Fin n, ‖(1 : ℂ)‖) = 1 := by simp
      rw [hprod, mul_one] at hle
      exact hle
    have h2 : ‖(n ! : ℂ) * cauchyPowerSeries (H_ext z) 0 (3 * π) n (fun _ => (1 : ℂ))‖ =
        ‖iteratedDeriv n (H_ext z) 0‖ := by
      have hcast : (n ! : ℂ) * cauchyPowerSeries (H_ext z) 0 R n (fun _ => (1 : ℂ)) =
          iteratedDeriv n (H_ext z) 0 := by
        simpa [nsmul_eq_mul] using hfact
      exact congr_arg norm hcast
    rw [norm_mul, Complex.norm_natCast] at h2
    have h3 : ‖iteratedDeriv n (H_ext z) 0‖ / (n ! : ℝ) ≤
        ‖cauchyPowerSeries (H_ext z) 0 (3 * π) n‖ := by
      rw [← h2, mul_div_cancel_left₀ _ (by positivity)]
      exact h1
    have h4 := norm_cauchyPowerSeries_le (H_ext z) 0 (3 * π) n
    have hcont : ContinuousOn (fun θ : ℝ => ‖H_ext z (circleMap 0 (3 * π) θ)‖) (uIcc 0 (2 * π)) := by
      have hc1 : ContinuousOn (H_ext z) (closedBall 0 (3 * π)) :=
        (H_ext_differentiableOn z).continuousOn
      have hc2 : Continuous (circleMap (0 : ℂ) (3 * π)) := continuous_circleMap 0 (3 * π)
      have hmaps : MapsTo (circleMap (0 : ℂ) (3 * π)) (uIcc 0 (2 * π)) (closedBall 0 (3 * π)) := by
        intro θ _
        simp [norm_circleMap_zero, abs_of_pos (show (0 : ℝ) < 3 * π by positivity)]
      exact continuous_norm.comp_continuousOn (hc1.comp hc2.continuousOn hmaps)
    have hint_le : ∫ θ in (0 : ℝ)..2 * π, ‖H_ext z (circleMap 0 (3 * π) θ)‖ ≤ (2 * π) * M_bound := by
      calc ∫ θ in (0 : ℝ)..2 * π, ‖H_ext z (circleMap 0 (3 * π) θ)‖
          ≤ ∫ _ in (0 : ℝ)..2 * π, M_bound := by
            refine intervalIntegral.integral_mono_on (by positivity)
              (hcont.intervalIntegrable) intervalIntegrable_const ?_
            intro θ _
            exact norm_H_ext_le_M_bound hz (by
              simp [norm_circleMap_zero, abs_of_pos (show (0 : ℝ) < 3 * π by positivity)])
        _ = (2 * π) * M_bound := by simp
    have h5 : ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖H_ext z (circleMap 0 (3 * π) θ)‖) * |3 * π|⁻¹ ^ n ≤
        M_bound * (3 * π)⁻¹ ^ n := by
      rw [abs_of_pos (show (0 : ℝ) < 3 * π by positivity)]
      gcongr
      calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖H_ext z (circleMap 0 (3 * π) θ)‖
          ≤ (2 * π)⁻¹ * ((2 * π) * M_bound) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = M_bound := by field_simp [hpi.ne']
    exact h3.trans (h4.trans h5)
  have halg : (P_scaled n).eval z - g_approx n z =
      -((2 * (π : ℂ)) ^ n / (2 * (n ! : ℂ))) * iteratedDeriv n (H_ext z) 0 := by
    rw [iteratedDeriv_H_ext_zero, P_scaled, Polynomial.eval_mul, Polynomial.eval_C, g_approx]
    change -(2 * ↑π) ^ n / (2 * ↑n !) * B_c n z - _ = _
    have hfac : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have h2pi_c : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hpi.ne')
    have hp1 : p2pi ^ n = (2 * (π : ℂ)) ^ n * I ^ n := by
      rw [← mul_pow]
    have hp2 : (-p2pi) ^ n = (2 * (π : ℂ)) ^ n * (-I) ^ n := by
      rw [← mul_pow]; congr 1; simp [p2pi]
    rw [hp1, hp2]
    have hIn : (I : ℂ) ^ n ≠ 0 := pow_ne_zero n I_ne_zero
    have hmIn : (-I : ℂ) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr I_ne_zero)
    field_simp [hfac, h2pi_c, hIn, hmIn]
    ring
  rw [halg, norm_mul, norm_neg, norm_div, norm_pow, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, abs_of_pos hpi]
  simp only [Complex.norm_ofNat]
  have h23 : (2 * π) ^ n * (3 * π)⁻¹ ^ n = ((2 : ℝ) / 3) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp [hpi.ne']
  calc (2 * π) ^ n / (2 * (n ! : ℝ)) * ‖iteratedDeriv n (H_ext z) 0‖
      = ((2 * π) ^ n / 2) * (‖iteratedDeriv n (H_ext z) 0‖ / (n ! : ℝ)) := by ring
    _ ≤ ((2 * π) ^ n / 2) * (M_bound * (3 * π)⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_left hnorm_coeff (by positivity)
    _ = (M_bound / 2) * ((2 * π) ^ n * (3 * π)⁻¹ ^ n) := by ring
    _ = (M_bound / 2) * ((2 : ℝ) / 3) ^ n := by rw [h23]

lemma M_bound_mul_two_thirds_pow_lt_half {n : ℕ} (hn : 64 ≤ n) :
    (M_bound / 2) * ((2 : ℝ) / 3) ^ n < 1 / 2 := by
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp12 : Real.exp (15 * π / 4) < (3 : ℝ) ^ 12 := by
    have h1 : 15 * π / 4 < 12 := by linarith
    calc Real.exp (15 * π / 4) < Real.exp 12 := Real.exp_lt_exp.mpr h1
      _ = Real.exp ((12 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 12 := Real.exp_nat_mul 1 12
      _ < (3 : ℝ) ^ 12 := by gcongr
  have hexp8 : Real.exp (5 * π / 2) < (3 : ℝ) ^ 8 := by
    have h1 : 5 * π / 2 < 8 := by linarith
    calc Real.exp (5 * π / 2) < Real.exp 8 := Real.exp_lt_exp.mpr h1
      _ = Real.exp ((8 : ℕ) * (1 : ℝ)) := by norm_num
      _ = (Real.exp 1) ^ 8 := Real.exp_nat_mul 1 8
      _ < (3 : ℝ) ^ 8 := by gcongr
  have hM : M_bound < 20 * (3 : ℝ) ^ 12 := by
    unfold M_bound
    have h1 : 6 * π * Real.exp (15 * π / 4) < 19 * (3 : ℝ) ^ 12 := by
      nlinarith [Real.exp_pos (15 * π / 4)]
    have h2 : 4 * Real.exp (5 * π / 2) < (3 : ℝ) ^ 12 := by
      have : (4 : ℝ) * (3 : ℝ) ^ 8 < (3 : ℝ) ^ 12 := by norm_num
      linarith
    linarith
  have hpow : ((2 : ℝ) / 3) ^ n ≤ ((2 : ℝ) / 3) ^ 64 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hnum : (20 * (3 : ℝ) ^ 12 / 2) * ((2 : ℝ) / 3) ^ 64 < 1 / 2 := by norm_num
  have hM_pos : 0 < M_bound := by unfold M_bound; positivity
  calc (M_bound / 2) * ((2 : ℝ) / 3) ^ n
      ≤ (M_bound / 2) * ((2 : ℝ) / 3) ^ 64 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ < (20 * (3 : ℝ) ^ 12 / 2) * ((2 : ℝ) / 3) ^ 64 := by gcongr
    _ < 1 / 2 := hnum

lemma norm_P_scaled_sub_g_approx_lt_half {n : ℕ} (hn : 64 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 5 / 4) :
    ‖(P_scaled n).eval z - g_approx n z‖ < 1 / 2 :=
  (norm_P_scaled_sub_g_approx_le n hz).trans_lt (M_bound_mul_two_thirds_pow_lt_half hn)

/-! ### Part 2: Circle-integral root counting (Rouché for polynomials) -/

/-- Factoring out a list of simple zeros of an entire function via iterated `dslope`. -/
lemma exists_entire_mul_list_prod {g : ℂ → ℂ} (hg : Differentiable ℂ g) (L : List ℂ)
    (hnd : L.Nodup) (hzeros : ∀ r ∈ L, g r = 0 ∧ deriv g r ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      (∀ z, g z = (L.map (fun r => z - r)).prod * h z) ∧
      (∀ z, h z = 0 ↔ g z = 0 ∧ z ∉ L) := by
  induction L with
  | nil => exact ⟨g, hg, by simp, by simp⟩
  | cons r L ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hrL, hnd'⟩ := hnd
    obtain ⟨h', hh'_diff, hh'_eq, hh'_zero⟩ := ih hnd' (fun s hs => hzeros s (List.mem_cons_of_mem r hs))
    have hgr : g r = 0 ∧ deriv g r ≠ 0 := hzeros r List.mem_cons_self
    have hh'r : h' r = 0 := (hh'_zero r).mpr ⟨hgr.1, hrL⟩
    refine ⟨dslope h' r,
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hh'_diff.differentiableOn),
      ?_, ?_⟩
    · intro z
      have hds := sub_smul_dslope h' r z
      rw [smul_eq_mul, hh'r, sub_zero] at hds
      calc g z = (L.map (fun s => z - s)).prod * h' z := hh'_eq z
        _ = (L.map (fun s => z - s)).prod * ((z - r) * dslope h' r z) := by rw [hds]
        _ = ((r :: L).map (fun s => z - s)).prod * dslope h' r z := by
            simp [List.map_cons, List.prod_cons]; ring
    · intro z
      by_cases hzr : z = r
      · subst hzr
        rw [dslope_same]
        have hP_diff : DifferentiableAt ℂ (fun w : ℂ => (L.map (fun s => w - s)).prod) z := by
          have : (fun w : ℂ => (L.map (fun s => w - s)).prod) =
              fun w => ((L.map (fun s => Polynomial.X - Polynomial.C s)).prod).eval w := by
            ext w; simp [Polynomial.eval_list_prod, List.map_map, Function.comp_def]
          rw [this]; exact Polynomial.differentiableAt _
        have hderiv : deriv g z = (L.map (fun s => z - s)).prod * deriv h' z := by
          have h1 : HasDerivAt (fun w : ℂ => (L.map (fun s => w - s)).prod * h' w)
              (deriv (fun w : ℂ => (L.map (fun s => w - s)).prod) z * h' z +
                (L.map (fun s => z - s)).prod * deriv h' z) z :=
            hP_diff.hasDerivAt.mul (hh'_diff z).hasDerivAt
          have h2 : g = fun w => (L.map (fun s => w - s)).prod * h' w := funext hh'_eq
          rw [h2, h1.deriv, hh'r, mul_zero, zero_add]
        have hne : deriv h' z ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hderiv
          exact hgr.2 hderiv
        simp [hne]
      · rw [dslope_of_ne _ hzr, slope_def_field, hh'r, sub_zero]
        have hsub : z - r ≠ 0 := sub_ne_zero.mpr hzr
        rw [div_eq_zero_iff]
        simp [hsub, hh'_zero z, hzr]

/-- Logarithmic derivative of a multiset product `c * ∏_{r ∈ S} (z - r)`. -/
lemma logDeriv_multiset_prod (S : Multiset ℂ) (c : ℂ) (hc : c ≠ 0) (z : ℂ)
    (hz : ∀ r ∈ S, z ≠ r) :
    deriv (fun w : ℂ => c * (S.map (fun r => w - r)).prod) z /
      (c * (S.map (fun r => z - r)).prod) =
      (S.map (fun r => (z - r)⁻¹)).sum := by
  induction S using Multiset.induction_on with
  | empty =>
    simp
  | cons a S ih =>
    have hza : z ≠ a := hz a (Multiset.mem_cons_self a S)
    have hzS : ∀ r ∈ S, z ≠ r := fun r hr => hz r (Multiset.mem_cons_of_mem hr)
    have hprod_ne : c * (S.map (fun r => z - r)).prod ≠ 0 := by
      refine mul_ne_zero hc (Multiset.prod_ne_zero ?_)
      intro h0
      rcases Multiset.mem_map.mp h0 with ⟨r, hr, hr0⟩
      exact hzS r hr (sub_eq_zero.mp hr0)
    have hS_diff : DifferentiableAt ℂ (fun w : ℂ => c * (S.map (fun r => w - r)).prod) z := by
      have : (fun w : ℂ => c * (S.map (fun r => w - r)).prod) =
          fun w => (Polynomial.C c * (S.map (fun r => Polynomial.X - Polynomial.C r)).prod).eval w := by
        ext w; simp [Polynomial.eval_multiset_prod, Multiset.map_map]
      rw [this]; exact Polynomial.differentiableAt _
    have hfun : (fun w : ℂ => c * ((a ::ₘ S).map (fun r => w - r)).prod) =
        fun w => (w - a) * (c * (S.map (fun r => w - r)).prod) := by
      ext w; simp; ring
    rw [hfun]
    have hder : HasDerivAt (fun w : ℂ => (w - a) * (c * (S.map (fun r => w - r)).prod))
        (1 * (c * (S.map (fun r => z - r)).prod) +
          (z - a) * deriv (fun w : ℂ => c * (S.map (fun r => w - r)).prod) z) z :=
      ((hasDerivAt_id z).sub_const a).mul hS_diff.hasDerivAt
    rw [hder.deriv]
    have hsub : z - a ≠ 0 := sub_ne_zero.mpr hza
    have hih := ih hzS
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have hsplit : (1 * (c * (S.map (fun r => z - r)).prod) +
        (z - a) * deriv (fun w : ℂ => c * (S.map (fun r => w - r)).prod) z) /
        (c * ((z - a) * (S.map (fun r => z - r)).prod)) =
        (z - a)⁻¹ + deriv (fun w : ℂ => c * (S.map (fun r => w - r)).prod) z /
          (c * (S.map (fun r => z - r)).prod) := by
      have hS_ne : (S.map (fun r => z - r)).prod ≠ 0 := right_ne_zero_of_mul hprod_ne
      field_simp [hsub, hc, hS_ne]
    rw [hsplit, hih]

lemma continuousOn_multiset_sum_inv (S : Multiset ℂ) {R : ℝ} (hno : ∀ r ∈ S, ‖r‖ ≠ R) :
    ContinuousOn (fun z : ℂ => (S.map (fun r => (z - r)⁻¹)).sum) (sphere 0 R) := by
  induction S using Multiset.induction_on with
  | empty => simpa using continuousOn_const
  | cons a S ih =>
    have ha := hno a (Multiset.mem_cons_self a S)
    have hS : ∀ r ∈ S, ‖r‖ ≠ R := fun r hr => hno r (Multiset.mem_cons_of_mem hr)
    have hc1 : ContinuousOn (fun z : ℂ => (z - a)⁻¹) (sphere 0 R) :=
      ((continuous_id.sub continuous_const).continuousOn).inv₀ fun z hz h0 => by
        have hza : z = a := sub_eq_zero.mp h0
        have hzR : ‖z‖ = R := by simpa [mem_sphere_zero_iff_norm] using hz
        exact ha (hza ▸ hzR)
    have hadd := hc1.add (ih hS)
    exact hadd.congr fun z _ => by simp [Multiset.map_cons, Multiset.sum_cons]

/-- Circle integral of `∑_{r ∈ S} (z - r)⁻¹` around `C(0, R)`. -/
lemma circleIntegral_sum_inv_sub (S : Multiset ℂ) {R : ℝ} (hR : 0 < R)
    (hno : ∀ r ∈ S, ‖r‖ ≠ R) :
    (∮ z in C(0, R), (S.map (fun r => (z - r)⁻¹)).sum) =
      ((S.filter (fun r => ‖r‖ < R)).card : ℂ) * p2pi := by
  induction S using Multiset.induction_on with
  | empty => simp [circleIntegral]
  | cons a S ih =>
    have ha : ‖a‖ ≠ R := hno a (Multiset.mem_cons_self a S)
    have hS : ∀ r ∈ S, ‖r‖ ≠ R := fun r hr => hno r (Multiset.mem_cons_of_mem hr)
    have hint_a : CircleIntegrable (fun z : ℂ => (z - a)⁻¹) 0 R := by
      refine ContinuousOn.circleIntegrable hR.le ?_
      refine ((continuous_id.sub continuous_const).continuousOn).inv₀ fun z hz h0 => ?_
      have hzR : ‖z‖ = R := by simpa [mem_sphere_zero_iff_norm] using hz
      have hza : z = a := sub_eq_zero.mp h0
      exact ha (hza ▸ hzR)
    have hint_S : CircleIntegrable (fun z : ℂ => (S.map (fun r => (z - r)⁻¹)).sum) 0 R :=
      (continuousOn_multiset_sum_inv S hS).circleIntegrable hR.le
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [circleIntegral.integral_add hint_a hint_S, ih hS]
    by_cases hlt : ‖a‖ < R
    · have ha_ball : a ∈ ball (0 : ℂ) R := by simpa [mem_ball_zero_iff] using hlt
      rw [circleIntegral.integral_sub_inv_of_mem_ball ha_ball, Multiset.filter_cons_of_pos S hlt]
      simp [p2pi]; ring
    · have hgt : R < ‖a‖ := lt_of_le_of_ne (not_lt.mp hlt) ha.symm
      have hd : DifferentiableOn ℂ (fun z : ℂ => (z - a)⁻¹) (closedBall 0 R) := by
        intro z hz
        have hz_le : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz
        have hne : z - a ≠ 0 := by
          intro h0; have : z = a := sub_eq_zero.mp h0; rw [this] at hz_le; linarith
        exact ((differentiableAt_id.sub (differentiableAt_const a)).inv hne).differentiableWithinAt
      have hzero : (∮ z in C(0, R), (z - a)⁻¹) = 0 :=
        (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le
      rw [hzero, zero_add, Multiset.filter_cons_of_neg S hlt]

/-- Circle integral of `u'/u` is `0` when `u` maps the circle into `slitPlane`. -/
lemma circleIntegral_logDeriv_eq_zero_of_slitPlane {u : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hu_diff : ∀ z ∈ sphere (0 : ℂ) R, DifferentiableAt ℂ u z)
    (hu_cont : ContinuousOn (fun z => deriv u z / u z) (sphere 0 R))
    (hu_slit : ∀ z ∈ sphere (0 : ℂ) R, u z ∈ Complex.slitPlane) :
    (∮ z in C(0, R), deriv u z / u z) = 0 := by
  let F : ℝ → ℂ := fun θ => Complex.log (u (circleMap 0 R θ))
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt F (deriv (circleMap 0 R) θ * (deriv u (circleMap 0 R θ) / u (circleMap 0 R θ))) θ := by
    intro θ _
    have hmem : circleMap (0 : ℂ) R θ ∈ sphere (0 : ℂ) R := circleMap_mem_sphere 0 hR.le θ
    have h1 : HasDerivAt (circleMap (0 : ℂ) R) (deriv (circleMap 0 R) θ) θ := by
      have hcm := hasDerivAt_circleMap (0 : ℂ) R θ
      rw [hcm.deriv]
      exact hcm
    have h2 : HasDerivAt u (deriv u (circleMap 0 R θ)) (circleMap 0 R θ) :=
      (hu_diff _ hmem).hasDerivAt
    have h3 : HasDerivAt Complex.log (u (circleMap 0 R θ))⁻¹ (u (circleMap 0 R θ)) :=
      Complex.hasDerivAt_log (hu_slit _ hmem)
    have h23 : HasDerivAt (fun z => Complex.log (u z))
        ((u (circleMap 0 R θ))⁻¹ * deriv u (circleMap 0 R θ)) (circleMap 0 R θ) :=
      h3.comp (circleMap 0 R θ) h2
    have hcomp := h23.scomp θ h1
    exact hcomp.congr_deriv (by rw [smul_eq_mul, div_eq_mul_inv]; ring)
  have hint : IntervalIntegrable
      (fun θ : ℝ => deriv (circleMap 0 R) θ * (deriv u (circleMap 0 R θ) / u (circleMap 0 R θ)))
      MeasureTheory.volume 0 (2 * π) := by
    have hci : CircleIntegrable (fun z => deriv u z / u z) 0 R :=
      hu_cont.circleIntegrable hR.le
    exact (circleIntegrable_iff R).mp hci
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hci_eq : (∮ z in C(0, R), deriv u z / u z) =
      ∫ θ in (0 : ℝ)..2 * π,
        deriv (circleMap 0 R) θ * (deriv u (circleMap 0 R θ) / u (circleMap 0 R θ)) := rfl
  rw [hci_eq, hftc]
  have hcm2pi : circleMap (0 : ℂ) R (2 * π) = circleMap 0 R 0 := by
    simp [circleMap, Complex.exp_two_pi_mul_I]
  simp [F, hcm2pi]

/-- Rouché's theorem for a polynomial `p` approximated by an entire function `g` whose zeros in
`closedBall 0 R` are the simple zeros in `L`. -/
lemma card_roots_filter_lt_eq {p : ℂ[X]} (hp : p ≠ 0) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {R : ℝ} (hR : 0 < R) (L : List ℂ) (hnd : L.Nodup)
    (hL_in : ∀ r ∈ L, ‖r‖ < R)
    (hL_simple : ∀ r ∈ L, g r = 0 ∧ deriv g r ≠ 0)
    (hL_all : ∀ z ∈ closedBall (0 : ℂ) R, g z = 0 → z ∈ L)
    (hrouche : ∀ z ∈ sphere (0 : ℂ) R, ‖p.eval z - g z‖ < ‖g z‖) :
    (p.roots.filter (fun r => ‖r‖ < R)).card = L.length := by
  -- Step 1: Neither `p` nor `g` vanishes on `sphere 0 R`.
  have hg_ne : ∀ z ∈ sphere (0 : ℂ) R, g z ≠ 0 := by
    intro z hz h0
    have hlt := hrouche z hz
    rw [h0, norm_zero] at hlt
    linarith [norm_nonneg (p.eval z - 0)]
  have hp_ne : ∀ z ∈ sphere (0 : ℂ) R, p.eval z ≠ 0 := by
    intro z hz h0
    have hlt := hrouche z hz
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  -- Step 2: `∮ p'/p = card(roots in ball 0 R) * 2πi`.
  have hp_splits : p.Splits := IsAlgClosed.splits p
  have hp_factor : p = Polynomial.C p.leadingCoeff *
      (p.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hp_splits.natDegree_eq_card_roots.symm).symm
  have hp_eval_eq : (fun w : ℂ => p.eval w) =
      fun w => p.leadingCoeff * (p.roots.map (fun r => w - r)).prod := by
    ext w
    conv_lhs => rw [hp_factor]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hp_no_sphere : ∀ r ∈ p.roots, ‖r‖ ≠ R := by
    intro r hr hnorm
    have hmem : r ∈ sphere (0 : ℂ) R := by simpa [mem_sphere_zero_iff_norm] using hnorm
    exact hp_ne r hmem ((Polynomial.mem_roots hp).mp hr)
  have hint_p : (∮ z in C(0, R), deriv (fun w => p.eval w) z / p.eval z) =
      ((p.roots.filter (fun r => ‖r‖ < R)).card : ℂ) * p2pi := by
    rw [← circleIntegral_sum_inv_sub p.roots hR hp_no_sphere]
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    have hval : p.eval z = p.leadingCoeff * (p.roots.map (fun r => z - r)).prod :=
      congr_fun hp_eval_eq z
    rw [hp_eval_eq, hval]
    refine logDeriv_multiset_prod p.roots p.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hp) z ?_
    intro r hr hzr
    exact hp_no_sphere r hr (hzr ▸ (by simpa [mem_sphere_zero_iff_norm] using hz))
  -- Step 3: `∮ g'/g = L.length * 2πi`.
  obtain ⟨h, hh_diff, hh_eq, hh_zero⟩ := exists_entire_mul_list_prod hg L hnd hL_simple
  have hh_ne_closed : ∀ z ∈ closedBall (0 : ℂ) R, h z ≠ 0 := by
    intro z hz h0
    obtain ⟨hgz, hzL⟩ := (hh_zero z).mp h0
    exact hzL (hL_all z hz hgz)
  have hh_log_diff : DifferentiableOn ℂ (fun z => deriv h z / h z) (closedBall 0 R) := by
    intro z hz
    exact ((hh_diff.deriv z).div (hh_diff z) (hh_ne_closed z hz)).differentiableWithinAt
  have hint_h : (∮ z in C(0, R), deriv h z / h z) = 0 :=
    (hh_log_diff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le
  have hL_no_sphere : ∀ r ∈ (L : Multiset ℂ), ‖r‖ ≠ R := by
    intro r hr; exact (hL_in r (Multiset.mem_coe.mp hr)).ne
  have hint_L : (∮ z in C(0, R), (((L : Multiset ℂ)).map (fun r => (z - r)⁻¹)).sum) =
      (L.length : ℂ) * p2pi := by
    rw [circleIntegral_sum_inv_sub (L : Multiset ℂ) hR hL_no_sphere]
    have hfilt : ((L : Multiset ℂ).filter (fun r => ‖r‖ < R)) = (L : Multiset ℂ) := by
      rw [Multiset.filter_eq_self]
      intro r hr; exact hL_in r (Multiset.mem_coe.mp hr)
    rw [hfilt, Multiset.coe_card]
  have hint_g : (∮ z in C(0, R), deriv g z / g z) = (L.length : ℂ) * p2pi := by
    have hsplit : ∀ z ∈ sphere (0 : ℂ) R,
        deriv g z / g z = (((L : Multiset ℂ)).map (fun r => (z - r)⁻¹)).sum + deriv h z / h z := by
      intro z hz
      have hP_eq : (fun w : ℂ => (L.map (fun r => w - r)).prod) =
          fun w => (1 : ℂ) * (((L : Multiset ℂ)).map (fun r => w - r)).prod := by
        ext w; simp
      have hP_ne : (L.map (fun r => z - r)).prod ≠ 0 := by
        intro h0
        rcases List.mem_map.mp (List.prod_eq_zero_iff.mp h0) with ⟨r, hr, hr0⟩
        have hzr : z = r := sub_eq_zero.mp hr0
        have hzR : ‖z‖ = R := by simpa [mem_sphere_zero_iff_norm] using hz
        rw [hzr] at hzR
        linarith [hL_in r hr]
      have hhz : h z ≠ 0 := hh_ne_closed z (sphere_subset_closedBall hz)
      have hP_diff : DifferentiableAt ℂ (fun w : ℂ => (L.map (fun r => w - r)).prod) z := by
        have : (fun w : ℂ => (L.map (fun r => w - r)).prod) =
            fun w => ((L.map (fun s => Polynomial.X - Polynomial.C s)).prod).eval w := by
          ext w; simp [Polynomial.eval_list_prod, List.map_map, Function.comp_def]
        rw [this]; exact Polynomial.differentiableAt _
      have hg_deriv : deriv g z =
          deriv (fun w : ℂ => (L.map (fun r => w - r)).prod) z * h z +
            (L.map (fun r => z - r)).prod * deriv h z := by
        have h1 := hP_diff.hasDerivAt.mul (hh_diff z).hasDerivAt
        have h1d := h1.deriv
        change deriv (fun w : ℂ => (L.map (fun r => w - r)).prod * h w) z = _ at h1d
        have h2 : g = fun w => (L.map (fun r => w - r)).prod * h w := funext hh_eq
        rw [h2, h1d]
      rw [hg_deriv, hh_eq z]
      have hlogL : deriv (fun w : ℂ => (L.map (fun r => w - r)).prod) z /
          (L.map (fun r => z - r)).prod =
          (((L : Multiset ℂ)).map (fun r => (z - r)⁻¹)).sum := by
        have hP_val : (L.map (fun r => z - r)).prod =
            (1 : ℂ) * (((L : Multiset ℂ)).map (fun r => z - r)).prod := congr_fun hP_eq z
        rw [hP_eq, hP_val]
        refine logDeriv_multiset_prod (L : Multiset ℂ) 1 one_ne_zero z ?_
        intro r hr hzr
        have hzR : ‖z‖ = R := by simpa [mem_sphere_zero_iff_norm] using hz
        rw [hzr] at hzR
        linarith [hL_in r (Multiset.mem_coe.mp hr)]
      rw [← hlogL]
      field_simp [hP_ne, hhz]
    have hint_L_ci : CircleIntegrable (fun z => (((L : Multiset ℂ)).map (fun r => (z - r)⁻¹)).sum) 0 R :=
      (continuousOn_multiset_sum_inv (L : Multiset ℂ) hL_no_sphere).circleIntegrable hR.le
    have hint_h_ci : CircleIntegrable (fun z => deriv h z / h z) 0 R :=
      (hh_log_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le
    rw [circleIntegral.integral_congr hR.le hsplit,
      circleIntegral.integral_add hint_L_ci hint_h_ci, hint_L, hint_h, add_zero]
  -- Step 4: `∮ (p'/p - g'/g) = ∮ u'/u = 0` where `u = p / g` maps `sphere 0 R` into `slitPlane`.
  let u : ℂ → ℂ := fun z => p.eval z / g z
  have hu_diff : ∀ z ∈ sphere (0 : ℂ) R, DifferentiableAt ℂ u z := fun z hz =>
    (Polynomial.differentiableAt p).div (hg z) (hg_ne z hz)
  have hu_eq : ∀ z ∈ sphere (0 : ℂ) R,
      deriv u z / u z = deriv (fun w => p.eval w) z / p.eval z - deriv g z / g z := by
    intro z hz
    have hpz := hp_ne z hz
    have hgz := hg_ne z hz
    have hd := (Polynomial.differentiableAt (p := p) (x := z)).hasDerivAt.div (hg z).hasDerivAt hgz
    have hdu : deriv u z = (deriv (fun w => p.eval w) z * g z - p.eval z * deriv g z) / (g z) ^ 2 :=
      hd.deriv
    rw [hdu]
    change ((deriv (fun w => p.eval w) z * g z - p.eval z * deriv g z) / g z ^ 2) / (p.eval z / g z) = _
    field_simp [hpz, hgz]
  have hu_slit : ∀ z ∈ sphere (0 : ℂ) R, u z ∈ Complex.slitPlane := by
    intro z hz
    have hgz := hg_ne z hz
    have hnorm : ‖u z - 1‖ < 1 := by
      have : u z - 1 = (p.eval z - g z) / g z := by
        change p.eval z / g z - 1 = _; field_simp [hgz]
      rw [this, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hgz)).mpr (hrouche z hz)
    have hre_pos : 0 < (u z).re := by
      have h1 : (1 - u z).re ≤ ‖1 - u z‖ := Complex.re_le_norm _
      rw [norm_sub_rev] at h1
      simp only [sub_re, one_re] at h1
      linarith
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  have hp_ci : CircleIntegrable (fun z => deriv (fun w => p.eval w) z / p.eval z) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (Polynomial.differentiable p).deriv.continuous.continuousOn.div
      p.continuous.continuousOn hp_ne
  have hg_ci : CircleIntegrable (fun z => deriv g z / g z) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact hg.deriv.continuous.continuousOn.div hg.continuous.continuousOn hg_ne
  have hu_cont : ContinuousOn (fun z => deriv u z / u z) (sphere 0 R) := by
    have hcont_sub : ContinuousOn
        (fun z => deriv (fun w => p.eval w) z / p.eval z - deriv g z / g z) (sphere 0 R) :=
      ((Polynomial.differentiable p).deriv.continuous.continuousOn.div
        p.continuous.continuousOn hp_ne).sub
        (hg.deriv.continuous.continuousOn.div hg.continuous.continuousOn hg_ne)
    exact hcont_sub.congr hu_eq
  have hint_diff : (∮ z in C(0, R), deriv u z / u z) = 0 :=
    circleIntegral_logDeriv_eq_zero_of_slitPlane hR hu_diff hu_cont hu_slit
  have hint_eq : (∮ z in C(0, R), deriv (fun w => p.eval w) z / p.eval z) -
      (∮ z in C(0, R), deriv g z / g z) = 0 := by
    rw [← circleIntegral.integral_sub hp_ci hg_ci,
      ← circleIntegral.integral_congr hR.le hu_eq, hint_diff]
  rw [hint_p, hint_g] at hint_eq
  have hcast : ((p.roots.filter (fun r => ‖r‖ < R)).card : ℂ) = (L.length : ℂ) := by
    have hmul : (((p.roots.filter (fun r => ‖r‖ < R)).card : ℂ) - (L.length : ℂ)) * p2pi = 0 := by
      linear_combination hint_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right p2pi_ne_zero)
  exact_mod_cast hcast

/-! ### Part 3: Trigonometric bounds, zeros of `cos(2πz)` / `sin(2πz)`, and main theorem -/

lemma g_approx_eq_mod_four (n : ℕ) (z : ℂ) :
    g_approx n z =
      if n % 4 = 0 then Complex.cos (2 * π * z)
      else if n % 4 = 1 then Complex.sin (2 * π * z)
      else if n % 4 = 2 then -Complex.cos (2 * π * z)
      else -Complex.sin (2 * π * z) := by
  have hI4 : (I : ℂ) ^ 4 = 1 := by simp [pow_succ]
  have hmI4 : (-I : ℂ) ^ 4 = 1 := by
    rw [neg_pow]; simp [hI4]; norm_num
  have hIp : (I : ℂ) ^ n = I ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hI4, one_pow, one_mul]
  have hmIp : (-I : ℂ) ^ n = (-I) ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hmI4, one_pow, one_mul]
  have harg1 : p2pi * z = (2 * π * z) * I := by simp [p2pi]; ring
  have harg2 : (-p2pi) * z = -(2 * π * z) * I := by simp [p2pi]; ring
  unfold g_approx
  rw [hIp, hmIp, harg1, harg2]
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · rw [h]; simp [Complex.cos]
  · rw [h]; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, pow_one, Complex.sin]
    simp only [div_eq_mul_inv, inv_neg, Complex.inv_I]
    ring
  · rw [h]; simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      Complex.cos]
    have : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, I_sq]
    simp [this, I_sq]; ring
  · rw [h]; simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Complex.sin]
    have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    have hmI3 : (-I : ℂ) ^ 3 = I := by rw [pow_succ, neg_sq, I_sq]; ring
    rw [hI3, hmI3]
    simp only [div_eq_mul_inv, inv_neg, Complex.inv_I]
    ring

lemma sq_norm_cos (w : ℂ) :
    ‖Complex.cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
  have hcos : Complex.cos w =
      ((Real.cos w.re * Real.cosh w.im : ℝ) : ℂ) -
        ((Real.sin w.re * Real.sinh w.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [hw]
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  have hre : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
    rw [hcos]; simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have him : (Complex.cos w).im = -(Real.sin w.re * Real.sinh w.im) := by
    rw [hcos]; simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hcosh : Real.cosh w.im ^ 2 = Real.sinh w.im ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq w.im]
  have hsc : Real.sin w.re ^ 2 = 1 - Real.cos w.re ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq w.re]
  nlinarith

lemma sq_norm_sin (w : ℂ) :
    ‖Complex.sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
  have hsin : Complex.sin w =
      ((Real.sin w.re * Real.cosh w.im : ℝ) : ℂ) +
        ((Real.cos w.re * Real.sinh w.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [hw]
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  have hre : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
    rw [hsin]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have him : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
    rw [hsin]; simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hcosh : Real.cosh w.im ^ 2 = Real.sinh w.im ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq w.im]
  have hsc : Real.cos w.re ^ 2 = 1 - Real.sin w.re ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq w.re]
  nlinarith

lemma norm_cos_two_pi_ge_half {z : ℂ} (hz : ‖z‖ = 1) :
    (1 : ℝ) / 2 ≤ ‖Complex.cos (2 * π * z)‖ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hre : (2 * (π : ℂ) * z).re = 2 * π * z.re := by simp
  have him : (2 * (π : ℂ) * z).im = 2 * π * z.im := by simp
  have hnorm_sq : ‖Complex.cos (2 * π * z)‖ ^ 2 =
      Real.cos (2 * π * z.re) ^ 2 + Real.sinh (2 * π * z.im) ^ 2 := by
    rw [sq_norm_cos, hre, him]
  by_cases hy : (1 : ℝ) / 4 ≤ |z.im|
  · have hsinh : (1 : ℝ) / 2 ≤ |Real.sinh (2 * π * z.im)| := by
      have h1 : 2 * π * |z.im| ≥ 1 := by nlinarith
      have habs : |Real.sinh (2 * π * z.im)| = Real.sinh (2 * π * |z.im|) := by
        rcases le_or_gt 0 z.im with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
        · rw [abs_of_neg h, mul_neg, Real.sinh_neg,
            abs_of_nonpos (Real.sinh_nonpos_iff.mpr (by nlinarith))]
      rw [habs]
      have hge1 : Real.sinh 1 ≤ Real.sinh (2 * π * |z.im|) :=
        Real.sinh_le_sinh.mpr h1
      have hs1 : (1 : ℝ) / 2 ≤ Real.sinh 1 := by
        rw [Real.sinh_eq]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he2 : Real.exp (-1) ≤ 1 := by
          rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (by linarith)
        linarith
      linarith
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖Complex.cos (2 * π * z)‖ ^ 2 := by
      rw [hnorm_sq]
      nlinarith [sq_abs (Real.sinh (2 * π * z.im)), sq_nonneg (Real.cos (2 * π * z.re))]
    nlinarith [norm_nonneg (Complex.cos (2 * π * z))]
  · push Not at hy
    have hxy : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this; nlinarith
    have hxs : (7 / 8 : ℝ) ^ 2 < z.re ^ 2 := by
      have : z.im ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hy]
      nlinarith
    have hx_gt : (7 : ℝ) / 8 < |z.re| := by
      have : (7 / 8 : ℝ) ^ 2 < |z.re| ^ 2 := by simpa [sq_abs] using hxs
      nlinarith [abs_nonneg z.re]
    have hx_le : |z.re| ≤ 1 := by
      have : |z.re| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg z.re]
    have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos (2 * π * z.re) := by
      rw [show Real.cos (2 * π * z.re) = Real.cos (2 * π * |z.re|) by
        rcases le_or_gt 0 z.re with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, mul_neg, Real.cos_neg]]
      have hshift : Real.cos (2 * π * |z.re|) = Real.cos (2 * π - 2 * π * |z.re|) := by
        rw [Real.cos_two_pi_sub]
      rw [hshift]
      have harg_nonneg : 0 ≤ 2 * π - 2 * π * |z.re| := by nlinarith
      have harg_le : 2 * π - 2 * π * |z.re| ≤ π / 3 := by nlinarith
      calc (1 : ℝ) / 2 = Real.cos (π / 3) := Real.cos_pi_div_three.symm
        _ ≤ Real.cos (2 * π - 2 * π * |z.re|) :=
          Real.cos_le_cos_of_nonneg_of_le_pi harg_nonneg (by linarith) harg_le
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖Complex.cos (2 * π * z)‖ ^ 2 := by
      rw [hnorm_sq]; nlinarith [sq_nonneg (Real.sinh (2 * π * z.im))]
    nlinarith [norm_nonneg (Complex.cos (2 * π * z))]

lemma norm_sin_two_pi_ge_half {z : ℂ} (hz : ‖z‖ = 5 / 4) :
    (1 : ℝ) / 2 ≤ ‖Complex.sin (2 * π * z)‖ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hre : (2 * (π : ℂ) * z).re = 2 * π * z.re := by simp
  have him : (2 * (π : ℂ) * z).im = 2 * π * z.im := by simp
  have hnorm_sq : ‖Complex.sin (2 * π * z)‖ ^ 2 =
      Real.sin (2 * π * z.re) ^ 2 + Real.sinh (2 * π * z.im) ^ 2 := by
    rw [sq_norm_sin, hre, him]
  by_cases hy : (1 : ℝ) / 4 ≤ |z.im|
  · have hsinh : (1 : ℝ) / 2 ≤ |Real.sinh (2 * π * z.im)| := by
      have h1 : 2 * π * |z.im| ≥ 1 := by nlinarith
      have habs : |Real.sinh (2 * π * z.im)| = Real.sinh (2 * π * |z.im|) := by
        rcases le_or_gt 0 z.im with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
        · rw [abs_of_neg h, mul_neg, Real.sinh_neg,
            abs_of_nonpos (Real.sinh_nonpos_iff.mpr (by nlinarith))]
      rw [habs]
      have hge1 : Real.sinh 1 ≤ Real.sinh (2 * π * |z.im|) := Real.sinh_le_sinh.mpr h1
      have hs1 : (1 : ℝ) / 2 ≤ Real.sinh 1 := by
        rw [Real.sinh_eq]
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he2 : Real.exp (-1) ≤ 1 := by
          rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (by linarith)
        linarith
      linarith
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖Complex.sin (2 * π * z)‖ ^ 2 := by
      rw [hnorm_sq]
      nlinarith [sq_abs (Real.sinh (2 * π * z.im)), sq_nonneg (Real.sin (2 * π * z.re))]
    nlinarith [norm_nonneg (Complex.sin (2 * π * z))]
  · push Not at hy
    have hxy : z.re ^ 2 + z.im ^ 2 = (5 / 4 : ℝ) ^ 2 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this; nlinarith
    have hxs : (9 / 8 : ℝ) ^ 2 < z.re ^ 2 := by
      have : z.im ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_lt.mp hy]
      nlinarith
    have hx_gt : (9 : ℝ) / 8 < |z.re| := by
      have : (9 / 8 : ℝ) ^ 2 < |z.re| ^ 2 := by simpa [sq_abs] using hxs
      nlinarith [abs_nonneg z.re]
    have hx_le : |z.re| ≤ 5 / 4 := by
      have : |z.re| ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg z.re]
    have hsin_ge : (1 : ℝ) / 2 ≤ |Real.sin (2 * π * z.re)| := by
      have habs : |Real.sin (2 * π * z.re)| = |Real.sin (2 * π * |z.re|)| := by
        rcases le_or_gt 0 z.re with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, mul_neg, Real.sin_neg, abs_neg]
      rw [habs]
      have hshift : Real.sin (2 * π * |z.re|) = Real.cos (5 * π / 2 - 2 * π * |z.re|) := by
        rw [show 2 * π * |z.re| = (2 * π * |z.re| - 2 * π) + 2 * π by ring,
          Real.sin_add_two_pi, ← Real.cos_pi_div_two_sub]
        congr 1; ring
      rw [hshift]
      have harg_nonneg : 0 ≤ 5 * π / 2 - 2 * π * |z.re| := by nlinarith
      have harg_le : 5 * π / 2 - 2 * π * |z.re| ≤ π / 3 := by nlinarith
      have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos (5 * π / 2 - 2 * π * |z.re|) := by
        calc (1 : ℝ) / 2 = Real.cos (π / 3) := Real.cos_pi_div_three.symm
          _ ≤ Real.cos (5 * π / 2 - 2 * π * |z.re|) :=
            Real.cos_le_cos_of_nonneg_of_le_pi harg_nonneg (by linarith) harg_le
      exact hcos_ge.trans (le_abs_self _)
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖Complex.sin (2 * π * z)‖ ^ 2 := by
      rw [hnorm_sq]; nlinarith [sq_abs (Real.sin (2 * π * z.re)), sq_nonneg (Real.sinh (2 * π * z.im))]
    nlinarith [norm_nonneg (Complex.sin (2 * π * z))]

lemma bernoulli_map_ne_zero (n : ℕ) :
    (Polynomial.bernoulli n).map (algebraMap ℚ ℂ) ≠ 0 := by
  intro h0
  have hc := congr_arg (fun p : ℂ[X] => p.coeff n) h0
  rw [Polynomial.coeff_map, Polynomial.coeff_bernoulli, if_pos le_rfl,
    Nat.sub_self, Nat.choose_self, _root_.bernoulli_zero] at hc
  simp at hc

lemma P_scaled_ne_zero (n : ℕ) : P_scaled n ≠ 0 := by
  unfold P_scaled
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hc : -(2 * (π : ℂ)) ^ n / (2 * (n ! : ℂ)) ≠ 0 := by
    refine div_ne_zero (neg_ne_zero.mpr (pow_ne_zero n ?_)) ?_
    · exact mul_ne_zero two_ne_zero (by exact_mod_cast hpi.ne')
    · exact mul_ne_zero two_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (bernoulli_map_ne_zero n)

lemma P_scaled_roots (n : ℕ) :
    (P_scaled n).roots = ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).roots := by
  unfold P_scaled
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hc : -(2 * (π : ℂ)) ^ n / (2 * (n ! : ℂ)) ≠ 0 := by
    refine div_ne_zero (neg_ne_zero.mpr (pow_ne_zero n ?_)) ?_
    · exact mul_ne_zero two_ne_zero (by exact_mod_cast hpi.ne')
    · exact mul_ne_zero two_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
  exact Polynomial.roots_C_mul _ hc

lemma card_roots_even {n : ℕ} (hn : 64 ≤ n) (heven : Even n) :
    (((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).roots.filter fun z => ‖z‖ < 1).card = 4 := by
  rw [← P_scaled_roots n]
  let L : List ℂ := [-3 / 4, -1 / 4, 1 / 4, 3 / 4]
  have hL_len : L.length = 4 := rfl
  rw [← hL_len]
  have hmod : n % 4 = 0 ∨ n % 4 = 2 := by
    rcases heven with ⟨k, rfl⟩; omega
  have hg_diff : Differentiable ℂ (g_approx n) := by
    have hfun : g_approx n = fun z =>
        (Complex.exp (p2pi * z) / I ^ n + Complex.exp ((-p2pi) * z) / (-I) ^ n) / 2 := rfl
    rw [hfun]
    exact (((Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).div_const _).add
      ((Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).div_const _)).div_const _
  have hcos_eq : ∀ z, g_approx n z = (if n % 4 = 0 then (1 : ℂ) else -1) * Complex.cos (2 * π * z) := by
    intro z
    rw [g_approx_eq_mod_four]
    rcases hmod with h | h
    · simp [h]
    · simp [h]
  refine card_roots_filter_lt_eq (P_scaled_ne_zero n) hg_diff one_pos L ?_ ?_ ?_ ?_ ?_
  · simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    norm_num
  · intro r hr
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    have hsign_ne : (if n % 4 = 0 then (1 : ℂ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have hderiv_g : deriv (g_approx n) r =
        (if n % 4 = 0 then (1 : ℂ) else -1) * (-Complex.sin (2 * π * r) * (2 * π)) := by
      have h1 : g_approx n = fun z => (if n % 4 = 0 then (1 : ℂ) else -1) * Complex.cos (2 * π * z) :=
        funext hcos_eq
      rw [h1]
      have hd : HasDerivAt (fun z : ℂ => (if n % 4 = 0 then (1 : ℂ) else -1) * Complex.cos (2 * π * z))
          ((if n % 4 = 0 then (1 : ℂ) else -1) * (-Complex.sin (2 * π * r) * (2 * π * 1))) r :=
        ((Complex.hasDerivAt_cos (2 * π * r)).comp r ((hasDerivAt_id r).const_mul (2 * (π : ℂ)))).const_mul _
      rw [hd.deriv]; ring
    rw [hcos_eq r, hderiv_g]
    have hpi_ne : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · constructor
      · have : 2 * (π : ℂ) * (-3 / 4) = -(π / 2 + π) := by ring
        rw [this, Complex.cos_neg, Complex.cos_add_pi, Complex.cos_pi_div_two]; simp
      · have : 2 * (π : ℂ) * (-3 / 4) = -(π / 2 + π) := by ring
        rw [this, Complex.sin_neg, Complex.sin_add_pi, Complex.sin_pi_div_two]
        split_ifs <;> simp [hpi_ne]
    · constructor
      · have : 2 * (π : ℂ) * (-1 / 4) = -(π / 2) := by ring
        rw [this, Complex.cos_neg, Complex.cos_pi_div_two]; simp
      · have : 2 * (π : ℂ) * (-1 / 4) = -(π / 2) := by ring
        rw [this, Complex.sin_neg, Complex.sin_pi_div_two]
        split_ifs <;> simp [hpi_ne]
    · constructor
      · have : 2 * (π : ℂ) * (1 / 4) = π / 2 := by ring
        rw [this, Complex.cos_pi_div_two]; simp
      · have : 2 * (π : ℂ) * (1 / 4) = π / 2 := by ring
        rw [this, Complex.sin_pi_div_two]
        split_ifs <;> simp [hpi_ne]
    · constructor
      · have : 2 * (π : ℂ) * (3 / 4) = π / 2 + π := by ring
        rw [this, Complex.cos_add_pi, Complex.cos_pi_div_two]; simp
      · have : 2 * (π : ℂ) * (3 / 4) = π / 2 + π := by ring
        rw [this, Complex.sin_add_pi, Complex.sin_pi_div_two]
        split_ifs <;> simp [hpi_ne]
  · intro z hz hgz
    rw [hcos_eq z] at hgz
    have hsign_ne : (if n % 4 = 0 then (1 : ℂ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have hcos0 : Complex.cos (2 * π * z) = 0 := (mul_eq_zero.mp hgz).resolve_left hsign_ne
    rcases Complex.cos_eq_zero_iff.mp hcos0 with ⟨k, hk⟩
    have hpi_ne : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hz_eq : z = (2 * (k : ℂ) + 1) / 4 := by
      have hmul : (2 * (π : ℂ)) * z = (2 * (π : ℂ)) * ((2 * (k : ℂ) + 1) / 4) := by
        rw [hk]; ring
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi_ne) hmul
    have hz_le : ‖z‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hz
    rw [hz_eq] at hz_le
    have hnorm : ‖(2 * (k : ℂ) + 1) / 4‖ = |(2 * (k : ℝ) + 1)| / 4 := by
      rw [norm_div, show (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real]
      norm_num
    rw [hnorm] at hz_le
    have hk_le : |2 * (k : ℝ) + 1| ≤ 4 := by linarith
    have hk_int : |2 * k + 1| ≤ 4 := by exact_mod_cast hk_le
    have hk_bounds := abs_le.mp hk_int
    have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
    simp only [L, List.mem_cons, List.not_mem_nil, or_false]
    rcases hk_cases with rfl | rfl | rfl | rfl
    · left; rw [hz_eq]; norm_num
    · right; left; rw [hz_eq]; norm_num
    · right; right; left; rw [hz_eq]; norm_num
    · right; right; right; rw [hz_eq]; norm_num
  · intro z hz
    have hzn : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hlt := norm_P_scaled_sub_g_approx_lt_half hn (by linarith : ‖z‖ ≤ 5 / 4)
    have hge : (1 : ℝ) / 2 ≤ ‖g_approx n z‖ := by
      rw [hcos_eq z, norm_mul]
      have h1 : ‖if n % 4 = 0 then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
      rw [h1, one_mul]
      exact norm_cos_two_pi_ge_half hzn
    linarith

lemma card_roots_odd_ball_five_fourths {n : ℕ} (hn : 64 ≤ n) (hodd : Odd n) :
    (((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).roots.filter fun z => ‖z‖ < 5 / 4).card = 5 := by
  rw [← P_scaled_roots n]
  let L : List ℂ := [-1, -1 / 2, 0, 1 / 2, 1]
  have hL_len : L.length = 5 := rfl
  rw [← hL_len]
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by
    rcases hodd with ⟨k, rfl⟩; omega
  have hg_diff : Differentiable ℂ (g_approx n) := by
    have hfun : g_approx n = fun z =>
        (Complex.exp (p2pi * z) / I ^ n + Complex.exp ((-p2pi) * z) / (-I) ^ n) / 2 := rfl
    rw [hfun]
    exact (((Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).div_const _).add
      ((Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)).div_const _)).div_const _
  have hsin_eq : ∀ z, g_approx n z = (if n % 4 = 1 then (1 : ℂ) else -1) * Complex.sin (2 * π * z) := by
    intro z
    rw [g_approx_eq_mod_four]
    rcases hmod with h | h
    · simp [h]
    · simp [h]
  refine card_roots_filter_lt_eq (P_scaled_ne_zero n) hg_diff (by norm_num : (0 : ℝ) < 5 / 4) L ?_ ?_ ?_ ?_ ?_
  · simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    norm_num
  · intro r hr
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro r hr
    have hsign_ne : (if n % 4 = 1 then (1 : ℂ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have hderiv_g : deriv (g_approx n) r =
        (if n % 4 = 1 then (1 : ℂ) else -1) * (Complex.cos (2 * π * r) * (2 * π)) := by
      have h1 : g_approx n = fun z => (if n % 4 = 1 then (1 : ℂ) else -1) * Complex.sin (2 * π * z) :=
        funext hsin_eq
      rw [h1]
      have hd : HasDerivAt (fun z : ℂ => (if n % 4 = 1 then (1 : ℂ) else -1) * Complex.sin (2 * π * z))
          ((if n % 4 = 1 then (1 : ℂ) else -1) * (Complex.cos (2 * π * r) * (2 * π * 1))) r :=
        ((Complex.hasDerivAt_sin (2 * π * r)).comp r ((hasDerivAt_id r).const_mul (2 * (π : ℂ)))).const_mul _
      rw [hd.deriv]; ring
    rw [hsin_eq r, hderiv_g]
    have hpi_ne : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · constructor
      · simp [Complex.sin_neg, Complex.sin_two_pi]
      · rw [show 2 * (π : ℂ) * -1 = -(2 * π) by ring, Complex.cos_neg, Complex.cos_two_pi]
        split_ifs <;> simp [hpi_ne]
    · constructor
      · have : 2 * (π : ℂ) * (-1 / 2) = -π := by ring
        rw [this, Complex.sin_neg, Complex.sin_pi]; simp
      · have : 2 * (π : ℂ) * (-1 / 2) = -π := by ring
        rw [this, Complex.cos_neg, Complex.cos_pi]
        split_ifs <;> simp [hpi_ne]
    · constructor
      · simp
      · rw [mul_zero, Complex.cos_zero]
        split_ifs <;> simp [hpi_ne]
    · constructor
      · have : 2 * (π : ℂ) * (1 / 2) = π := by ring
        rw [this, Complex.sin_pi]; simp
      · have : 2 * (π : ℂ) * (1 / 2) = π := by ring
        rw [this, Complex.cos_pi]
        split_ifs <;> simp [hpi_ne]
    · constructor
      · simp [Complex.sin_two_pi]
      · rw [mul_one, Complex.cos_two_pi]
        split_ifs <;> simp [hpi_ne]
  · intro z hz hgz
    rw [hsin_eq z] at hgz
    have hsign_ne : (if n % 4 = 1 then (1 : ℂ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have hsin0 : Complex.sin (2 * π * z) = 0 := (mul_eq_zero.mp hgz).resolve_left hsign_ne
    rcases Complex.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
    have hpi_ne : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hz_eq : z = (k : ℂ) / 2 := by
      have hmul : (2 * (π : ℂ)) * z = (2 * (π : ℂ)) * ((k : ℂ) / 2) := by
        rw [hk]; ring
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi_ne) hmul
    have hz_le : ‖z‖ ≤ 5 / 4 := by simpa [mem_closedBall_zero_iff] using hz
    rw [hz_eq] at hz_le
    have hnorm : ‖(k : ℂ) / 2‖ = |(k : ℝ)| / 2 := by
      rw [norm_div, Complex.norm_intCast]; norm_num
    rw [hnorm] at hz_le
    have hk_lt : |(k : ℝ)| < 3 := by linarith
    have hk_int : |k| < 3 := by exact_mod_cast hk_lt
    have hk_bounds := abs_lt.mp hk_int
    have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    simp only [L, List.mem_cons, List.not_mem_nil, or_false]
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · left; rw [hz_eq]; norm_num
    · right; left; rw [hz_eq]; norm_num
    · right; right; left; rw [hz_eq]; norm_num
    · right; right; right; left; rw [hz_eq]; norm_num
    · right; right; right; right; rw [hz_eq]; norm_num
  · intro z hz
    have hzn : ‖z‖ = 5 / 4 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hlt := norm_P_scaled_sub_g_approx_lt_half hn (le_of_eq hzn)
    have hge : (1 : ℝ) / 2 ≤ ‖g_approx n z‖ := by
      rw [hsin_eq z, norm_mul]
      have h1 : ‖if n % 4 = 1 then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> simp
      rw [h1, one_mul]
      exact norm_sin_two_pi_ge_half hzn
    linarith

/-- Real evaluation of the `n`-th Bernoulli polynomial. -/
noncomputable def B_r (n : ℕ) (x : ℝ) : ℝ :=
  ((Polynomial.bernoulli n).map (algebraMap ℚ ℝ)).eval x

lemma B_c_ofReal (n : ℕ) (x : ℝ) : B_c n (x : ℂ) = (B_r n x : ℂ) := by
  unfold B_c B_r
  have h := Polynomial.hom_eval₂ (Polynomial.bernoulli n) (algebraMap ℚ ℝ) Complex.ofRealHom x
  have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by
    ext q; simp
  rw [Polynomial.eval_map, Polynomial.eval_map, ← hcomp]
  simpa using h.symm

lemma B_r_rat (n : ℕ) (q : ℚ) : B_r n (q : ℝ) = (((Polynomial.bernoulli n).eval q : ℚ) : ℝ) := by
  unfold B_r
  have h := Polynomial.hom_eval₂ (Polynomial.bernoulli n) (RingHom.id ℚ) (algebraMap ℚ ℝ) q
  rw [Polynomial.eval_map]
  simpa [Polynomial.eval₂_id] using h.symm

lemma B_r_zero_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) : B_r n 0 = 0 := by
  have := B_r_rat n 0
  rw [Rat.cast_zero, Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd hodd hn,
    Rat.cast_zero] at this
  exact this

lemma B_r_half_of_odd {n : ℕ} (hodd : Odd n) : B_r n (1 / 2) = 0 := by
  have h1 := Polynomial.bernoulli_eval_one_sub n (1 / 2)
  have hneg : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow hodd
  rw [hneg, show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num] at h1
  have hq : (Polynomial.bernoulli n).eval (1 / 2) = 0 := by linarith
  have := B_r_rat n (1 / 2)
  rw [hq] at this
  simpa using this

lemma B_r_one_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) : B_r n 1 = 0 := by
  have h1 := Polynomial.bernoulli_eval_one_sub n 0
  rw [sub_zero, Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd hodd hn, mul_zero] at h1
  have := B_r_rat n 1
  rw [h1] at this
  simpa using this

lemma B_r_neg_one_of_odd {n : ℕ} (hn : 1 < n) (hodd : Odd n) : B_r n (-1) = -(n : ℝ) := by
  have h1 := Polynomial.bernoulli_eval_one_add n (-1)
  have h0 : (1 : ℚ) + (-1) = 0 := by norm_num
  rw [h0, Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd hodd hn] at h1
  have heven : Even (n - 1) := by
    rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hpow : (-1 : ℚ) ^ (n - 1) = 1 := Even.neg_one_pow heven
  rw [hpow, mul_one] at h1
  have hq : (Polynomial.bernoulli n).eval (-1) = -(n : ℚ) := by linarith
  have := B_r_rat n (-1)
  rw [hq] at this
  simpa using this

lemma abs_P_r_sub_sin_lt_half {n : ℕ} (hn : 64 ≤ n) (hodd : Odd n) {x : ℝ} (hx : |x| ≤ 5 / 4) :
    |(-(2 * π) ^ n / (2 * (n ! : ℝ)) * B_r n x) -
      (if n % 4 = 1 then (1 : ℝ) else -1) * Real.sin (2 * π * x)| < 1 / 2 := by
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by rcases hodd with ⟨k, rfl⟩; omega
  have hnorm_x : ‖(x : ℂ)‖ ≤ 5 / 4 := by simpa [Complex.norm_real] using hx
  have hlt := norm_P_scaled_sub_g_approx_lt_half hn hnorm_x
  have hP : (P_scaled n).eval (x : ℂ) =
      ((-(2 * π) ^ n / (2 * (n ! : ℝ)) * B_r n x : ℝ) : ℂ) := by
    unfold P_scaled
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    change -(2 * ↑π) ^ n / (2 * ↑n !) * B_c n (x : ℂ) = _
    rw [B_c_ofReal]
    push_cast; rfl
  have hg : g_approx n (x : ℂ) =
      (((if n % 4 = 1 then (1 : ℝ) else -1) * Real.sin (2 * π * x) : ℝ) : ℂ) := by
    rw [g_approx_eq_mod_four]
    have hsin_c : Complex.sin (2 * (π : ℂ) * (x : ℂ)) = (Real.sin (2 * π * x) : ℂ) := by
      rw [show (2 : ℂ) * (π : ℂ) * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin]
    rcases hmod with h | h
    · rw [if_neg (by omega : n % 4 ≠ 0), if_pos h, if_pos h, hsin_c]; simp
    · rw [if_neg (by omega : n % 4 ≠ 0), if_neg (by omega : n % 4 ≠ 1),
        if_neg (by omega : n % 4 ≠ 2), if_neg (by omega : n % 4 ≠ 1), hsin_c]; simp
  rw [hP, hg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlt
  exact hlt

lemma B_r_sign_of_sin_pos {n : ℕ} (hn : 64 ≤ n) (hodd : Odd n) {x : ℝ} (hx : |x| ≤ 5 / 4)
    (hval : (if n % 4 = 1 then (1 : ℝ) else -1) * Real.sin (2 * π * x) = 1) :
    B_r n x < 0 := by
  have h := abs_P_r_sub_sin_lt_half hn hodd hx
  rw [hval] at h
  have hpos : 0 < -((2 * π) ^ n / (2 * (n ! : ℝ))) * B_r n x := by
    have h1 := (abs_lt.mp h).1
    rw [neg_div] at h1
    linarith
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hc : (0 : ℝ) < (2 * π) ^ n / (2 * (n ! : ℝ)) := by positivity
  nlinarith

lemma B_r_sign_of_sin_neg {n : ℕ} (hn : 64 ≤ n) (hodd : Odd n) {x : ℝ} (hx : |x| ≤ 5 / 4)
    (hval : (if n % 4 = 1 then (1 : ℝ) else -1) * Real.sin (2 * π * x) = -1) :
    0 < B_r n x := by
  have h := abs_P_r_sub_sin_lt_half hn hodd hx
  rw [hval] at h
  have hneg : -((2 * π) ^ n / (2 * (n ! : ℝ))) * B_r n x < 0 := by
    have h2 := (abs_lt.mp h).2
    rw [neg_div] at h2
    linarith
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hc : (0 : ℝ) < (2 * π) ^ n / (2 * (n ! : ℝ)) := by positivity
  nlinarith

lemma card_roots_odd {n : ℕ} (hn : 64 ≤ n) (hodd : Odd n) :
    (((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).roots.filter fun z => ‖z‖ < 1).card =
      if n % 4 = 1 then 3 else 4 := by
  set P := (Polynomial.bernoulli n).map (algebraMap ℚ ℂ)
  have hP_ne : P ≠ 0 := bernoulli_map_ne_zero n
  have hcard5 : (P.roots.filter fun z => ‖z‖ < 5 / 4).card = 5 :=
    card_roots_odd_ball_five_fourths hn hodd
  have hcont : Continuous (B_r n) := Polynomial.continuous _
  have hsin_m34 : Real.sin (2 * π * (-3 / 4)) = 1 := by
    rw [show 2 * π * (-3 / 4 : ℝ) = -(π / 2 + π) by ring,
      Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_two]; ring
  have hsin_m14 : Real.sin (2 * π * (-1 / 4)) = -1 := by
    rw [show 2 * π * (-1 / 4 : ℝ) = -(π / 2) by ring,
      Real.sin_neg, Real.sin_pi_div_two]
  have hsin_m54 : Real.sin (2 * π * (-5 / 4)) = -1 := by
    rw [show 2 * π * (-5 / 4 : ℝ) = -(2 * π + π / 2) by ring,
      Real.sin_neg, show 2 * π + π / 2 = π / 2 + 2 * π by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  have hB_m1 : B_r n (-1) < 0 := by
    rw [B_r_neg_one_of_odd (by omega) hodd]
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hB_0 : B_r n 0 = 0 := B_r_zero_of_odd (by omega) hodd
  have hB_half : B_r n (1 / 2) = 0 := B_r_half_of_odd hodd
  have hB_1 : B_r n 1 = 0 := B_r_one_of_odd (by omega) hodd
  have hroot_mem : ∀ x : ℝ, B_r n x = 0 → |x| < 5 / 4 →
      (x : ℂ) ∈ P.roots.filter (fun z => ‖z‖ < 5 / 4) := by
    intro x hBx hx
    rw [Multiset.mem_filter, Polynomial.mem_roots hP_ne]
    refine ⟨?_, by simpa [Complex.norm_real] using hx⟩
    change B_c n (x : ℂ) = 0
    rw [B_c_ofReal, hBx, Complex.ofReal_zero]
  have hfilter_eq : P.roots.filter (fun z => ‖z‖ < 1) =
      (P.roots.filter (fun z => ‖z‖ < 5 / 4)).filter (fun z => ‖z‖ < 1) := by
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun z _ => ?_
    exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩
  have hne_c : ∀ {a b : ℝ}, a ≠ b → (a : ℂ) ≠ (b : ℂ) :=
    fun hab h => hab (Complex.ofReal_injective h)
  by_cases hmod1 : n % 4 = 1
  · rw [if_pos hmod1]
    have hB_m54 : 0 < B_r n (-5 / 4) :=
      B_r_sign_of_sin_neg hn hodd (by norm_num) (by simp [hmod1, hsin_m54])
    have hB_m34 : B_r n (-3 / 4) < 0 :=
      B_r_sign_of_sin_pos hn hodd (by norm_num) (by simp [hmod1, hsin_m34])
    have hB_m14 : 0 < B_r n (-1 / 4) :=
      B_r_sign_of_sin_neg hn hodd (by norm_num) (by simp [hmod1, hsin_m14])
    have hr1 : ∃ r1 ∈ Ioo (-5 / 4 : ℝ) (-1), B_r n r1 = 0 :=
      intermediate_value_Ioo' (by norm_num : (-5 / 4 : ℝ) ≤ -1) hcont.continuousOn ⟨hB_m1, hB_m54⟩
    have hr2 : ∃ r2 ∈ Ioo (-3 / 4 : ℝ) (-1 / 4), B_r n r2 = 0 :=
      intermediate_value_Ioo (by norm_num : (-3 / 4 : ℝ) ≤ -1 / 4) hcont.continuousOn ⟨hB_m34, hB_m14⟩
    rcases hr1 with ⟨r1, ⟨hr1_lo, hr1_hi⟩, hBr1⟩
    rcases hr2 with ⟨r2, ⟨hr2_lo, hr2_hi⟩, hBr2⟩
    let T : Finset ℂ := {(r1 : ℂ), (r2 : ℂ), ((0 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 : ℝ) : ℂ)}
    have hT_card : T.card = 5 := by
      have h12 := hne_c (by linarith : r1 ≠ r2)
      have h10 := hne_c (by linarith : r1 ≠ 0)
      have h1h := hne_c (by linarith : r1 ≠ 1 / 2)
      have h11 := hne_c (by linarith : r1 ≠ 1)
      have h20 := hne_c (by linarith : r2 ≠ 0)
      have h2h := hne_c (by linarith : r2 ≠ 1 / 2)
      have h21 := hne_c (by linarith : r2 ≠ 1)
      have h0h := hne_c (by norm_num : (0 : ℝ) ≠ 1 / 2)
      have h01 := hne_c (by norm_num : (0 : ℝ) ≠ 1)
      have hh1 := hne_c (by norm_num : (1 / 2 : ℝ) ≠ 1)
      simp only [T]
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h10, h1h, h11⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h20, h2h, h21⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h0h, h01⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]; exact hh1),
        Finset.card_singleton]
    have hT_le : T.val ≤ P.roots.filter (fun z => ‖z‖ < 5 / 4) := by
      rw [Multiset.le_iff_subset T.nodup]
      intro z hz
      simp only [T, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hroot_mem r1 hBr1 (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · exact hroot_mem r2 hBr2 (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · exact hroot_mem 0 hB_0 (by norm_num)
      · exact hroot_mem (1 / 2) hB_half (by norm_num)
      · exact hroot_mem 1 hB_1 (by norm_num)
    have hT_eq : P.roots.filter (fun z => ‖z‖ < 5 / 4) = T.val :=
      (Multiset.eq_of_le_of_card_le hT_le (by rw [hcard5, ← Finset.card_def, hT_card])).symm
    rw [hfilter_eq, hT_eq]
    change (T.filter (fun z => ‖z‖ < 1)).card = 3
    have hn_r1 : ¬ ‖(r1 : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    have hn_r2 : ‖(r2 : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    have hn_0 : ‖((0 : ℝ) : ℂ)‖ < 1 := by norm_num
    have hn_h : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by norm_num
    have hn_1 : ¬ ‖((1 : ℝ) : ℂ)‖ < 1 := by norm_num
    have hfilt : T.filter (fun z => ‖z‖ < 1) = {(r2 : ℂ), ((0 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)} := by
      ext z
      simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hz⟩
        · exact absurd hz hn_r1
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hz hn_1
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hn_r2⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hn_0⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hn_h⟩
    rw [hfilt]
    have h20 := hne_c (by linarith : r2 ≠ 0)
    have h2h := hne_c (by linarith : r2 ≠ 1 / 2)
    have h0h := hne_c (by norm_num : (0 : ℝ) ≠ 1 / 2)
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h20, h2h⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact h0h),
      Finset.card_singleton]
  · rw [if_neg hmod1]
    have hB_m34 : 0 < B_r n (-3 / 4) :=
      B_r_sign_of_sin_neg hn hodd (by norm_num) (by simp [hmod1, hsin_m34])
    have hB_m14 : B_r n (-1 / 4) < 0 :=
      B_r_sign_of_sin_pos hn hodd (by norm_num) (by simp [hmod1, hsin_m14])
    have hr1 : ∃ r1 ∈ Ioo (-1 : ℝ) (-3 / 4), B_r n r1 = 0 :=
      intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ -3 / 4) hcont.continuousOn ⟨hB_m1, hB_m34⟩
    have hr2 : ∃ r2 ∈ Ioo (-3 / 4 : ℝ) (-1 / 4), B_r n r2 = 0 :=
      intermediate_value_Ioo' (by norm_num : (-3 / 4 : ℝ) ≤ -1 / 4) hcont.continuousOn ⟨hB_m14, hB_m34⟩
    rcases hr1 with ⟨r1, ⟨hr1_lo, hr1_hi⟩, hBr1⟩
    rcases hr2 with ⟨r2, ⟨hr2_lo, hr2_hi⟩, hBr2⟩
    let T : Finset ℂ := {(r1 : ℂ), (r2 : ℂ), ((0 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 : ℝ) : ℂ)}
    have hT_card : T.card = 5 := by
      have h12 := hne_c (by linarith : r1 ≠ r2)
      have h10 := hne_c (by linarith : r1 ≠ 0)
      have h1h := hne_c (by linarith : r1 ≠ 1 / 2)
      have h11 := hne_c (by linarith : r1 ≠ 1)
      have h20 := hne_c (by linarith : r2 ≠ 0)
      have h2h := hne_c (by linarith : r2 ≠ 1 / 2)
      have h21 := hne_c (by linarith : r2 ≠ 1)
      have h0h := hne_c (by norm_num : (0 : ℝ) ≠ 1 / 2)
      have h01 := hne_c (by norm_num : (0 : ℝ) ≠ 1)
      have hh1 := hne_c (by norm_num : (1 / 2 : ℝ) ≠ 1)
      simp only [T]
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h10, h1h, h11⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h20, h2h, h21⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h0h, h01⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]; exact hh1),
        Finset.card_singleton]
    have hT_le : T.val ≤ P.roots.filter (fun z => ‖z‖ < 5 / 4) := by
      rw [Multiset.le_iff_subset T.nodup]
      intro z hz
      simp only [T, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hroot_mem r1 hBr1 (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · exact hroot_mem r2 hBr2 (abs_lt.mpr ⟨by linarith, by linarith⟩)
      · exact hroot_mem 0 hB_0 (by norm_num)
      · exact hroot_mem (1 / 2) hB_half (by norm_num)
      · exact hroot_mem 1 hB_1 (by norm_num)
    have hT_eq : P.roots.filter (fun z => ‖z‖ < 5 / 4) = T.val :=
      (Multiset.eq_of_le_of_card_le hT_le (by rw [hcard5, ← Finset.card_def, hT_card])).symm
    rw [hfilter_eq, hT_eq]
    change (T.filter (fun z => ‖z‖ < 1)).card = 4
    have hn_r1 : ‖(r1 : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    have hn_r2 : ‖(r2 : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
    have hn_0 : ‖((0 : ℝ) : ℂ)‖ < 1 := by norm_num
    have hn_h : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by norm_num
    have hn_1 : ¬ ‖((1 : ℝ) : ℂ)‖ < 1 := by norm_num
    have hfilt : T.filter (fun z => ‖z‖ < 1) = {(r1 : ℂ), (r2 : ℂ), ((0 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)} := by
      ext z
      simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hz⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd hz hn_1
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, hn_r1⟩
        · exact ⟨Or.inr (Or.inl rfl), hn_r2⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hn_0⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hn_h⟩
    rw [hfilt]
    have h12 := hne_c (by linarith : r1 ≠ r2)
    have h10 := hne_c (by linarith : r1 ≠ 0)
    have h1h := hne_c (by linarith : r1 ≠ 1 / 2)
    have h20 := hne_c (by linarith : r2 ≠ 0)
    have h2h := hne_c (by linarith : r2 ≠ 1 / 2)
    have h0h := hne_c (by norm_num : (0 : ℝ) ≠ 1 / 2)
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h10, h1h⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h20, h2h⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact h0h),
      Finset.card_singleton]

theorem main_proof : ∀ n : ℕ, 63 < n →
    (((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).roots.filter fun z => ‖z‖ < 1).card =
      if n % 4 = 1 then 3 else 4 := by
  intro n hn
  rcases Nat.even_or_odd n with heven | hodd
  · have hmod : n % 4 ≠ 1 := by rcases heven with ⟨k, rfl⟩; omega
    rw [if_neg hmod]
    exact card_roots_even (by omega) heven
  · exact card_roots_odd (by omega) hodd

end OMA.S_oeis_a284849_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a284849.main := by
  intro n hn
  exact OMA.S_oeis_a284849_proof.main_proof n hn
