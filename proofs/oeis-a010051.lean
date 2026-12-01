import OMAStatements.S_oeis_a010051
import Mathlib

namespace OMA.A010051Proof

open OMA.S_oeis_a010051

lemma H_succ (n : ℕ) : H (n + 1) = (n + 1) * H n + n.factorial := by
  unfold H
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem]
  have hlast : (n + 1).factorial / (n + 1) = n.factorial := by
    rw [Nat.factorial_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
  have hsum : ∑ k ∈ Finset.Icc 1 n, (n + 1).factorial / k =
      (n + 1) * ∑ k ∈ Finset.Icc 1 n, n.factorial / k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial hk.1 hk.2)]
  rw [hlast, hsum, add_comm]

lemma H_mod_eq {n : ℕ} (hn : 1 ≤ n) : H n % n = (n - 1).factorial % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [H_succ, Nat.add_sub_cancel, Nat.mul_add_mod]

lemma H_succ_mod_eq {n : ℕ} (hn : 1 ≤ n) : H (n + 1) % n = (n - 1).factorial % n := by
  rw [H_succ]
  have hfact_dvd : n ∣ n.factorial := Nat.dvd_factorial hn (le_refl n)
  have hfact_mod : n.factorial % n = 0 := Nat.mod_eq_zero_of_dvd hfact_dvd
  rw [Nat.add_mod, hfact_mod, add_zero, Nat.mod_mod, Nat.mul_mod,
    Nat.add_mod_left, H_mod_eq hn, ← Nat.mul_mod, one_mul]

lemma composite_dvd_fact_pred {n : ℕ} (hn : 4 < n) (hnotp : ¬ n.Prime) :
    n ∣ (n - 1).factorial := by
  let d := n.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ n := Nat.minFac_dvd n
  have hd_ge2 : 2 ≤ d := hd_prime.two_le
  have hd_sq : d * d ≤ n := by
    simpa [d, sq] using Nat.minFac_sq_le_self (by omega) hnotp
  let e := n / d
  have hde : d * e = n := Nat.mul_div_cancel' hd_dvd
  have hd_le_e : d ≤ e := by nlinarith
  have he_lt_n : e < n := by nlinarith
  by_cases hlt : d < e
  · have h1 : d ∣ (e - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : d * e ∣ e.factorial := by
      have : e.factorial = e * (e - 1).factorial := by
        obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
        rw [hk, Nat.factorial_succ, Nat.add_sub_cancel]
      rw [this, mul_comm d e]
      exact mul_dvd_mul_left e h1
    rw [hde] at h2
    exact dvd_trans h2 (Nat.factorial_dvd_factorial (by omega))
  · have hdeq : d = e := by omega
    have hnsq : n = d * d := by rw [← hde, hdeq]
    have hd3 : 3 ≤ d := by nlinarith
    have h2d_le : 2 * d ≤ n - 1 := by
      have : 2 * d + 1 ≤ n := by nlinarith
      omega
    have h1 : d ∣ (2 * d - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : (2 * d) * d ∣ (2 * d).factorial := by
      have : (2 * d).factorial = (2 * d) * (2 * d - 1).factorial := by
        obtain ⟨k, hk⟩ : ∃ k, 2 * d = k + 1 := ⟨2 * d - 1, by omega⟩
        rw [hk, Nat.factorial_succ, Nat.add_sub_cancel]
      rw [this]
      exact mul_dvd_mul_left (2 * d) h1
    have h3 : n ∣ (2 * d) * d := ⟨2, by rw [hnsq]; ring⟩
    exact dvd_trans h3 (dvd_trans h2 (Nat.factorial_dvd_factorial h2d_le))

end OMA.A010051Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  unfold OMA.S_oeis_a010051.a
  have hprod : (OMA.S_oeis_a010051.H n * OMA.S_oeis_a010051.H (n + 1)) % n =
      ((n - 1).factorial * (n - 1).factorial) % n := by
    rw [Nat.mul_mod, OMA.A010051Proof.H_mod_eq hn, OMA.A010051Proof.H_succ_mod_eq hn,
      ← Nat.mul_mod]
  rw [hprod]
  by_cases hp : n.Prime
  · rw [if_pos hp]
    haveI : Fact n.Prime := ⟨hp⟩
    have hw : ((n - 1).factorial : ZMod n) = -1 := ZMod.wilsons_lemma n
    have hsq : (((n - 1).factorial * (n - 1).factorial : ℕ) : ZMod n) = (1 : ZMod n) := by
      push_cast
      rw [hw]
      ring
    have hmod : ((n - 1).factorial * (n - 1).factorial) % n = 1 % n := by
      have h1 := (ZMod.natCast_eq_natCast_iff' ((n - 1).factorial * (n - 1).factorial) 1 n).mp
      exact h1 (by simpa using hsq)
    rw [hmod, Nat.mod_eq_of_lt hp.one_lt]
  · rw [if_neg hp]
    by_cases h1 : n = 1
    · subst h1; simp
    · by_cases h4 : n = 4
      · subst h4; decide
      · have hn4 : 4 < n := by
          have : n ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
          have : n ≠ 3 := fun h => hp (h ▸ Nat.prime_three)
          omega
        have hdvd : n ∣ (n - 1).factorial := OMA.A010051Proof.composite_dvd_fact_pred hn4 hp
        symm
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd _)
