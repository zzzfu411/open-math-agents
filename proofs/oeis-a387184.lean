import OMAStatements.S_oeis_a387184
import Mathlib

namespace OMA.A387184Proof

open OMA.S_oeis_a387184

lemma contains_mul_sq (n m : ℕ) (hn : 1 < n) (hm : 1 < m) : contains (n ^ 2 * m) := by
  have hge : 4 * m ≤ n ^ 2 * m := Nat.mul_le_mul_right m (by nlinarith)
  refine ⟨m - 1, m, n ^ 2 * m - 1, (m - 1).factorial * (n ^ 2 * m - 1).factorial * (n * m),
    by omega, by omega, by omega, by omega, ?_⟩
  have hm1 : m = (m - 1) + 1 := by omega
  have hd1 : n ^ 2 * m = (n ^ 2 * m - 1) + 1 := by omega
  have hfacm : m.factorial = m * (m - 1).factorial := by
    conv_lhs => rw [hm1]
    rw [Nat.factorial_succ, ← hm1]
  have hfacd : (n ^ 2 * m).factorial = (n ^ 2 * m) * (n ^ 2 * m - 1).factorial := by
    conv_lhs => rw [hd1]
    rw [Nat.factorial_succ, ← hd1]
  rw [hfacm, hfacd]
  ring

lemma contains_prime_sq (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) : contains (p ^ 2) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hge : 9 ≤ p ^ 2 := by nlinarith
  refine ⟨3, 4, p ^ 2 - 1, (3 : ℕ).factorial * (p ^ 2 - 1).factorial * (2 * p),
    by omega, by omega, by omega, by omega, ?_⟩
  have hd1 : p ^ 2 = (p ^ 2 - 1) + 1 := by omega
  have h4 : (4 : ℕ).factorial = 4 * (3 : ℕ).factorial := by decide
  have hfacd : (p ^ 2).factorial = p ^ 2 * (p ^ 2 - 1).factorial := by
    conv_lhs => rw [hd1]
    rw [Nat.factorial_succ, ← hd1]
  rw [h4, hfacd]
  ring

lemma contains_not_squarefree (d : ℕ) (hd : 0 < d) (hnsf : ¬ Squarefree d) (hd4 : d ≠ 4) :
    contains d := by
  rw [Nat.squarefree_iff_prime_squarefree] at hnsf
  push Not at hnsf
  obtain ⟨p, hp, hdiv⟩ := hnsf
  rcases hdiv with ⟨m, rfl⟩
  have hm0 : 0 < m := by
    by_contra h
    have hm : m = 0 := by omega
    subst hm
    simp at hd
  by_cases hm1 : m = 1
  · subst hm1
    simp only [mul_one] at hd4 ⊢
    have hodd : Odd p := by
      rcases hp.eq_two_or_odd' with rfl | h
      · exact absurd rfl hd4
      · exact h
    have hsq : p * p = p ^ 2 := by ring
    rw [hsq]
    exact contains_prime_sq p hp hodd
  · have hsq : p * p * m = p ^ 2 * m := by ring
    rw [hsq]
    exact contains_mul_sq p m hp.one_lt (by omega)

lemma not_contains_four : ¬ contains 4 := by
  rintro ⟨a, b, c, z, ha, hab, hbc, hcd, heq⟩
  have ha1 : a = 1 := by omega
  have hb2 : b = 2 := by omega
  have hc3 : c = 3 := by omega
  subst ha1 hb2 hc3
  have h288 : (1 : ℕ).factorial * (2 : ℕ).factorial * (3 : ℕ).factorial * (4 : ℕ).factorial = 288 := by decide
  rw [h288] at heq
  have hz : z ≤ 16 ∨ 17 ≤ z := by omega
  rcases hz with h | h <;> nlinarith

end OMA.A387184Proof

open OMA.A387184Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a387184.main :=
  ⟨contains_mul_sq, contains_prime_sq, contains_not_squarefree, not_contains_four⟩
