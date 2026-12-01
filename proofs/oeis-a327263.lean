import OMAStatements.S_oeis_a327263
import Mathlib

namespace OMA.A327263Proof

open OMA.S_oeis_a327263

lemma U3_eq_two_mul_iff {a b m : ℕ} (ha : 1 < a) (hb : 1 < b) :
    U 3 a b = 2 * m ↔
      (a % 2 = 0 ∧ b % 2 = 0 ∧ 3 * (a / 2) * (b / 2) = m) ∨
      (a % 2 = 0 ∧ b % 2 = 1 ∧ (a / 2) * (3 * (b / 2) + 1) = m) ∨
      (a % 2 = 1 ∧ b % 2 = 0 ∧ (b / 2) * (3 * (a / 2) + 1) = m) := by
  unfold U offset
  by_cases ha2 : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0
  · simp [ha2, hb2]
    have hae : a = 2 * (a / 2) := by omega
    have hbe : b = 2 * (b / 2) := by omega
    constructor <;> intro h <;> nlinarith
  · have hb1 : b % 2 = 1 := by omega
    simp [ha2, hb2, hb1]
    have hae : a = 2 * (a / 2) := by omega
    constructor <;> intro h <;> nlinarith
  · have ha1 : a % 2 = 1 := by omega
    simp [ha2, hb2, ha1]
    have hbe : b = 2 * (b / 2) := by omega
    constructor <;> intro h <;> nlinarith
  · have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    simp [ha2, hb2]
    intro h
    set e := 3 * (a / 2) * (b / 2)
    have h6 : 2 * 3 * (a / 2) * (b / 2) = 2 * e := by dsimp [e]; ring
    rw [h6] at h
    omega

end OMA.A327263Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a327263.main := by
  intro x hx2 hx_even
  set m := x / 2
  have hxm : x = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  constructor
  · intro hrow
    rcases hrow with ⟨_, hno⟩
    have hm_mod3_ne0 : m % 3 ≠ 0 := by
      intro h0
      have hdiv : 1 ≤ m / 3 := by omega
      apply hno
      refine ⟨2, 2 * (m / 3), by omega, by omega, ?_⟩
      rw [hxm, OMA.A327263Proof.U3_eq_two_mul_iff (by omega) (by omega)]
      left
      refine ⟨by omega, by omega, ?_⟩
      omega
    have hm_mod3_ne1 : m % 3 ≠ 1 := by
      intro h1
      have hdiv : 1 ≤ m / 3 := by omega
      apply hno
      refine ⟨2, 2 * (m / 3) + 1, by omega, by omega, ?_⟩
      rw [hxm, OMA.A327263Proof.U3_eq_two_mul_iff (by omega) (by omega)]
      right; left
      refine ⟨by omega, by omega, ?_⟩
      omega
    have hm_mod3 : m % 3 = 2 := by omega
    refine ⟨by omega, 2, m, Nat.prime_two, ?_, hxm⟩
    by_contra hnotp
    let r := m.minFac
    have hr_prime : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd : r ∣ m := Nat.minFac_dvd m
    have hr_ge2 : 2 ≤ r := hr_prime.two_le
    have hr_lt : r < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hr_dvd) (fun h => hnotp (h ▸ hr_prime))
    let s := m / r
    have hrs : r * s = m := Nat.mul_div_cancel' hr_dvd
    have hs_ge2 : 2 ≤ s := by
      by_contra hlt
      have hs1 : s = 1 := by
        have : 0 < s := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) (by omega)
        omega
      rw [hs1, mul_one] at hrs
      omega
    have hr_ne0 : r % 3 ≠ 0 := by
      intro h0
      have : m % 3 = 0 := by
        rw [← hrs, Nat.mul_mod, h0]; simp
      omega
    have hs_ne0 : s % 3 ≠ 0 := by
      intro h0
      have : m % 3 = 0 := by
        rw [← hrs, Nat.mul_mod, h0]; simp
      omega
    by_cases hr1 : r % 3 = 1
    · have hrdiv : 1 ≤ r / 3 := by omega
      apply hno
      refine ⟨2 * s, 2 * (r / 3) + 1, by omega, by omega, ?_⟩
      rw [hxm, OMA.A327263Proof.U3_eq_two_mul_iff (by omega) (by omega)]
      right; left
      refine ⟨by omega, by omega, ?_⟩
      have h1 : 2 * s / 2 = s := by omega
      have h2 : (2 * (r / 3) + 1) / 2 = r / 3 := by omega
      rw [h1, h2]
      have h3 : 3 * (r / 3) + 1 = r := by omega
      rw [h3, mul_comm, hrs]
    · by_cases hs1 : s % 3 = 1
      · have hsdiv : 1 ≤ s / 3 := by omega
        apply hno
        refine ⟨2 * r, 2 * (s / 3) + 1, by omega, by omega, ?_⟩
        rw [hxm, OMA.A327263Proof.U3_eq_two_mul_iff (by omega) (by omega)]
        right; left
        refine ⟨by omega, by omega, ?_⟩
        have h1 : 2 * r / 2 = r := by omega
        have h2 : (2 * (s / 3) + 1) / 2 = s / 3 := by omega
        rw [h1, h2]
        have h3 : 3 * (s / 3) + 1 = s := by omega
        rw [h3, hrs]
      · have hr2 : r % 3 = 2 := by omega
        have hs2 : s % 3 = 2 := by omega
        have hmul : m % 3 = 1 := by
          rw [← hrs, Nat.mul_mod, hr2, hs2]
        omega
  · rintro ⟨hx6, p, q, hp, hq, hpq⟩
    have hm_mod3 : m % 3 = 2 := by omega
    have hm_prime : m.Prime := by
      have h2dvd : 2 ∣ p * q := by omega
      rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2dvd with h2p | h2q
      · have hp2 : p = 2 := (hp.eq_one_or_self_of_dvd 2 h2p).resolve_left (by omega) |>.symm
        rw [hp2] at hpq
        have hmq : m = q := by omega
        rwa [hmq]
      · have hq2 : q = 2 := (hq.eq_one_or_self_of_dvd 2 h2q).resolve_left (by omega) |>.symm
        rw [hq2] at hpq
        have hmp : m = p := by omega
        rwa [hmp]
    refine ⟨by omega, ?_⟩
    rintro ⟨a, b, ha, hb, hab⟩
    rw [hxm, OMA.A327263Proof.U3_eq_two_mul_iff ha hb] at hab
    rcases hab with ⟨_, _, h⟩ | ⟨_, hb1, h⟩ | ⟨ha1, _, h⟩
    · have : m % 3 = 0 := by rw [← h, mul_assoc]; exact Nat.mul_mod_right 3 _
      omega
    · have hd_dvd : 3 * (b / 2) + 1 ∣ m := ⟨a / 2, by linarith⟩
      have hd_gt1 : 1 < 3 * (b / 2) + 1 := by omega
      have hd_eq : 3 * (b / 2) + 1 = m :=
        (hm_prime.eq_one_or_self_of_dvd _ hd_dvd).resolve_left (by omega)
      omega
    · have hd_dvd : 3 * (a / 2) + 1 ∣ m := ⟨b / 2, by linarith⟩
      have hd_gt1 : 1 < 3 * (a / 2) + 1 := by omega
      have hd_eq : 3 * (a / 2) + 1 = m :=
        (hm_prime.eq_one_or_self_of_dvd _ hd_dvd).resolve_left (by omega)
      omega
