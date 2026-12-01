import OMAStatements.S_oeis_a349827
import Mathlib

namespace OMA.A349827Proof

open OMA.S_oeis_a349827

lemma two_pow_le_prod : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod
  | [], _ => by simp
  | a :: r, h => by
    have ha : 2 ≤ a := h a (by simp)
    have hr : 2 ^ r.length ≤ r.prod := two_pow_le_prod r (fun p hp => h p (by simp [hp]))
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul ha hr

lemma exists_max_bound : ∀ l : List ℕ, l ≠ [] → (∀ p ∈ l, 2 ≤ p) →
    ∃ M ∈ l, l.sum ≤ l.length * M ∧ 2 ^ (l.length - 1) * M ≤ l.prod
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => ⟨a, by simp, by simp, by simp⟩
  | a :: b :: r, _, h => by
    have ha : 2 ≤ a := h a (by simp)
    have hr : ∀ p ∈ b :: r, 2 ≤ p := fun p hp => h p (by simp [hp])
    obtain ⟨M0, hM0_mem, hM0_sum, hM0_prod⟩ := exists_max_bound (b :: r) (List.cons_ne_nil _ _) hr
    by_cases hcmp : M0 ≤ a
    · refine ⟨a, by simp, ?_, ?_⟩
      · simp only [List.sum_cons, List.length_cons]
        have h1 : b + r.sum ≤ (r.length + 1) * M0 := by simpa using hM0_sum
        have h2 : (r.length + 1) * M0 ≤ (r.length + 1) * a := Nat.mul_le_mul_left _ hcmp
        linarith
      · simp only [List.length_cons, Nat.add_sub_cancel, List.prod_cons]
        have hp : 2 ^ (r.length + 1) ≤ b * r.prod := by simpa using two_pow_le_prod (b :: r) hr
        rw [mul_comm (2 ^ (r.length + 1)) a]
        exact Nat.mul_le_mul_left a hp
    · refine ⟨M0, by simp [hM0_mem], ?_, ?_⟩
      · simp only [List.sum_cons, List.length_cons]
        have h1 : b + r.sum ≤ (r.length + 1) * M0 := by simpa using hM0_sum
        linarith
      · simp only [List.length_cons, Nat.add_sub_cancel, List.prod_cons]
        rw [pow_succ', mul_assoc]
        have hM0_prod' : 2 ^ r.length * M0 ≤ b * r.prod := by simpa using hM0_prod
        exact Nat.mul_le_mul ha hM0_prod'

lemma sq_add_five_le_two_pow : ∀ k : ℕ, 7 ≤ k → k ^ 2 + 5 ≤ 2 ^ (k - 1)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, hk => by omega
  | 5, hk => by omega
  | 6, hk => by omega
  | 7, _ => by norm_num
  | k + 8, _ => by
    have ih := sq_add_five_le_two_pow (k + 7) (by omega)
    have hpow : 2 ^ (k + 8 - 1) = 2 * 2 ^ (k + 7 - 1) := by
      have : k + 8 - 1 = (k + 7 - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    nlinarith

lemma list_bound_len_ge_7 {l : List ℕ} (hl : 7 ≤ l.length) (h2 : ∀ p ∈ l, 2 ≤ p) :
    l.length * l.sum + 10 ≤ l.prod := by
  have hne : l ≠ [] := by intro h; simp [h] at hl
  obtain ⟨M, hM_mem, hsum, hprod⟩ := exists_max_bound l hne h2
  have hM2 : 2 ≤ M := h2 M hM_mem
  have hsq := sq_add_five_le_two_pow l.length hl
  have h1 : l.length * l.sum ≤ l.length ^ 2 * M := by
    calc l.length * l.sum ≤ l.length * (l.length * M) := Nat.mul_le_mul_left _ hsum
      _ = l.length ^ 2 * M := by ring
  have h2' : (l.length ^ 2 + 5) * M ≤ 2 ^ (l.length - 1) * M := Nat.mul_le_mul_right M hsq
  nlinarith

lemma primeFactorsList_mul_perm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.Perm (a.primeFactorsList ++ b.primeFactorsList) := by
  apply List.Perm.symm
  apply Nat.primeFactorsList_unique
  · rw [List.prod_append, Nat.prod_primeFactorsList ha, Nat.prod_primeFactorsList hb]
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact Nat.prime_of_mem_primeFactorsList hp
    · exact Nat.prime_of_mem_primeFactorsList hp

lemma len3_bound {a b c : ℕ} (ha_p : a.Prime) (hb_p : b.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) (h100 : 100 ≤ a * (b * c)) :
    3 * (a + b + c) + 10 ≤ a * (b * c) := by
  have ha2 : 2 ≤ a := ha_p.two_le
  by_cases ha : a = 2
  · subst ha
    by_cases hb : b = 2
    · subst hb; omega
    · by_cases hb3 : b = 3
      · subst hb3; omega
      · have hb5 : 5 ≤ b := by
          have : b ≠ 4 := fun h => by subst h; norm_num at hb_p
          omega
        nlinarith
  · have ha3 : 3 ≤ a := by omega
    have hb3 : 3 ≤ b := by omega
    have hc5 : 5 ≤ c := by
      by_contra hlt
      have hc4 : c ≤ 4 := by omega
      have hb4 : b ≤ 4 := by omega
      have ha4 : a ≤ 4 := by omega
      have hbc16 : b * c ≤ 4 * 4 := Nat.mul_le_mul hb4 hc4
      have habc : a * (b * c) ≤ 4 * (4 * 4) := Nat.mul_le_mul ha4 hbc16
      omega
    set P := a * b
    have hP9 : 9 ≤ P := Nat.mul_le_mul ha3 hb3
    have hsumP : 3 * (a + b) ≤ 2 * P := by dsimp [P]; nlinarith
    have hPc : a * (b * c) = P * c := by dsimp [P]; ring
    rw [hPc]
    nlinarith

lemma len4_bound {a b c d : ℕ} (ha2 : 2 ≤ a) (hd_p : d.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (h100 : 100 ≤ a * (b * (c * d))) :
    4 * (a + b + c + d) + 10 ≤ a * (b * (c * d)) := by
  have hb2 : 2 ≤ b := by omega
  have hc2 : 2 ≤ c := by omega
  set BC := b * c
  have hBC4 : 4 ≤ BC := Nat.mul_le_mul hb2 hc2
  have hBCsum : b + c ≤ BC := by dsimp [BC]; nlinarith
  set Q := a * BC
  have hQ8 : 8 ≤ Q := Nat.mul_le_mul ha2 hBC4
  have hsumQ : 4 * (a + b + c) ≤ 3 * Q := by
    have : 4 * (a + BC) ≤ 3 * (a * BC) := by nlinarith
    dsimp [Q]; omega
  have hprod_eq : a * (b * (c * d)) = Q * d := by dsimp [Q, BC]; ring
  rw [hprod_eq] at h100 ⊢
  by_cases hd3 : d ≤ 3
  · have hb3 : b ≤ 3 := by omega
    have hc3 : c ≤ 3 := by omega
    have ha3 : a ≤ 3 := by omega
    have hBC9 : BC ≤ 3 * 3 := Nat.mul_le_mul hb3 hc3
    have hQ27 : Q ≤ 3 * (3 * 3) := Nat.mul_le_mul ha3 hBC9
    have hQd81 : Q * d ≤ 3 * (3 * 3) * 3 := Nat.mul_le_mul hQ27 hd3
    omega
  · by_cases hd5 : d = 5
    · subst hd5; have : 20 ≤ Q := by omega
      nlinarith
    · by_cases hd7 : d = 7
      · subst hd7; have : 15 ≤ Q := by omega
        nlinarith
      · by_cases hd11 : d = 11
        · subst hd11; have : 10 ≤ Q := by omega
          nlinarith
        · have hd13 : 13 ≤ d := by
            have hne : d ≠ 4 ∧ d ≠ 6 ∧ d ≠ 8 ∧ d ≠ 9 ∧ d ≠ 10 ∧ d ≠ 12 := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> norm_num at hd_p
            omega
          nlinarith

lemma len5_bound {a b c d e : ℕ} (ha2 : 2 ≤ a) (he_p : e.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (h100 : 100 ≤ a * (b * (c * (d * e)))) :
    5 * (a + b + c + d + e) + 10 ≤ a * (b * (c * (d * e))) := by
  have hb2 : 2 ≤ b := by omega
  have hc2 : 2 ≤ c := by omega
  have hd2 : 2 ≤ d := by omega
  by_cases he3 : e ≤ 3
  · omega
  · have he5 : 5 ≤ e := by
      have : e ≠ 4 := fun h => by subst h; norm_num at he_p
      omega
    set X := a * b
    set Y := c * d
    have hX4 : 4 ≤ X := Nat.mul_le_mul ha2 hb2
    have hY4 : 4 ≤ Y := Nat.mul_le_mul hc2 hd2
    have hXsum : a + b ≤ X := by dsimp [X]; nlinarith
    have hYsum : c + d ≤ Y := by dsimp [Y]; nlinarith
    set Q := X * Y
    have hQ16 : 16 ≤ Q := Nat.mul_le_mul hX4 hY4
    have h2sum : 2 * (a + b + c + d) ≤ Q := by
      have : 2 * (X + Y) ≤ X * Y := by nlinarith
      dsimp [Q]; omega
    have hprod_eq : a * (b * (c * (d * e))) = Q * e := by dsimp [Q, X, Y]; ring
    rw [hprod_eq]
    nlinarith

lemma len6_bound {a b c d e f : ℕ} (ha2 : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) (hef : e ≤ f)
    (h100 : 100 ≤ a * (b * (c * (d * (e * f))))) :
    6 * (a + b + c + d + e + f) + 10 ≤ a * (b * (c * (d * (e * f)))) := by
  have hb2 : 2 ≤ b := by omega
  have hc2 : 2 ≤ c := by omega
  have hd2 : 2 ≤ d := by omega
  have he2 : 2 ≤ e := by omega
  by_cases hf2 : f ≤ 2
  · have : a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2 ∧ e = 2 ∧ f = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    omega
  · have hf3 : 3 ≤ f := by omega
    set X := a * b
    set Y := c * d
    have hX4 : 4 ≤ X := Nat.mul_le_mul ha2 hb2
    have hY4 : 4 ≤ Y := Nat.mul_le_mul hc2 hd2
    have hXsum : a + b ≤ X := by dsimp [X]; nlinarith
    have hYsum : c + d ≤ Y := by dsimp [Y]; nlinarith
    set R := X * Y
    have hR16 : 16 ≤ R := Nat.mul_le_mul hX4 hY4
    have h2sum : 2 * (a + b + c + d) ≤ R := by
      have : 2 * (X + Y) ≤ X * Y := by nlinarith
      dsimp [R]; omega
    set Q := R * e
    have hQ32 : 32 ≤ Q := Nat.mul_le_mul hR16 he2
    have h3sum : 3 * (a + b + c + d + e) ≤ Q := by
      have : 3 * (R + 2 * e) ≤ 2 * (R * e) := by nlinarith
      dsimp [Q]; omega
    have hprod_eq : a * (b * (c * (d * (e * f)))) = Q * f := by dsimp [Q, R, X, Y]; ring
    rw [hprod_eq]
    have h6f : 6 * f + 10 ≤ Q * (f - 2) := by
      have : 32 * (f - 2) ≤ Q * (f - 2) := Nat.mul_le_mul_right _ hQ32
      omega
    have hQsplit : Q * f = 2 * Q + Q * (f - 2) := by
      have hsub : f = 2 + (f - 2) := by omega
      calc Q * f = Q * (2 + (f - 2)) := by rw [← hsub]
        _ = 2 * Q + Q * (f - 2) := by ring
    omega

lemma step_add_ten_le_of_len_ge_3 {n : ℕ} (hn : 100 ≤ n) (hlen : 3 ≤ n.primeFactorsList.length) :
    step n + 10 ≤ n := by
  unfold step
  have hn0 : n ≠ 0 := by omega
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn0
  have hprime : ∀ p ∈ n.primeFactorsList, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have h2 : ∀ p ∈ n.primeFactorsList, 2 ≤ p := fun p hp => (hprime p hp).two_le
  have hsort : n.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted n).pairwise
  by_cases h7 : 7 ≤ n.primeFactorsList.length
  · calc n.primeFactorsList.length * n.primeFactorsList.sum + 10
        ≤ n.primeFactorsList.prod := list_bound_len_ge_7 h7 h2
      _ = n := hprod
  match heq : n.primeFactorsList with
  | [] => rw [heq] at hlen; simp at hlen
  | [_] => rw [heq] at hlen; simp at hlen
  | [_, _] => rw [heq] at hlen; simp at hlen
  | [a, b, c] =>
    rw [heq] at hprod hprime hsort
    simp only [List.prod_cons, List.prod_nil, mul_one, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hprod hsort
    rw [← hprod]
    simpa [List.length_cons, List.sum_cons, add_assoc] using
      len3_bound (hprime a (by simp)) (hprime b (by simp)) hsort.1.1 hsort.2.1 (by omega)
  | [a, b, c, d] =>
    rw [heq] at hprod hprime h2 hsort
    simp only [List.prod_cons, List.prod_nil, mul_one, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hprod hsort
    rw [← hprod]
    simpa [List.length_cons, List.sum_cons, add_assoc] using
      len4_bound (h2 a (by simp)) (hprime d (by simp)) hsort.1.1 hsort.2.1.1 hsort.2.2.1 (by omega)
  | [a, b, c, d, e] =>
    rw [heq] at hprod hprime h2 hsort
    simp only [List.prod_cons, List.prod_nil, mul_one, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hprod hsort
    rw [← hprod]
    simpa [List.length_cons, List.sum_cons, add_assoc] using
      len5_bound (h2 a (by simp)) (hprime e (by simp)) hsort.1.1 hsort.2.1.1 hsort.2.2.1.1 hsort.2.2.2.1 (by omega)
  | [a, b, c, d, e, f] =>
    rw [heq] at hprod h2 hsort
    simp only [List.prod_cons, List.prod_nil, mul_one, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hprod hsort
    rw [← hprod]
    simpa [List.length_cons, List.sum_cons, add_assoc] using
      len6_bound (h2 a (by simp)) hsort.1.1 hsort.2.1.1 hsort.2.2.1.1 hsort.2.2.2.1.1 hsort.2.2.2.2.1 (by omega)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [heq] at h7
    simp at h7

lemma step_two_mul_prime {q : ℕ} (hq : q.Prime) : step (2 * q) = 2 * q + 4 := by
  unfold step
  have hperm : (2 * q).primeFactorsList.Perm [2, q] := by
    have h := primeFactorsList_mul_perm (show (2 : ℕ) ≠ 0 by norm_num) hq.ne_zero
    rw [Nat.primeFactorsList_prime Nat.prime_two, Nat.primeFactorsList_prime hq] at h
    simpa using h
  rw [hperm.length_eq, hperm.sum_eq]
  simp; ring

lemma primeFactorsList_length_ge_three_of_six_mul {m : ℕ} (hm : 2 ≤ m) :
    3 ≤ (6 * m).primeFactorsList.length := by
  have hperm := primeFactorsList_mul_perm (show (6 : ℕ) ≠ 0 by norm_num) (by omega : m ≠ 0)
  rw [hperm.length_eq, List.length_append]
  have h6 : (6 : ℕ).primeFactorsList.length = 2 := by
    have h := (Nat.primeFactorsList_unique (n := 6) (l := [2, 3]) (by norm_num)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)).symm
    rw [h.length_eq]; rfl
  have hm_pos : 1 ≤ m.primeFactorsList.length := by
    by_contra h0
    have hnil : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [hnil] at hprod
    simp at hprod
    omega
  omega

lemma primeFactorsList_length_ge_three_of_two_mul_comp {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
    3 ≤ (2 * m).primeFactorsList.length := by
  have hperm := primeFactorsList_mul_perm (show (2 : ℕ) ≠ 0 by norm_num) (by omega : m ≠ 0)
  rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime Nat.prime_two]
  have hm_ge2 : 2 ≤ m.primeFactorsList.length := by
    by_contra hlt
    have hcases : m.primeFactorsList.length = 0 ∨ m.primeFactorsList.length = 1 := by omega
    rcases hcases with h0 | h1
    · have hnil : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero h0
      have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
      rw [hnil] at hprod; simp at hprod; omega
    · rcases List.length_eq_one_iff.mp h1 with ⟨p, hp⟩
      have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
      rw [hp] at hprod; simp at hprod; subst hprod
      exact hnp hp_prime
  simp only [List.length_singleton]
  omega

lemma three_step_descent {n : ℕ} (hn : 100 ≤ n) (hnp : ¬ n.Prime) :
    step n < n ∨ step (step n) < n ∨ step (step (step n)) < n := by
  have hn0 : n ≠ 0 := by omega
  have hlen_ge2 : 2 ≤ n.primeFactorsList.length := by
    by_contra hlt
    have hcases : n.primeFactorsList.length = 0 ∨ n.primeFactorsList.length = 1 := by omega
    rcases hcases with h0 | h1
    · have hnil : n.primeFactorsList = [] := List.eq_nil_of_length_eq_zero h0
      have hprod := Nat.prod_primeFactorsList hn0
      rw [hnil] at hprod; simp at hprod; omega
    · rcases List.length_eq_one_iff.mp h1 with ⟨p, hp⟩
      have hprod := Nat.prod_primeFactorsList hn0
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
      rw [hp] at hprod; simp at hprod; subst hprod
      exact hnp hp_prime
  by_cases hlen3 : 3 ≤ n.primeFactorsList.length
  · left
    have := step_add_ten_le_of_len_ge_3 hn hlen3
    omega
  · have hlen2 : n.primeFactorsList.length = 2 := by omega
    rcases List.length_eq_two.mp hlen2 with ⟨p, q, heq⟩
    have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn0
    have hsort : n.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted n).pairwise
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [heq]; simp)
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [heq]; simp)
    rw [heq] at hprod hsort
    simp only [List.prod_cons, List.prod_nil, mul_one, List.pairwise_cons, List.mem_singleton,
      forall_eq] at hprod hsort
    have hpq : p ≤ q := hsort.1
    by_cases hp2 : p = 2
    · subst hp2
      subst hprod
      have hq50 : 50 ≤ q := by omega
      have hs1 : step (2 * q) = 2 * q + 4 := step_two_mul_prime hq
      have hq3 : q % 3 ≠ 0 := by
        intro h0
        have := (hq.dvd_iff_eq (by norm_num)).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      by_cases hmod : q % 3 = 1
      · right; left
        rw [hs1]
        have h6 : 2 * q + 4 = 6 * ((q + 2) / 3) := by omega
        have hlen_s1 : 3 ≤ (2 * q + 4).primeFactorsList.length := by
          rw [h6]; exact primeFactorsList_length_ge_three_of_six_mul (by omega)
        have := step_add_ten_le_of_len_ge_3 (by omega) hlen_s1
        omega
      · have hmod2 : q % 3 = 2 := by omega
        by_cases hq2p : (q + 2).Prime
        · right; right
          have h2q4 : 2 * q + 4 = 2 * (q + 2) := by ring
          rw [hs1, h2q4, step_two_mul_prime hq2p]
          have h2q8 : 2 * (q + 2) + 4 = 6 * ((q + 4) / 3) := by omega
          have hlen_s2 : 3 ≤ (2 * (q + 2) + 4).primeFactorsList.length := by
            rw [h2q8]; exact primeFactorsList_length_ge_three_of_six_mul (by omega)
          have := step_add_ten_le_of_len_ge_3 (by omega) hlen_s2
          omega
        · right; left
          have h2q4 : 2 * q + 4 = 2 * (q + 2) := by ring
          rw [hs1, h2q4]
          have hlen_s1 : 3 ≤ (2 * (q + 2)).primeFactorsList.length :=
            primeFactorsList_length_ge_three_of_two_mul_comp (by omega) hq2p
          have := step_add_ten_le_of_len_ge_3 (by omega) hlen_s1
          omega
    · left
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hq10 : 10 ≤ q := by
        by_contra hlt
        have hp9 : p ≤ 9 := by omega
        have hq9 : q ≤ 9 := by omega
        have : p * q ≤ 9 * 9 := Nat.mul_le_mul hp9 hq9
        omega
      unfold step
      rw [heq]
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, add_zero]
      nlinarith

lemma step_eq (n : ℕ) (l : List ℕ) (hprod : l.prod = n) (hp : ∀ p ∈ l, p.Prime) :
    step n = l.length * l.sum := by
  have h := (Nat.primeFactorsList_unique hprod hp).symm
  unfold step
  rw [h.length_eq, h.sum_eq]

lemma reach_step {n m : ℕ} (hs : step n = m) (hm : ∃ k, terminal (step^[k] m)) :
    ∃ k, terminal (step^[k] n) := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨k + 1, by rw [Function.iterate_succ_apply, hs]; exact hk⟩

lemma reach_0 : ∃ k, terminal (step^[k] 0) := ⟨0, Or.inl rfl⟩
lemma reach_2 : ∃ k, terminal (step^[k] 2) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_3 : ∃ k, terminal (step^[k] 3) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_5 : ∃ k, terminal (step^[k] 5) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_7 : ∃ k, terminal (step^[k] 7) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_11 : ∃ k, terminal (step^[k] 11) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_13 : ∃ k, terminal (step^[k] 13) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_17 : ∃ k, terminal (step^[k] 17) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_19 : ∃ k, terminal (step^[k] 19) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_23 : ∃ k, terminal (step^[k] 23) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_27 : ∃ k, terminal (step^[k] 27) := ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩
lemma reach_28 : ∃ k, terminal (step^[k] 28) := ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
lemma reach_29 : ∃ k, terminal (step^[k] 29) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_30 : ∃ k, terminal (step^[k] 30) := ⟨0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
lemma reach_31 : ∃ k, terminal (step^[k] 31) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_33 : ∃ k, terminal (step^[k] 33) := ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
lemma reach_37 : ∃ k, terminal (step^[k] 37) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_41 : ∃ k, terminal (step^[k] 41) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_43 : ∃ k, terminal (step^[k] 43) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_47 : ∃ k, terminal (step^[k] 47) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_53 : ∃ k, terminal (step^[k] 53) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_59 : ∃ k, terminal (step^[k] 59) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_61 : ∃ k, terminal (step^[k] 61) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_67 : ∃ k, terminal (step^[k] 67) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_71 : ∃ k, terminal (step^[k] 71) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_73 : ∃ k, terminal (step^[k] 73) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_79 : ∃ k, terminal (step^[k] 79) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_83 : ∃ k, terminal (step^[k] 83) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_89 : ∃ k, terminal (step^[k] 89) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_97 : ∃ k, terminal (step^[k] 97) := ⟨0, Or.inr (Or.inl (by norm_num))⟩
lemma reach_1 : ∃ k, terminal (step^[k] 1) := reach_step (by unfold step; simp) reach_0
lemma reach_20 : ∃ k, terminal (step^[k] 20) := reach_step (step_eq 20 [2, 2, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_27
lemma reach_26 : ∃ k, terminal (step^[k] 26) := reach_step (step_eq 26 [2, 13] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_30
lemma reach_45 : ∃ k, terminal (step^[k] 45) := reach_step (step_eq 45 [3, 3, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_33
lemma reach_49 : ∃ k, terminal (step^[k] 49) := reach_step (step_eq 49 [7, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_28
lemma reach_21 : ∃ k, terminal (step^[k] 21) := reach_step (step_eq 21 [3, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_20
lemma reach_22 : ∃ k, terminal (step^[k] 22) := reach_step (step_eq 22 [2, 11] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_26
lemma reach_25 : ∃ k, terminal (step^[k] 25) := reach_step (step_eq 25 [5, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_20
lemma reach_44 : ∃ k, terminal (step^[k] 44) := reach_step (step_eq 44 [2, 2, 11] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_45
lemma reach_12 : ∃ k, terminal (step^[k] 12) := reach_step (step_eq 12 [2, 2, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_21
lemma reach_40 : ∃ k, terminal (step^[k] 40) := reach_step (step_eq 40 [2, 2, 2, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_44
lemma reach_54 : ∃ k, terminal (step^[k] 54) := reach_step (step_eq 54 [2, 3, 3, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_44
lemma reach_57 : ∃ k, terminal (step^[k] 57) := reach_step (step_eq 57 [3, 19] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_44
lemma reach_85 : ∃ k, terminal (step^[k] 85) := reach_step (step_eq 85 [5, 17] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_44
lemma reach_9 : ∃ k, terminal (step^[k] 9) := reach_step (step_eq 9 [3, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_12
lemma reach_36 : ∃ k, terminal (step^[k] 36) := reach_step (step_eq 36 [2, 2, 3, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_40
lemma reach_51 : ∃ k, terminal (step^[k] 51) := reach_step (step_eq 51 [3, 17] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_40
lemma reach_78 : ∃ k, terminal (step^[k] 78) := reach_step (step_eq 78 [2, 3, 13] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_54
lemma reach_91 : ∃ k, terminal (step^[k] 91) := reach_step (step_eq 91 [7, 13] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_40
lemma reach_24 : ∃ k, terminal (step^[k] 24) := reach_step (step_eq 24 [2, 2, 2, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_36
lemma reach_42 : ∃ k, terminal (step^[k] 42) := reach_step (step_eq 42 [2, 3, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_36
lemma reach_50 : ∃ k, terminal (step^[k] 50) := reach_step (step_eq 50 [2, 5, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_36
lemma reach_52 : ∃ k, terminal (step^[k] 52) := reach_step (step_eq 52 [2, 2, 13] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_51
lemma reach_65 : ∃ k, terminal (step^[k] 65) := reach_step (step_eq 65 [5, 13] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_36
lemma reach_74 : ∃ k, terminal (step^[k] 74) := reach_step (step_eq 74 [2, 37] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_78
lemma reach_77 : ∃ k, terminal (step^[k] 77) := reach_step (step_eq 77 [7, 11] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_36
lemma reach_96 : ∃ k, terminal (step^[k] 96) := reach_step (step_eq 96 [2, 2, 2, 2, 2, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)) reach_78
lemma reach_99 : ∃ k, terminal (step^[k] 99) := reach_step (step_eq 99 [3, 3, 11] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_51
lemma reach_18 : ∃ k, terminal (step^[k] 18) := reach_step (step_eq 18 [2, 3, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_24
lemma reach_32 : ∃ k, terminal (step^[k] 32) := reach_step (step_eq 32 [2, 2, 2, 2, 2] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)) reach_50
lemma reach_35 : ∃ k, terminal (step^[k] 35) := reach_step (step_eq 35 [5, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_24
lemma reach_38 : ∃ k, terminal (step^[k] 38) := reach_step (step_eq 38 [2, 19] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_42
lemma reach_46 : ∃ k, terminal (step^[k] 46) := reach_step (step_eq 46 [2, 23] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_50
lemma reach_56 : ∃ k, terminal (step^[k] 56) := reach_step (step_eq 56 [2, 2, 2, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_52
lemma reach_69 : ∃ k, terminal (step^[k] 69) := reach_step (step_eq 69 [3, 23] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_52
lemma reach_70 : ∃ k, terminal (step^[k] 70) := reach_step (step_eq 70 [2, 5, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_42
lemma reach_80 : ∃ k, terminal (step^[k] 80) := reach_step (step_eq 80 [2, 2, 2, 2, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)) reach_65
lemma reach_90 : ∃ k, terminal (step^[k] 90) := reach_step (step_eq 90 [2, 3, 3, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_52
lemma reach_8 : ∃ k, terminal (step^[k] 8) := reach_step (step_eq 8 [2, 2, 2] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_18
lemma reach_14 : ∃ k, terminal (step^[k] 14) := reach_step (step_eq 14 [2, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_18
lemma reach_16 : ∃ k, terminal (step^[k] 16) := reach_step (step_eq 16 [2, 2, 2, 2] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_32
lemma reach_34 : ∃ k, terminal (step^[k] 34) := reach_step (step_eq 34 [2, 17] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_38
lemma reach_39 : ∃ k, terminal (step^[k] 39) := reach_step (step_eq 39 [3, 13] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_32
lemma reach_55 : ∃ k, terminal (step^[k] 55) := reach_step (step_eq 55 [5, 11] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_32
lemma reach_76 : ∃ k, terminal (step^[k] 76) := reach_step (step_eq 76 [2, 2, 19] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_69
lemma reach_84 : ∃ k, terminal (step^[k] 84) := reach_step (step_eq 84 [2, 2, 3, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_56
lemma reach_86 : ∃ k, terminal (step^[k] 86) := reach_step (step_eq 86 [2, 43] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_90
lemma reach_4 : ∃ k, terminal (step^[k] 4) := reach_step (step_eq 4 [2, 2] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_8
lemma reach_10 : ∃ k, terminal (step^[k] 10) := reach_step (step_eq 10 [2, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_14
lemma reach_15 : ∃ k, terminal (step^[k] 15) := reach_step (step_eq 15 [3, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_16
lemma reach_48 : ∃ k, terminal (step^[k] 48) := reach_step (step_eq 48 [2, 2, 2, 2, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)) reach_55
lemma reach_63 : ∃ k, terminal (step^[k] 63) := reach_step (step_eq 63 [3, 3, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_39
lemma reach_75 : ∃ k, terminal (step^[k] 75) := reach_step (step_eq 75 [3, 5, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_39
lemma reach_82 : ∃ k, terminal (step^[k] 82) := reach_step (step_eq 82 [2, 41] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_86
lemma reach_6 : ∃ k, terminal (step^[k] 6) := reach_step (step_eq 6 [2, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_10
lemma reach_60 : ∃ k, terminal (step^[k] 60) := reach_step (step_eq 60 [2, 2, 3, 5] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_48
lemma reach_66 : ∃ k, terminal (step^[k] 66) := reach_step (step_eq 66 [2, 3, 11] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_48
lemma reach_68 : ∃ k, terminal (step^[k] 68) := reach_step (step_eq 68 [2, 2, 17] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_63
lemma reach_81 : ∃ k, terminal (step^[k] 81) := reach_step (step_eq 81 [3, 3, 3, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_48
lemma reach_95 : ∃ k, terminal (step^[k] 95) := reach_step (step_eq 95 [5, 19] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_48
lemma reach_98 : ∃ k, terminal (step^[k] 98) := reach_step (step_eq 98 [2, 7, 7] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_48
lemma reach_62 : ∃ k, terminal (step^[k] 62) := reach_step (step_eq 62 [2, 31] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_66
lemma reach_72 : ∃ k, terminal (step^[k] 72) := reach_step (step_eq 72 [2, 2, 2, 3, 3] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)) reach_60
lemma reach_88 : ∃ k, terminal (step^[k] 88) := reach_step (step_eq 88 [2, 2, 2, 11] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num)) reach_68
lemma reach_92 : ∃ k, terminal (step^[k] 92) := reach_step (step_eq 92 [2, 2, 23] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num)) reach_81
lemma reach_93 : ∃ k, terminal (step^[k] 93) := reach_step (step_eq 93 [3, 31] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_68
lemma reach_94 : ∃ k, terminal (step^[k] 94) := reach_step (step_eq 94 [2, 47] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_98
lemma reach_58 : ∃ k, terminal (step^[k] 58) := reach_step (step_eq 58 [2, 29] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_62
lemma reach_64 : ∃ k, terminal (step^[k] 64) := reach_step (step_eq 64 [2, 2, 2, 2, 2, 2] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)) reach_72
lemma reach_87 : ∃ k, terminal (step^[k] 87) := reach_step (step_eq 87 [3, 29] (by norm_num) (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)) reach_64

lemma base_lt_100 : ∀ n : ℕ, n < 100 → ∃ k, terminal (step^[k] n) := by
  intro n hn
  match n with
  | 0 => exact reach_0
  | 1 => exact reach_1
  | 2 => exact reach_2
  | 3 => exact reach_3
  | 4 => exact reach_4
  | 5 => exact reach_5
  | 6 => exact reach_6
  | 7 => exact reach_7
  | 8 => exact reach_8
  | 9 => exact reach_9
  | 10 => exact reach_10
  | 11 => exact reach_11
  | 12 => exact reach_12
  | 13 => exact reach_13
  | 14 => exact reach_14
  | 15 => exact reach_15
  | 16 => exact reach_16
  | 17 => exact reach_17
  | 18 => exact reach_18
  | 19 => exact reach_19
  | 20 => exact reach_20
  | 21 => exact reach_21
  | 22 => exact reach_22
  | 23 => exact reach_23
  | 24 => exact reach_24
  | 25 => exact reach_25
  | 26 => exact reach_26
  | 27 => exact reach_27
  | 28 => exact reach_28
  | 29 => exact reach_29
  | 30 => exact reach_30
  | 31 => exact reach_31
  | 32 => exact reach_32
  | 33 => exact reach_33
  | 34 => exact reach_34
  | 35 => exact reach_35
  | 36 => exact reach_36
  | 37 => exact reach_37
  | 38 => exact reach_38
  | 39 => exact reach_39
  | 40 => exact reach_40
  | 41 => exact reach_41
  | 42 => exact reach_42
  | 43 => exact reach_43
  | 44 => exact reach_44
  | 45 => exact reach_45
  | 46 => exact reach_46
  | 47 => exact reach_47
  | 48 => exact reach_48
  | 49 => exact reach_49
  | 50 => exact reach_50
  | 51 => exact reach_51
  | 52 => exact reach_52
  | 53 => exact reach_53
  | 54 => exact reach_54
  | 55 => exact reach_55
  | 56 => exact reach_56
  | 57 => exact reach_57
  | 58 => exact reach_58
  | 59 => exact reach_59
  | 60 => exact reach_60
  | 61 => exact reach_61
  | 62 => exact reach_62
  | 63 => exact reach_63
  | 64 => exact reach_64
  | 65 => exact reach_65
  | 66 => exact reach_66
  | 67 => exact reach_67
  | 68 => exact reach_68
  | 69 => exact reach_69
  | 70 => exact reach_70
  | 71 => exact reach_71
  | 72 => exact reach_72
  | 73 => exact reach_73
  | 74 => exact reach_74
  | 75 => exact reach_75
  | 76 => exact reach_76
  | 77 => exact reach_77
  | 78 => exact reach_78
  | 79 => exact reach_79
  | 80 => exact reach_80
  | 81 => exact reach_81
  | 82 => exact reach_82
  | 83 => exact reach_83
  | 84 => exact reach_84
  | 85 => exact reach_85
  | 86 => exact reach_86
  | 87 => exact reach_87
  | 88 => exact reach_88
  | 89 => exact reach_89
  | 90 => exact reach_90
  | 91 => exact reach_91
  | 92 => exact reach_92
  | 93 => exact reach_93
  | 94 => exact reach_94
  | 95 => exact reach_95
  | 96 => exact reach_96
  | 97 => exact reach_97
  | 98 => exact reach_98
  | 99 => exact reach_99
  | n + 100 => omega

theorem main_proof : ∀ n : ℕ, ∃ k : ℕ, terminal (step^[k] n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : n < 100
    · exact base_lt_100 n hlt
    · by_cases hp : n.Prime
      · exact ⟨0, Or.inr (Or.inl hp)⟩
      · rcases three_step_descent (by omega) hp with h1 | h2 | h3
        · obtain ⟨k, hk⟩ := ih (step n) h1
          exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
        · obtain ⟨k, hk⟩ := ih (step (step n)) h2
          exact ⟨k + 2, by simpa [Function.iterate_succ_apply] using hk⟩
        · obtain ⟨k, hk⟩ := ih (step (step (step n))) h3
          exact ⟨k + 3, by simpa [Function.iterate_succ_apply] using hk⟩

end OMA.A349827Proof

open OMA.A349827Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a349827.main :=
  main_proof
