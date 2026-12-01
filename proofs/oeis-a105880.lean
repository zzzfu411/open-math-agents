import OMAStatements.S_oeis_a105880
import Mathlib

namespace OMA.A105880Proof

open OMA.S_oeis_a105880

lemma not_primitive_two_neg8 : ¬ primitive 2 (-8) := by
  unfold primitive
  have h0 : (-8 : ZMod 2) = 0 := by decide
  rw [h0, orderOf_zero]
  omega

lemma not_primitive_two_neg2 : ¬ primitive 2 (-2) := by
  unfold primitive
  have h0 : (-2 : ZMod 2) = 0 := by decide
  rw [h0, orderOf_zero]
  omega

lemma not_primitive_three_neg8 : ¬ primitive 3 (-8) := by
  unfold primitive
  have h1 : (-8 : ZMod 3) = 1 := by decide
  rw [h1, orderOf_one]
  omega

lemma not_primitive_three_neg2 : ¬ primitive 3 (-2) := by
  unfold primitive
  have h1 : (-2 : ZMod 3) = 1 := by decide
  rw [h1, orderOf_one]
  omega

lemma neg_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (-2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hp : p.Prime := Fact.out
  have := Nat.le_of_dvd (by norm_num) h2
  have := hp.two_le
  omega

lemma main_proof : ∀ p : ℕ, p.Prime →
    (primitive p (-8) ↔ primitive p (-2) ∧ p % 3 ≠ 1) ∧
    (primitive p (-8) → p % 24 = 5 ∨ p % 24 = 23) := by
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨⟨fun h => absurd h not_primitive_two_neg8, fun h => absurd h.1 not_primitive_two_neg2⟩,
      fun h => absurd h not_primitive_two_neg8⟩
  by_cases hp3 : p = 3
  · subst hp3
    exact ⟨⟨fun h => absurd h not_primitive_three_neg8, fun h => absurd h.1 not_primitive_three_neg2⟩,
      fun h => absurd h not_primitive_three_neg8⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    by_contra hlt
    have hp4 : p = 4 := by omega
    subst hp4
    norm_num at hp
  have hne : (-2 : ZMod p) ≠ 0 := neg_two_ne_zero hp2
  have hpow : (-2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hdvd : orderOf (-2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hord_le : orderOf (-2 : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have hord_pos : 0 < orderOf (-2 : ZMod p) := Nat.pos_of_dvd_of_pos hdvd (by omega)
  let u : (ZMod p)ˣ := Units.mk0 (-2 : ZMod p) hne
  have hu_val : (u : ZMod p) = -2 := rfl
  have hu3_val : ((u ^ 3 : (ZMod p)ˣ) : ZMod p) = -8 := by
    push_cast [hu_val]; ring
  have hord_u : orderOf u = orderOf (-2 : ZMod p) := by
    rw [← hu_val, orderOf_units]
  have hord8 : orderOf (-8 : ZMod p) = orderOf (-2 : ZMod p) / Nat.gcd (orderOf (-2 : ZMod p)) 3 := by
    rw [← hu3_val, orderOf_units, orderOf_pow, hord_u]
  have hiff : primitive p (-8) ↔ primitive p (-2) ∧ p % 3 ≠ 1 := by
    unfold primitive
    rw [hord8]
    constructor
    · intro h
      have hle_div : orderOf (-2 : ZMod p) / Nat.gcd (orderOf (-2 : ZMod p)) 3 ≤ orderOf (-2 : ZMod p) :=
        Nat.div_le_self _ _
      have hord_eq : orderOf (-2 : ZMod p) = p - 1 := by omega
      rw [hord_eq] at h
      have hgcd_pos : 0 < Nat.gcd (p - 1) 3 := Nat.gcd_pos_of_pos_right _ (by norm_num)
      have hgcd1 : Nat.gcd (p - 1) 3 = 1 := by
        by_contra hne1
        have hge2 : 2 ≤ Nat.gcd (p - 1) 3 := by omega
        have hlt : (p - 1) / Nat.gcd (p - 1) 3 < p - 1 := Nat.div_lt_self (by omega) hge2
        omega
      refine ⟨hord_eq, ?_⟩
      intro hmod
      have h3dvd : 3 ∣ p - 1 := by omega
      have h3gcd : 3 ∣ Nat.gcd (p - 1) 3 := Nat.dvd_gcd h3dvd (dvd_refl 3)
      rw [hgcd1] at h3gcd
      omega
    · rintro ⟨hord_eq, hmod⟩
      rw [hord_eq]
      have hnot3 : ¬ (3 ∣ p - 1) := by omega
      have hcop : Nat.Coprime (p - 1) 3 :=
        (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnot3 |>.symm
      rw [hcop.gcd_eq_one, Nat.div_one]
  refine ⟨hiff, fun hprim8 => ?_⟩
  obtain ⟨hprim2, hmod3⟩ := hiff.mp hprim8
  have hp_mod3 : p % 3 = 2 := by
    have hnot0 : p % 3 ≠ 0 := by
      intro h0
      have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := (hp.dvd_iff_eq (by norm_num)).mp h3dvd
      omega
    omega
  have hnot_sq : ¬ IsSquare (-2 : ZMod p) := by
    rintro ⟨x, hx⟩
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, mul_zero] at hx
      exact hne hx
    have hxpow : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx_ne
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hp2
      · exact h
    set k := (p - 1) / 2
    have h2k : 2 * k = p - 1 := by omega
    have hneg2k : (-2 : ZMod p) ^ k = 1 := by
      rw [hx, ← sq, ← pow_mul, h2k, hxpow]
    have hle_k : orderOf (-2 : ZMod p) ≤ k :=
      Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hneg2k)
    unfold primitive at hprim2
    omega
  have hleg_neg2 : legendreSym p (-2) = -1 := by
    have hne0 : ((-2 : ℤ) : ZMod p) ≠ 0 := by simpa using hne
    rcases legendreSym.eq_one_or_neg_one p hne0 with h1 | hm1
    · exfalso
      have hsq : IsSquare ((-2 : ℤ) : ZMod p) := (legendreSym.eq_one_iff p hne0).mp h1
      exact hnot_sq (by simpa using hsq)
    · exact hm1
  have hleg_mul : legendreSym p (-2) = legendreSym p (-1) * legendreSym p 2 := by
    rw [← legendreSym.mul]; norm_num
  rw [hleg_neg2, legendreSym.at_neg_one hp2, legendreSym.at_two hp2] at hleg_mul
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hχ4_1 : ∀ m : ℕ, m % 4 = 1 → ZMod.χ₄ (m : ZMod 4) = 1 := by
    intro m hm
    have : (m : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hm]; rfl
    rw [this]; decide
  have hχ4_3 : ∀ m : ℕ, m % 4 = 3 → ZMod.χ₄ (m : ZMod 4) = -1 := by
    intro m hm
    have : (m : ZMod 4) = 3 := by rw [← ZMod.natCast_mod, hm]; rfl
    rw [this]; decide
  have hχ8_1 : ∀ m : ℕ, m % 8 = 1 → ZMod.χ₈ (m : ZMod 8) = 1 := by
    intro m hm
    have : (m : ZMod 8) = 1 := by rw [← ZMod.natCast_mod, hm]; rfl
    rw [this]; decide
  have hχ8_3 : ∀ m : ℕ, m % 8 = 3 → ZMod.χ₈ (m : ZMod 8) = -1 := by
    intro m hm
    have : (m : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, hm]; rfl
    rw [this]; decide
  rcases hmod8 with h | h | h | h
  · rw [hχ4_1 p (by omega), hχ8_1 p h] at hleg_mul; norm_num at hleg_mul
  · rw [hχ4_3 p (by omega), hχ8_3 p h] at hleg_mul; norm_num at hleg_mul
  · left; omega
  · right; omega

end OMA.A105880Proof

open OMA.A105880Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a105880.main :=
  main_proof
