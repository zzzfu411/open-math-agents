import OMAStatements.S_oeis_a049486
import Mathlib

namespace OMA.A049486Proof

open OMA.S_oeis_a049486
open scoped Classical

section Basic

lemma adjacent_symm {n : ℕ} {p q : Point n} (h : Adjacent p q) : Adjacent q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

lemma adjacent_ne {n : ℕ} {p q : Point n} (h : Adjacent p q) : p ≠ q := by
  intro heq
  subst heq
  rcases h with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> omega

lemma edgeList_length {n : ℕ} : ∀ vs : List (Point n), (edgeList vs).length = vs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: q :: rest => by
    simp only [edgeList, List.length_cons]
    have ih := edgeList_length (q :: rest)
    simp only [List.length_cons] at ih
    omega

lemma edgeList_append_cons {n : ℕ} :
    ∀ (pref suff : List (Point n)) (v : Point n),
      edgeList (pref ++ v :: suff) = edgeList (pref ++ [v]) ++ edgeList (v :: suff)
  | [], _, _ => by simp [edgeList]
  | [_], _, _ => by simp [edgeList]
  | a :: b :: r, suff, v => by
    simp only [List.cons_append, edgeList]
    rw [← List.cons_append, edgeList_append_cons (b :: r) suff v]
    simp

lemma edgeList_concat {n : ℕ} :
    ∀ (vs : List (Point n)) (u : Point n) (hne : vs ≠ []),
      edgeList (vs ++ [u]) = edgeList vs ++ [s(vs.getLast hne, u)]
  | [], _, hne => absurd rfl hne
  | [_], _, _ => by simp [edgeList]
  | a :: b :: r, u, _ => by
    have hne' : b :: r ≠ [] := List.cons_ne_nil _ _
    simp only [List.cons_append, edgeList, List.getLast_cons hne']
    rw [← List.cons_append, edgeList_concat (b :: r) u hne']

lemma mem_of_mem_edgeList {n : ℕ} :
    ∀ {vs : List (Point n)} {e : Sym2 (Point n)} {v : Point n},
      e ∈ edgeList vs → v ∈ e → v ∈ vs
  | [], _, _, he, _ => by simp [edgeList] at he
  | [_], _, _, he, _ => by simp [edgeList] at he
  | p :: q :: rest, e, v, he, hv => by
    simp only [edgeList, List.mem_cons] at he
    rcases he with rfl | he
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem p (mem_of_mem_edgeList he hv)

noncomputable def gridEdges (n : ℕ) : Finset (Sym2 (Point n)) :=
  Finset.univ.filter (fun e => ∃ p q : Point n, e = s(p, q) ∧ Adjacent p q)

lemma mem_gridEdges_iff {n : ℕ} {p q : Point n} :
    s(p, q) ∈ gridEdges n ↔ Adjacent p q := by
  simp only [gridEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, b, h, hab⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact adjacent_symm hab
  · intro h
    exact ⟨p, q, rfl, h⟩

lemma not_isDiag_of_mem_gridEdges {n : ℕ} {e : Sym2 (Point n)} (he : e ∈ gridEdges n) :
    ¬ e.IsDiag := by
  simp only [gridEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with ⟨p, q, rfl, hab⟩
  rw [Sym2.mk_isDiag_iff]
  exact adjacent_ne hab

lemma edgewise_iff_subset_gridEdges {n : ℕ} :
    ∀ vs : List (Point n), Edgewise vs ↔ ∀ e ∈ edgeList vs, e ∈ gridEdges n
  | [] => by simp [Edgewise, edgeList]
  | [_] => by simp [Edgewise, edgeList]
  | p :: q :: rest => by
    simp only [Edgewise, edgeList, List.mem_cons, forall_eq_or_imp, mem_gridEdges_iff]
    rw [edgewise_iff_subset_gridEdges (q :: rest)]

noncomputable def deg {n : ℕ} (E : Finset (Sym2 (Point n))) (v : Point n) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

lemma deg_empty {n : ℕ} (v : Point n) : deg (∅ : Finset (Sym2 (Point n))) v = 0 := by
  simp [deg]

lemma deg_insert_of_not_mem {n : ℕ} {E : Finset (Sym2 (Point n))} {e : Sym2 (Point n)}
    (he : e ∉ E) (v : Point n) :
    deg (insert e E) v = deg E v + if v ∈ e then 1 else 0 := by
  unfold deg
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [he]
  · simp

lemma deg_union_disjoint {n : ℕ} {E₁ E₂ : Finset (Sym2 (Point n))} (h : Disjoint E₁ E₂)
    (v : Point n) : deg (E₁ ∪ E₂) v = deg E₁ v + deg E₂ v := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

lemma deg_sdiff_add {n : ℕ} {E₁ E₂ : Finset (Sym2 (Point n))} (h : E₁ ⊆ E₂) (v : Point n) :
    deg E₁ v + deg (E₂ \ E₁) v = deg E₂ v := by
  rw [← deg_union_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset h]

lemma card_mem_sym2_of_not_diag {n : ℕ} {e : Sym2 (Point n)} (h : ¬ e.IsDiag) :
    (Finset.univ.filter (fun v : Point n => v ∈ e)).card = 2 := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [Sym2.mk_isDiag_iff] at h
    have hset : (Finset.univ.filter (fun v : Point n => v ∈ s(p, q))) = {p, q} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair h]

lemma handshaking {n : ℕ} {E : Finset (Sym2 (Point n))} (h : ∀ e ∈ E, ¬ e.IsDiag) :
    ∑ v : Point n, deg E v = 2 * E.card := by
  simp only [deg, Finset.card_eq_sum_ones]
  trans ∑ v : Point n, ∑ e ∈ E, if v ∈ e then 1 else 0
  · congr 1; ext v; rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  trans ∑ e ∈ E, (Finset.univ.filter (fun v : Point n => v ∈ e)).card
  · congr 1; ext e; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  trans ∑ _e ∈ E, 2
  · exact Finset.sum_congr rfl fun e he => card_mem_sym2_of_not_diag (h e he)
  simp [mul_comm]

lemma deg_trail_odd_iff {n : ℕ} :
    ∀ (vs : List (Point n)) (hne : vs ≠ [])
      (_hnd : (edgeList vs).Nodup)
      (_hdiag : ∀ e ∈ edgeList vs, ¬ e.IsDiag) (v : Point n),
      Odd (deg (edgeList vs).toFinset v) ↔
        (vs.head hne ≠ vs.getLast hne ∧ (v = vs.head hne ∨ v = vs.getLast hne))
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, _ => by
    simp [edgeList, deg_empty]
  | p :: q :: rest, _, hnd, hdiag, v => by
    have hne' : q :: rest ≠ [] := List.cons_ne_nil _ _
    simp only [edgeList, List.nodup_cons, List.toFinset_cons] at hnd ⊢
    have hpq : p ≠ q := by
      have := hdiag s(p, q) (by simp [edgeList])
      rwa [Sym2.mk_isDiag_iff] at this
    have hnotmem : s(p, q) ∉ (edgeList (q :: rest)).toFinset := by
      simpa using hnd.1
    rw [deg_insert_of_not_mem hnotmem v]
    have ih := deg_trail_odd_iff (q :: rest) hne' hnd.2
      (fun e he => hdiag e (by simp [edgeList, he])) v
    simp only [List.head_cons, List.getLast_cons hne'] at ih ⊢
    have hmem : v ∈ s(p, q) ↔ v = p ∨ v = q := Sym2.mem_iff
    by_cases hvp : v = p
    · subst hvp
      have hv_in : v ∈ s(v, q) := by simp
      rw [if_pos hv_in]
      by_cases hvb : v = (q :: rest).getLast hne'
      · have hqb : q ≠ (q :: rest).getLast hne' := by rw [← hvb]; exact hpq.symm
        have hodd : Odd (deg (edgeList (q :: rest)).toFinset v) :=
          ih.mpr ⟨hqb, Or.inr hvb⟩
        constructor
        · intro h1
          have : Even (deg (edgeList (q :: rest)).toFinset v + 1) := hodd.add_odd odd_one
          exact absurd h1 (Nat.not_odd_iff_even.mpr this)
        · intro h1; exact absurd hvb h1.1
      · have heven : Even (deg (edgeList (q :: rest)).toFinset v) := by
          rw [← Nat.not_odd_iff_even, ih]
          rintro ⟨_, rfl | h2⟩
          · exact hpq rfl
          · exact hvb h2
        constructor
        · intro _; exact ⟨hvb, Or.inl rfl⟩
        · intro _; exact heven.add_odd odd_one
    · by_cases hvq : v = q
      · subst hvq
        have hv_in : v ∈ s(p, v) := by simp
        rw [if_pos hv_in]
        by_cases hvb : v = (v :: rest).getLast hne'
        · have heven : Even (deg (edgeList (v :: rest)).toFinset v) := by
            rw [← Nat.not_odd_iff_even, ih]; intro h; exact h.1 hvb
          constructor
          · intro _; exact ⟨by rw [← hvb]; exact hpq, Or.inr hvb⟩
          · intro _; exact heven.add_odd odd_one
        · have hodd : Odd (deg (edgeList (v :: rest)).toFinset v) :=
            ih.mpr ⟨hvb, Or.inl rfl⟩
          constructor
          · intro h1
            have : Even (deg (edgeList (v :: rest)).toFinset v + 1) := hodd.add_odd odd_one
            exact absurd h1 (Nat.not_odd_iff_even.mpr this)
          · rintro ⟨_, h1 | h2⟩
            · exact absurd h1 hvp
            · exact absurd h2 hvb
      · have hv_out : v ∉ s(p, q) := by rw [hmem]; tauto
        rw [if_neg hv_out, add_zero, ih]
        constructor
        · rintro ⟨_, h1 | h2⟩
          · exact absurd h1 hvq
          · exact ⟨by rw [← h2]; exact Ne.symm hvp, Or.inr h2⟩
        · rintro ⟨_, h1 | h2⟩
          · exact absurd h1 hvp
          · exact ⟨by rw [← h2]; exact Ne.symm hvq, Or.inr h2⟩

lemma even_arith {k : ℕ} (hk : 2 ≤ k) :
    2 * (2 * k) * (2 * k - 1) - (2 * (2 * k) - 5) =
      (4 * (2 * k) ^ 2 - 8 * (2 * k) + 9 + 1) / 2 := by
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  set q := m * m
  have h1 : 2 * (2 * (2 + m)) * (2 * (2 + m) - 1) = 8 * q + 28 * m + 24 := by
    have : 2 * (2 + m) - 1 = 2 * m + 3 := by omega
    rw [this]; dsimp [q]; ring
  have h2 : 4 * (2 * (2 + m)) ^ 2 = 16 * q + 64 * m + 64 := by
    dsimp [q]; ring
  rw [h1, h2]
  omega

lemma odd_arith {k : ℕ} (hk : 1 ≤ k) :
    2 * (2 * k + 1) * (2 * k + 1 - 1) - (2 * (2 * k + 1) - 4) =
      (4 * (2 * k + 1) ^ 2 - 8 * (2 * k + 1) + 9) / 2 := by
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  set q := m * m
  have h1 : 2 * (2 * (1 + m) + 1) * (2 * (1 + m) + 1 - 1) = 8 * q + 20 * m + 12 := by
    have : 2 * (1 + m) + 1 - 1 = 2 * m + 2 := by omega
    rw [this]; dsimp [q]; ring
  have h2 : 4 * (2 * (1 + m) + 1) ^ 2 = 16 * q + 48 * m + 36 := by
    dsimp [q]; ring
  rw [h1, h2]
  omega

end Basic

section GridGeometry

lemma deg_gridEdges (n : ℕ) (p : Point n) :
    deg (gridEdges n) p =
      (if 0 < p.2.val then 1 else 0) + (if p.2.val + 1 < n then 1 else 0) +
      (if 0 < p.1.val then 1 else 0) + (if p.1.val + 1 < n then 1 else 0) := by
  have hbij : deg (gridEdges n) p = (Finset.univ.filter (fun q : Point n => Adjacent p q)).card := by
    unfold deg
    symm
    apply Finset.card_bij (fun q _ => s(p, q))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨mem_gridEdges_iff.mpr hq, by simp⟩
    · intro q1 hq1 q2 hq2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · rfl
      · exact absurd h1 (adjacent_ne hq2)
    · intro e he
      simp only [Finset.mem_filter] at he
      rcases he with ⟨hge, hp⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_gridEdges_iff] at hge
        rw [Sym2.mem_iff] at hp
        rcases hp with rfl | rfl
        · exact ⟨b, by simp [hge], rfl⟩
        · exact ⟨a, by simp [adjacent_symm hge], Sym2.eq_swap⟩
  rw [hbij]
  let S1 := Finset.univ.filter (fun q : Point n => q.1 = p.1 ∧ q.2.val + 1 = p.2.val)
  let S2 := Finset.univ.filter (fun q : Point n => q.1 = p.1 ∧ p.2.val + 1 = q.2.val)
  let S3 := Finset.univ.filter (fun q : Point n => q.2 = p.2 ∧ q.1.val + 1 = p.1.val)
  let S4 := Finset.univ.filter (fun q : Point n => q.2 = p.2 ∧ p.1.val + 1 = q.1.val)
  have hunion : Finset.univ.filter (fun q : Point n => Adjacent p q) = ((S1 ∪ S2) ∪ S3) ∪ S4 := by
    ext q
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter]
    unfold Adjacent
    constructor
    · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨h1.symm, h2⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨h1.symm, h2⟩))
      · exact Or.inr ⟨h1.symm, h2⟩
      · exact Or.inl (Or.inr ⟨h1.symm, h2⟩)
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, Or.inr h2⟩
      · exact Or.inl ⟨h1.symm, Or.inl h2⟩
      · exact Or.inr ⟨h1.symm, Or.inr h2⟩
      · exact Or.inr ⟨h1.symm, Or.inl h2⟩
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨hq1, _⟩ | ⟨hq1, _⟩ <;> [rw [hq1] at h2; rw [hq1] at h2] <;> omega
  have hd1234 : Disjoint ((S1 ∪ S2) ∪ S3) S4 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with (⟨hq1, _⟩ | ⟨hq1, _⟩) | ⟨_, hq1⟩
    · rw [hq1] at h2; omega
    · rw [hq1] at h2; omega
    · omega
  rw [hunion, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12]
  have hS1 : S1.card = if 0 < p.2.val then 1 else 0 := by
    split_ifs with h
    · have : S1 = {(p.1, ⟨p.2.val - 1, by omega⟩)} := by
        ext q
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff]
        omega
      rw [this, Finset.card_singleton]
    · have : S1 = ∅ := by
        ext q; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [this, Finset.card_empty]
  have hS2 : S2.card = if p.2.val + 1 < n then 1 else 0 := by
    split_ifs with h
    · have : S2 = {(p.1, ⟨p.2.val + 1, h⟩)} := by
        ext q
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff]
        omega
      rw [this, Finset.card_singleton]
    · have : S2 = ∅ := by
        ext q; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; intro ⟨_, hq⟩; have := q.2.isLt; omega
      rw [this, Finset.card_empty]
  have hS3 : S3.card = if 0 < p.1.val then 1 else 0 := by
    split_ifs with h
    · have : S3 = {(⟨p.1.val - 1, by omega⟩, p.2)} := by
        ext q
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff]
        omega
      rw [this, Finset.card_singleton]
    · have : S3 = ∅ := by
        ext q; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [this, Finset.card_empty]
  have hS4 : S4.card = if p.1.val + 1 < n then 1 else 0 := by
    split_ifs with h
    · have : S4 = {(⟨p.1.val + 1, h⟩, p.2)} := by
        ext q
        simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.ext_iff, Fin.ext_iff]
        omega
      rw [this, Finset.card_singleton]
    · have : S4 = ∅ := by
        ext q; simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; intro ⟨_, hq⟩; have := q.1.isLt; omega
      rw [this, Finset.card_empty]
  rw [hS1, hS2, hS3, hS4]

lemma card_gridEdges (n : ℕ) : (gridEdges n).card = 2 * n * (n - 1) := by
  have hhs := handshaking (E := gridEdges n) (fun _ he => not_isDiag_of_mem_gridEdges he)
  have hsum : ∑ p : Point n, deg (gridEdges n) p = 4 * n * (n - 1) := by
    simp only [deg_gridEdges]
    have h1 : ∀ m : ℕ, ∑ i : Fin m, (if 0 < i.val then 1 else 0) = m - 1 := by
      intro m
      cases m with
      | zero => simp
      | succ k =>
        rw [Fin.sum_univ_succ]
        simp
    have h2 : ∀ m : ℕ, ∑ i : Fin m, (if i.val + 1 < m then 1 else 0) = m - 1 := by
      intro m
      cases m with
      | zero => simp
      | succ k =>
        rw [Fin.sum_univ_castSucc]
        simp
    simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
    have s1 : (∑ x : Fin n, ∑ y : Fin n, if 0 < y.val then 1 else 0) = n * (n - 1) := by
      simp [h1]
    have s2 : (∑ x : Fin n, ∑ y : Fin n, if y.val + 1 < n then 1 else 0) = n * (n - 1) := by
      simp [h2]
    have s3 : (∑ x : Fin n, ∑ _y : Fin n, if 0 < x.val then 1 else 0) = n * (n - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, h1]
    have s4 : (∑ x : Fin n, ∑ _y : Fin n, if x.val + 1 < n then 1 else 0) = n * (n - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.mul_sum, h2]
    rw [s1, s2, s3, s4]
    ring
  have h4 : 4 * n * (n - 1) = 2 * (2 * n * (n - 1)) := by ring
  omega

noncomputable def sideTop (n : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun p => p.1.val = 0 ∧ 0 < p.2.val ∧ p.2.val + 1 < n)

noncomputable def sideBot (n : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun p => p.1.val + 1 = n ∧ 0 < p.2.val ∧ p.2.val + 1 < n)

noncomputable def sideLeft (n : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun p => p.2.val = 0 ∧ 0 < p.1.val ∧ p.1.val + 1 < n)

noncomputable def sideRight (n : ℕ) : Finset (Point n) :=
  Finset.univ.filter (fun p => p.2.val + 1 = n ∧ 0 < p.1.val ∧ p.1.val + 1 < n)

noncomputable def oddVerts (n : ℕ) : Finset (Point n) :=
  ((sideTop n ∪ sideBot n) ∪ sideLeft n) ∪ sideRight n

lemma card_sideTop {n : ℕ} (hn : 2 < n) : (sideTop n).card = n - 2 := by
  have : sideTop n = (Finset.univ : Finset (Fin (n - 2))).image
      (fun j => (⟨0, by omega⟩, ⟨j.val + 1, by omega⟩)) := by
    ext p
    simp only [sideTop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨h1, h2, h3⟩
      refine ⟨⟨p.2.val - 1, by omega⟩, ?_⟩
      ext <;> dsimp <;> omega
    · rintro ⟨j, rfl⟩
      dsimp; omega
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext (by omega)

lemma card_sideBot {n : ℕ} (hn : 2 < n) : (sideBot n).card = n - 2 := by
  have : sideBot n = (Finset.univ : Finset (Fin (n - 2))).image
      (fun j => (⟨n - 1, by omega⟩, ⟨j.val + 1, by omega⟩)) := by
    ext p
    simp only [sideBot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨h1, h2, h3⟩
      refine ⟨⟨p.2.val - 1, by omega⟩, ?_⟩
      ext <;> dsimp <;> omega
    · rintro ⟨j, rfl⟩
      dsimp; omega
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext (by omega)

lemma card_sideLeft {n : ℕ} (hn : 2 < n) : (sideLeft n).card = n - 2 := by
  have : sideLeft n = (Finset.univ : Finset (Fin (n - 2))).image
      (fun i => (⟨i.val + 1, by omega⟩, ⟨0, by omega⟩)) := by
    ext p
    simp only [sideLeft, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨h1, h2, h3⟩
      refine ⟨⟨p.1.val - 1, by omega⟩, ?_⟩
      ext <;> dsimp <;> omega
    · rintro ⟨i, rfl⟩
      dsimp; omega
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext (by omega)

lemma card_sideRight {n : ℕ} (hn : 2 < n) : (sideRight n).card = n - 2 := by
  have : sideRight n = (Finset.univ : Finset (Fin (n - 2))).image
      (fun i => (⟨i.val + 1, by omega⟩, ⟨n - 1, by omega⟩)) := by
    ext p
    simp only [sideRight, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨h1, h2, h3⟩
      refine ⟨⟨p.1.val - 1, by omega⟩, ?_⟩
      ext <;> dsimp <;> omega
    · rintro ⟨i, rfl⟩
      dsimp; omega
  rw [this, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext (by omega)

lemma sides_disjoint_tb {n : ℕ} (hn : 2 < n) : Disjoint (sideTop n) (sideBot n) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  simp only [sideTop, sideBot, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

lemma sides_disjoint_tbl {n : ℕ} (_hn : 2 < n) : Disjoint (sideTop n ∪ sideBot n) (sideLeft n) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  simp only [sideTop, sideBot, sideLeft, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and] at h1 h2
  rcases h1 with h1 | h1 <;> omega

lemma sides_disjoint_tblr {n : ℕ} (hn : 2 < n) :
    Disjoint ((sideTop n ∪ sideBot n) ∪ sideLeft n) (sideRight n) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  simp only [sideTop, sideBot, sideLeft, sideRight, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at h1 h2
  rcases h1 with (h1 | h1) | h1 <;> omega

lemma card_oddVerts {n : ℕ} (hn : 2 < n) : (oddVerts n).card = 4 * (n - 2) := by
  unfold oddVerts
  rw [Finset.card_union_of_disjoint (sides_disjoint_tblr hn),
      Finset.card_union_of_disjoint (sides_disjoint_tbl hn),
      Finset.card_union_of_disjoint (sides_disjoint_tb hn),
      card_sideTop hn, card_sideBot hn, card_sideLeft hn, card_sideRight hn]
  omega

lemma deg_gridEdges_odd_iff {n : ℕ} (hn : 2 < n) (p : Point n) :
    Odd (deg (gridEdges n) p) ↔ p ∈ oddVerts n := by
  rw [deg_gridEdges, Nat.odd_iff]
  simp only [oddVerts, sideTop, sideBot, sideLeft, sideRight, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  split_ifs with h1 h2 h3 h4 <;>
    constructor <;> intro h <;>
    first
    | omega
    | (rcases h with ((h | h) | h) | h <;> omega)
    | exact Or.inl (Or.inl (Or.inl ⟨by omega, h1, h2⟩))
    | exact Or.inl (Or.inl (Or.inr ⟨by omega, h1, h2⟩))
    | exact Or.inl (Or.inr ⟨by omega, h3, h4⟩)
    | exact Or.inr ⟨by omega, h3, h4⟩

lemma adj_in_oddVerts_same_side {n : ℕ} (hn : 2 < n) {p q : Point n}
    (hadj : Adjacent p q) (hq : q ∈ oddVerts n) :
    (p ∈ sideTop n → q ∈ sideTop n) ∧
    (p ∈ sideBot n → q ∈ sideBot n) ∧
    (p ∈ sideLeft n → q ∈ sideLeft n) ∧
    (p ∈ sideRight n → q ∈ sideRight n) := by
  simp only [oddVerts, sideTop, sideBot, sideLeft, sideRight, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  have hp1 := p.1.isLt; have hp2 := p.2.isLt
  have hq1 := q.1.isLt; have hq2 := q.2.isLt
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have h1v : p.1.val = q.1.val := congrArg Fin.val h1
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;>
      (rcases hq with ((hq | hq) | hq) | hq <;> omega)
  · have h1v : p.1.val = q.1.val := congrArg Fin.val h1
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;>
      (rcases hq with ((hq | hq) | hq) | hq <;> omega)
  · have h1v : p.2.val = q.2.val := congrArg Fin.val h1
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;>
      (rcases hq with ((hq | hq) | hq) | hq <;> omega)
  · have h1v : p.2.val = q.2.val := congrArg Fin.val h1
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;>
      (rcases hq with ((hq | hq) | hq) | hq <;> omega)

end GridGeometry

section UpperBound

lemma upper_bound_aux {n : ℕ} (hn : 2 < n) {vs : List (Point n)} (hT : IsTrail vs) :
    vs.length - 1 ≤ answer n := by
  let T : Finset (Sym2 (Point n)) := (edgeList vs).toFinset
  have hT_sub : T ⊆ gridEdges n := by
    intro e he
    rw [List.mem_toFinset] at he
    exact (edgewise_iff_subset_gridEdges vs).mp hT.1 e he
  have hT_card : T.card = vs.length - 1 := by
    rw [List.toFinset_card_of_nodup hT.2, edgeList_length]
  let H : Finset (Sym2 (Point n)) := gridEdges n \ T
  have hTH : T.card + H.card = 2 * n * (n - 1) := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hT_sub, card_gridEdges]
  have hS : ∃ S : Finset (Point n), S.card ≤ 2 ∧ ∀ v ∉ S, Even (deg T v) := by
    by_cases hne : vs = []
    · refine ⟨∅, by simp, fun v _ => ?_⟩
      simp [T, hne, edgeList, deg_empty]
    · refine ⟨{vs.head hne, vs.getLast hne}, Finset.card_le_two, fun v hv => ?_⟩
      rw [← Nat.not_odd_iff_even]
      intro hodd
      have hdiag : ∀ e ∈ edgeList vs, ¬ e.IsDiag :=
        fun e he => not_isDiag_of_mem_gridEdges ((edgewise_iff_subset_gridEdges vs).mp hT.1 e he)
      have := (deg_trail_odd_iff vs hne hT.2 hdiag v).mp hodd
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      tauto
  obtain ⟨S, hScard, hSeven⟩ := hS
  let U : Finset (Point n) := oddVerts n \ S
  have hU_card : 4 * n - 10 ≤ U.card := by
    have h1 : (oddVerts n).card - S.card ≤ U.card := Finset.le_card_sdiff S (oddVerts n)
    rw [card_oddVerts hn] at h1
    omega
  have hU_odd : ∀ v ∈ U, Odd (deg H v) := by
    intro v hv
    simp only [U, Finset.mem_sdiff] at hv
    have hGodd : Odd (deg (gridEdges n) v) := (deg_gridEdges_odd_iff hn v).mpr hv.1
    have hTev : Even (deg T v) := hSeven v hv.2
    have hsum : deg T v + deg H v = deg (gridEdges n) v := deg_sdiff_add hT_sub v
    rcases hGodd with ⟨a, ha⟩
    rcases hTev with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    omega
  have hU_pos : ∀ v ∈ U, 1 ≤ deg H v := by
    intro v hv
    rcases hU_odd v hv with ⟨k, hk⟩
    omega
  have hH_diag : ∀ e ∈ H, ¬ e.IsDiag :=
    fun e he => not_isDiag_of_mem_gridEdges (Finset.sdiff_subset he)
  have hH_hs : ∑ v : Point n, deg H v = 2 * H.card := handshaking hH_diag
  have hsum_split : ∑ v : Point n, deg H v =
      (∑ v ∈ U, deg H v) + (∑ v ∈ Finset.univ \ U, deg H v) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
  have hsum_U : U.card ≤ ∑ v ∈ U, deg H v := by
    calc U.card = ∑ _v ∈ U, 1 := by simp
      _ ≤ ∑ v ∈ U, deg H v := Finset.sum_le_sum fun v hv => hU_pos v hv
  have hH_ge : 2 * n - 5 ≤ H.card := by omega
  by_cases heven : Even n
  · unfold answer
    rw [if_pos heven]
    rcases heven with ⟨k, rfl⟩
    have hkk : k + k = 2 * k := by omega
    have hTH' : T.card + H.card = 2 * (2 * k) * (2 * k - 1) := by
      simpa [hkk] using hTH
    have hH_ge' : 2 * (2 * k) - 5 ≤ H.card := by omega
    have h1 : T.card ≤ 2 * (2 * k) * (2 * k - 1) - (2 * (2 * k) - 5) := by omega
    have hgoal : (4 * (k + k) ^ 2 - 8 * (k + k) + 9 + 1) / 2 =
        (4 * (2 * k) ^ 2 - 8 * (2 * k) + 9 + 1) / 2 := by rw [hkk]
    rw [← hT_card, hgoal, ← even_arith (show 2 ≤ k by omega)]
    exact h1
  · unfold answer
    rw [if_neg heven]
    have hH_ge_odd : 2 * n - 4 ≤ H.card := by
      by_contra hlt
      have hH_eq : H.card = 2 * n - 5 := by omega
      have hU_eq : U.card = 4 * n - 10 := by omega
      have hsum_U_eq : ∑ v ∈ U, deg H v = U.card := by omega
      have hsum_out : ∑ v ∈ Finset.univ \ U, deg H v = 0 := by omega
      have hdeg_out : ∀ v ∉ U, deg H v = 0 := by
        intro v hv
        have hmem : v ∈ Finset.univ \ U := by simp [hv]
        exact (Finset.sum_eq_zero_iff.mp hsum_out) v hmem
      have hdeg_in : ∀ v ∈ U, deg H v = 1 := by
        intro v hv
        have hle : ∑ u ∈ U, (deg H u - 1) = 0 := by
          have hsub : ∑ u ∈ U, (deg H u - 1) + ∑ _u ∈ U, 1 = ∑ u ∈ U, deg H u := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u hu => Nat.sub_add_cancel (hU_pos u hu)
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsub
          omega
        have := (Finset.sum_eq_zero_iff.mp hle) v hv
        have := hU_pos v hv
        omega
      have hside : ∃ Side : Finset (Point n),
          Side.card = n - 2 ∧ Side ⊆ U ∧
          (∀ p q : Point n, p ∈ Side → q ∈ oddVerts n → Adjacent p q → q ∈ Side) := by
        by_cases h1 : Disjoint (sideTop n) S
        · refine ⟨sideTop n, card_sideTop hn, ?_, fun p q hp hq hadj =>
            (adj_in_oddVerts_same_side hn hadj hq).1 hp⟩
          intro p hp
          exact Finset.mem_sdiff.mpr ⟨by simp [oddVerts, hp], Finset.disjoint_left.mp h1 hp⟩
        by_cases h2 : Disjoint (sideBot n) S
        · refine ⟨sideBot n, card_sideBot hn, ?_, fun p q hp hq hadj =>
            (adj_in_oddVerts_same_side hn hadj hq).2.1 hp⟩
          intro p hp
          exact Finset.mem_sdiff.mpr ⟨by simp [oddVerts, hp], Finset.disjoint_left.mp h2 hp⟩
        by_cases h3 : Disjoint (sideLeft n) S
        · refine ⟨sideLeft n, card_sideLeft hn, ?_, fun p q hp hq hadj =>
            (adj_in_oddVerts_same_side hn hadj hq).2.2.1 hp⟩
          intro p hp
          exact Finset.mem_sdiff.mpr ⟨by simp [oddVerts, hp], Finset.disjoint_left.mp h3 hp⟩
        exfalso
        rw [Finset.not_disjoint_iff] at h1 h2 h3
        obtain ⟨p1, hp1_side, hp1_S⟩ := h1
        obtain ⟨p2, hp2_side, hp2_S⟩ := h2
        obtain ⟨p3, hp3_side, hp3_S⟩ := h3
        have h12 : p1 ≠ p2 := fun h => by
          subst h; exact Finset.disjoint_left.mp (sides_disjoint_tb hn) hp1_side hp2_side
        have h13 : p1 ≠ p3 := fun h => by
          subst h; exact Finset.disjoint_left.mp (sides_disjoint_tbl hn)
            (Finset.mem_union_left _ hp1_side) hp3_side
        have h23 : p2 ≠ p3 := fun h => by
          subst h; exact Finset.disjoint_left.mp (sides_disjoint_tbl hn)
            (Finset.mem_union_right _ hp2_side) hp3_side
        have hsub : ({p1, p2, p3} : Finset (Point n)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({p1, p2, p3} : Finset (Point n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
          simp [h12, h13]
        have := Finset.card_le_card hsub
        omega
      obtain ⟨Side, hSide_card, hSide_sub, hSide_closed⟩ := hside
      let HSide : Finset (Sym2 (Point n)) := H.filter (fun e => ∃ v ∈ Side, v ∈ e)
      have hSide_sum1 : ∑ v ∈ Side, deg H v = n - 2 := by
        calc ∑ v ∈ Side, deg H v = ∑ _v ∈ Side, 1 :=
              Finset.sum_congr rfl fun v hv => hdeg_in v (hSide_sub hv)
          _ = Side.card := by simp
          _ = n - 2 := hSide_card
      have hSide_sum2 : ∑ v ∈ Side, deg H v = 2 * HSide.card := by
        have hdeg_eq : ∀ v ∈ Side, deg H v = deg HSide v := by
          intro v hv
          unfold deg
          congr 1
          ext e
          simp only [HSide, Finset.mem_filter]
          constructor
          · intro ⟨he, hve⟩; exact ⟨⟨he, v, hv, hve⟩, hve⟩
          · intro ⟨⟨he, _⟩, hve⟩; exact ⟨he, hve⟩
        calc ∑ v ∈ Side, deg H v
            = ∑ v ∈ Side, deg HSide v := Finset.sum_congr rfl hdeg_eq
          _ = ∑ v ∈ Side, ∑ e ∈ HSide, if v ∈ e then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp only [deg, Finset.card_eq_sum_ones, Finset.sum_filter]
          _ = ∑ e ∈ HSide, ∑ v ∈ Side, if v ∈ e then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ HSide, 2 := by
              refine Finset.sum_congr rfl fun e he => ?_
              simp only [HSide, Finset.mem_filter] at he
              rcases he with ⟨heH, u, huSide, hue⟩
              induction e using Sym2.ind with
              | _ p q =>
                have hadj : Adjacent p q := mem_gridEdges_iff.mp (Finset.sdiff_subset heH)
                have hpq : p ≠ q := adjacent_ne hadj
                have hp_mem_U : p ∈ U := by
                  by_contra hp_out
                  have h0 := hdeg_out p hp_out
                  have hpos : 0 < deg H p := Finset.card_pos.mpr ⟨s(p, q), Finset.mem_filter.mpr ⟨heH, by simp⟩⟩
                  omega
                have hq_mem_U : q ∈ U := by
                  by_contra hq_out
                  have h0 := hdeg_out q hq_out
                  have hpos : 0 < deg H q := Finset.card_pos.mpr ⟨s(p, q), Finset.mem_filter.mpr ⟨heH, by simp⟩⟩
                  omega
                have hp_odd : p ∈ oddVerts n := (Finset.mem_sdiff.mp hp_mem_U).1
                have hq_odd : q ∈ oddVerts n := (Finset.mem_sdiff.mp hq_mem_U).1
                rw [Sym2.mem_iff] at hue
                have hpSide : p ∈ Side := by
                  rcases hue with hup | huq
                  · rw [← hup]; exact huSide
                  · rw [huq] at huSide; exact hSide_closed q p huSide hp_odd (adjacent_symm hadj)
                have hqSide : q ∈ Side := by
                  rcases hue with hup | huq
                  · rw [hup] at huSide; exact hSide_closed p q huSide hq_odd hadj
                  · rw [← huq]; exact huSide
                rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
                have hfilt : Side.filter (fun v => v ∈ s(p, q)) = {p, q} := by
                  ext v
                  simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · exact fun h => h.2
                  · rintro (rfl | rfl)
                    · exact ⟨hpSide, Or.inl rfl⟩
                    · exact ⟨hqSide, Or.inr rfl⟩
                rw [hfilt, Finset.card_pair hpq]
          _ = 2 * HSide.card := by simp [mul_comm]
      have hodd_n : Odd n := Nat.not_even_iff_odd.mp heven
      rcases hodd_n with ⟨k, rfl⟩
      omega
    have h1 : T.card ≤ 2 * n * (n - 1) - (2 * n - 4) := by omega
    rw [← hT_card]
    have hodd_n : Odd n := Nat.not_even_iff_odd.mp heven
    rcases hodd_n with ⟨k, rfl⟩
    rw [← odd_arith (show 1 ≤ k by omega)]
    exact h1

end UpperBound

section EulerTrail

def IsETrail {n : ℕ} (E : Finset (Sym2 (Point n))) (vs : List (Point n)) : Prop :=
  (∀ e ∈ edgeList vs, e ∈ E) ∧ (edgeList vs).Nodup

def Reachable {n : ℕ} (E : Finset (Sym2 (Point n))) : Point n → Point n → Prop :=
  Relation.ReflTransGen (fun u v => s(u, v) ∈ E)

lemma reachable_symm {n : ℕ} {E : Finset (Sym2 (Point n))} {u v : Point n}
    (h : Reachable E u v) : Reachable E v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head (by simpa [Sym2.eq_swap] using hstep) ih

lemma exists_max_etrail {n : ℕ} (E : Finset (Sym2 (Point n))) (a : Point n) :
    ∃ (ws : List (Point n)) (hne : ws ≠ []),
      ws.head hne = a ∧ IsETrail E ws ∧
      ∀ (vs : List (Point n)) (hvne : vs ≠ []),
        vs.head hvne = a → IsETrail E vs → vs.length ≤ ws.length := by
  let S : Finset ℕ := (Finset.range (E.card + 2)).filter
    (fun k => ∃ (vs : List (Point n)) (hne : vs ≠ []),
      vs.head hne = a ∧ IsETrail E vs ∧ vs.length = k)
  have h1 : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, [a], List.cons_ne_nil _ _, rfl, ⟨?_, ?_⟩, rfl⟩
    · simp [edgeList]
    · simp [edgeList]
  have hS_ne : S.Nonempty := ⟨1, h1⟩
  let m := S.max' hS_ne
  have hm : m ∈ S := Finset.max'_mem S hS_ne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨_, ws, hne, hhead, htrail, hlen⟩ := hm
  refine ⟨ws, hne, hhead, htrail, fun vs hvne hvhead hvtrail => ?_⟩
  have hle_card : vs.length - 1 ≤ E.card := by
    rw [← edgeList_length, ← List.toFinset_card_of_nodup hvtrail.2]
    apply Finset.card_le_card
    intro e he
    rw [List.mem_toFinset] at he
    exact hvtrail.1 e he
  have hv_mem : vs.length ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, vs, hvne, hvhead, hvtrail, rfl⟩
  have := Finset.le_max' S vs.length hv_mem
  omega

lemma exists_euler_trail {n : ℕ} {E : Finset (Sym2 (Point n))} {a b : Point n}
    (hdiag : ∀ e ∈ E, ¬ e.IsDiag)
    (hodd : ∀ v : Point n, Odd (deg E v) ↔ (a ≠ b ∧ (v = a ∨ v = b)))
    (hreach : ∀ v : Point n, 0 < deg E v → Reachable E a v) :
    ∃ vs : List (Point n), IsETrail E vs ∧ vs.length - 1 = E.card := by
  obtain ⟨ws, hne, hhead, htrail, hmax⟩ := exists_max_etrail E a
  let Ews : Finset (Sym2 (Point n)) := (edgeList ws).toFinset
  have hEws_sub : Ews ⊆ E := by
    intro e he; rw [List.mem_toFinset] at he; exact htrail.1 e he
  let E' : Finset (Sym2 (Point n)) := E \ Ews
  have hws_diag : ∀ e ∈ edgeList ws, ¬ e.IsDiag :=
    fun e he => hdiag e (htrail.1 e he)
  have hlast : ws.getLast hne = b := by
    by_contra hne_b
    let w := ws.getLast hne
    have hdeg_pos : 0 < deg E' w := by
      have hsum : deg Ews w + deg E' w = deg E w := deg_sdiff_add hEws_sub w
      have hodd_ws : Odd (deg Ews w) ↔ a ≠ w := by
        simpa [Ews, hhead, w] using deg_trail_odd_iff ws hne htrail.2 hws_diag w
      have hodd_E : Odd (deg E w) ↔ (a ≠ b ∧ (w = a ∨ w = b)) := hodd w
      by_cases hwa : w = a
      · have hab : a ≠ b := by rw [← hwa]; exact hne_b
        have hE : Odd (deg E w) := hodd_E.mpr ⟨hab, Or.inl hwa⟩
        have hW : Even (deg Ews w) := by
          rw [← Nat.not_odd_iff_even, hodd_ws]; exact not_not.mpr hwa.symm
        rcases hE with ⟨x, hx⟩; rcases hW with ⟨y, hy⟩; omega
      · have hE : Even (deg E w) := by
          rw [← Nat.not_odd_iff_even, hodd_E]; rintro ⟨_, h1 | h2⟩ <;> [exact hwa h1; exact hne_b h2]
        have hW : Odd (deg Ews w) := hodd_ws.mpr (Ne.symm hwa)
        rcases hE with ⟨x, hx⟩; rcases hW with ⟨y, hy⟩; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hdeg_pos
    simp only [E', Finset.mem_filter, Finset.mem_sdiff] at he
    rcases he with ⟨⟨heE, heNot⟩, hwe⟩
    induction e using Sym2.ind with
    | _ p q =>
      rw [Sym2.mem_iff] at hwe
      have hu : ∃ u : Point n, s(w, u) = s(p, q) := by
        rcases hwe with rfl | rfl
        · exact ⟨q, rfl⟩
        · exact ⟨p, Sym2.eq_swap⟩
      obtain ⟨u, hu⟩ := hu
      have hsu_E : s(w, u) ∈ E := by rw [hu]; exact heE
      have hsu_not : s(w, u) ∉ edgeList ws := by
        intro hmem; apply heNot; rw [← hu]; exact List.mem_toFinset.mpr hmem
      let ws1 := ws ++ [u]
      have hne1 : ws1 ≠ [] := by simp [ws1]
      have hhead1 : ws1.head hne1 = a := by
        cases ws with
        | nil => exact absurd rfl hne
        | cons x xs => simp [ws1] at hhead ⊢; exact hhead
      have hedge1 : edgeList ws1 = edgeList ws ++ [s(w, u)] := edgeList_concat ws u hne
      have htrail1 : IsETrail E ws1 := by
        constructor
        · intro x hx
          rw [hedge1, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact htrail.1 x hx
          · exact hsu_E
        · rw [hedge1, List.nodup_append]
          refine ⟨htrail.2, List.nodup_singleton _, fun x hx y hy => ?_⟩
          rw [List.mem_singleton] at hy
          subst hy
          intro heq
          subst heq
          exact hsu_not hx
      have hlen1 := hmax ws1 hne1 hhead1 htrail1
      simp only [ws1, List.length_append, List.length_singleton] at hlen1
      omega
  have hE'_even : ∀ v : Point n, Even (deg E' v) := by
    intro v
    have hsum : deg Ews v + deg E' v = deg E v := deg_sdiff_add hEws_sub v
    have hodd_ws : Odd (deg Ews v) ↔ Odd (deg E v) := by
      have := deg_trail_odd_iff ws hne htrail.2 hws_diag v
      rw [hhead, hlast] at this
      rw [this, hodd v]
    by_cases h : Odd (deg E v)
    · have hW : Odd (deg Ews v) := hodd_ws.mpr h
      rcases h with ⟨x, hx⟩; rcases hW with ⟨y, hy⟩
      exact ⟨x - y, by omega⟩
    · have hE : Even (deg E v) := Nat.not_odd_iff_even.mp h
      have hW : Even (deg Ews v) := Nat.not_odd_iff_even.mp (fun hw => h (hodd_ws.mp hw))
      rcases hE with ⟨x, hx⟩; rcases hW with ⟨y, hy⟩
      exact ⟨x - y, by omega⟩
  have hE'_empty : E' = ∅ := by
    by_contra hE'_ne
    obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hE'_ne
    have htouch : ∃ v ∈ ws, 0 < deg E' v := by
      induction e0 using Sym2.ind with
      | _ x y =>
        have hx_pos' : 0 < deg E' x :=
          Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr ⟨he0, by simp⟩⟩
        have hx_pos : 0 < deg E x := by
          have hsum : deg Ews x + deg E' x = deg E x := deg_sdiff_add hEws_sub x
          omega
        have hrx : Reachable E a x := hreach x hx_pos
        have ha_mem : a ∈ ws := by rw [← hhead]; exact List.head_mem hne
        have hstep : ∀ z, Reachable E a z → 0 < deg E' z → ∃ v ∈ ws, 0 < deg E' v := by
          intro z hrz
          induction hrz with
          | refl => intro hpos; exact ⟨a, ha_mem, hpos⟩
          | @tail u w _ hsuw ih =>
            intro hw_pos
            by_cases hu_pos : 0 < deg E' u
            · exact ih hu_pos
            · have hsuw_not_E' : s(u, w) ∉ E' := by
                intro hmem
                have : 0 < deg E' u :=
                  Finset.card_pos.mpr ⟨s(u, w), Finset.mem_filter.mpr ⟨hmem, by simp⟩⟩
                omega
              have hsuw_Ews : s(u, w) ∈ Ews := by
                by_contra hnot
                exact hsuw_not_E' (Finset.mem_sdiff.mpr ⟨hsuw, hnot⟩)
              have hw_mem : w ∈ ws :=
                mem_of_mem_edgeList (List.mem_toFinset.mp hsuw_Ews) (by simp)
              exact ⟨w, hw_mem, hw_pos⟩
        exact hstep x hrx hx_pos'
    obtain ⟨v, hv_ws, hv_pos⟩ := htouch
    obtain ⟨cs, hcs_ne, hcs_head, hcs_trail, hcs_max⟩ := exists_max_etrail E' v
    have hcs_len_ge : 2 ≤ cs.length := by
      obtain ⟨e1, he1⟩ := Finset.card_pos.mp hv_pos
      simp only [Finset.mem_filter] at he1
      rcases he1 with ⟨he1_E', hv_e1⟩
      induction e1 using Sym2.ind with
      | _ p q =>
        rw [Sym2.mem_iff] at hv_e1
        obtain ⟨y, hy⟩ : ∃ y, s(v, y) = s(p, q) := by
          rcases hv_e1 with rfl | rfl
          · exact ⟨q, rfl⟩
          · exact ⟨p, Sym2.eq_swap⟩
        have hvy_E' : s(v, y) ∈ E' := by rw [hy]; exact he1_E'
        have h2 : IsETrail E' [v, y] := by
          constructor
          · intro e he; simp only [edgeList, List.mem_singleton] at he; subst he; exact hvy_E'
          · simp [edgeList]
        have := hcs_max [v, y] (List.cons_ne_nil _ _) rfl h2
        simpa using this
    have hcs_last : cs.getLast hcs_ne = v := by
      by_contra hne_v
      let u := cs.getLast hcs_ne
      let Ecs := (edgeList cs).toFinset
      have hEcs_sub : Ecs ⊆ E' := by
        intro e he; rw [List.mem_toFinset] at he; exact hcs_trail.1 e he
      have hcs_diag : ∀ e ∈ edgeList cs, ¬ e.IsDiag :=
        fun e he => hdiag e (Finset.sdiff_subset (hcs_trail.1 e he))
      have hodd_cs : Odd (deg Ecs u) := by
        have := deg_trail_odd_iff cs hcs_ne hcs_trail.2 hcs_diag u
        rw [hcs_head] at this
        exact this.mpr ⟨Ne.symm hne_v, Or.inr rfl⟩
      have heven_E' : Even (deg E' u) := hE'_even u
      have hsum := deg_sdiff_add hEcs_sub u
      have hrem_pos : 0 < deg (E' \ Ecs) u := by
        rcases hodd_cs with ⟨x, hx⟩; rcases heven_E' with ⟨y, hy⟩; omega
      obtain ⟨e2, he2⟩ := Finset.card_pos.mp hrem_pos
      simp only [Finset.mem_filter, Finset.mem_sdiff] at he2
      rcases he2 with ⟨⟨he2_E', he2_not⟩, hu_e2⟩
      induction e2 using Sym2.ind with
      | _ p q =>
        rw [Sym2.mem_iff] at hu_e2
        obtain ⟨y, hy⟩ : ∃ y, s(u, y) = s(p, q) := by
          rcases hu_e2 with rfl | rfl
          · exact ⟨q, rfl⟩
          · exact ⟨p, Sym2.eq_swap⟩
        have huy_E' : s(u, y) ∈ E' := by rw [hy]; exact he2_E'
        have huy_not : s(u, y) ∉ edgeList cs := by
          intro hmem; apply he2_not; rw [← hy]; exact List.mem_toFinset.mpr hmem
        let cs1 := cs ++ [y]
        have hcs1_ne : cs1 ≠ [] := by simp [cs1]
        have hcs1_head : cs1.head hcs1_ne = v := by
          cases cs with
          | nil => exact absurd rfl hcs_ne
          | cons x xs => simp [cs1] at hcs_head ⊢; exact hcs_head
        have hedge_cs1 : edgeList cs1 = edgeList cs ++ [s(u, y)] := edgeList_concat cs y hcs_ne
        have hcs1_trail : IsETrail E' cs1 := by
          constructor
          · intro x hx
            rw [hedge_cs1, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hcs_trail.1 x hx
            · exact huy_E'
          · rw [hedge_cs1, List.nodup_append]
            refine ⟨hcs_trail.2, List.nodup_singleton _, fun x hx z hz => ?_⟩
            rw [List.mem_singleton] at hz; subst hz; intro heq; subst heq; exact huy_not hx
        have := hcs_max cs1 hcs1_ne hcs1_head hcs1_trail
        simp only [cs1, List.length_append, List.length_singleton] at this
        omega
    obtain ⟨pref, suff, hws_eq⟩ := List.append_of_mem hv_ws
    let ws' := pref ++ cs ++ suff
    have hcs_decomp : cs.dropLast ++ [v] = cs := by
      have := List.dropLast_append_getLast hcs_ne
      rwa [hcs_last] at this
    have hedge_cs_suff : edgeList (cs ++ suff) = edgeList cs ++ edgeList (v :: suff) := by
      have h1 : cs ++ suff = cs.dropLast ++ v :: suff := by
        conv_lhs => rw [← hcs_decomp]
        simp
      rw [h1, edgeList_append_cons, hcs_decomp]
    have hedge_ws' : edgeList ws' = edgeList (pref ++ [v]) ++ edgeList cs ++ edgeList (v :: suff) := by
      cases cs with
      | nil => exact absurd rfl hcs_ne
      | cons c ct =>
        simp only [List.head_cons] at hcs_head
        subst hcs_head
        have hws'_eq : ws' = pref ++ c :: (ct ++ suff) := by simp [ws']
        rw [hws'_eq, edgeList_append_cons]
        have h2 : c :: (ct ++ suff) = (c :: ct) ++ suff := rfl
        rw [h2, hedge_cs_suff, List.append_assoc]
    have hedge_ws : edgeList ws = edgeList (pref ++ [v]) ++ edgeList (v :: suff) := by
      rw [hws_eq, edgeList_append_cons]
    have hws'_ne : ws' ≠ [] := by
      intro h; simp [ws', hcs_ne] at h
    have hws'_head : ws'.head hws'_ne = a := by
      cases pref with
      | nil =>
        simp only [List.nil_append] at hws_eq
        have hv_eq_a : v = a := by rw [← hhead]; simp [hws_eq]
        cases cs with
        | nil => exact absurd rfl hcs_ne
        | cons c ct =>
          simp only [List.head_cons] at hcs_head
          simp only [ws', List.nil_append, List.cons_append, List.head_cons]
          exact hcs_head.trans hv_eq_a
      | cons p pt =>
        have hp_eq_a : p = a := by rw [← hhead]; simp [hws_eq]
        simp only [ws', List.cons_append, List.head_cons]
        exact hp_eq_a
    have hws'_trail : IsETrail E ws' := by
      constructor
      · intro e he
        rw [hedge_ws', List.mem_append, List.mem_append] at he
        rcases he with (he | he) | he
        · exact htrail.1 e (by rw [hedge_ws, List.mem_append]; exact Or.inl he)
        · exact Finset.sdiff_subset (hcs_trail.1 e he)
        · exact htrail.1 e (by rw [hedge_ws, List.mem_append]; exact Or.inr he)
      · have hnd_ws : (edgeList (pref ++ [v]) ++ edgeList (v :: suff)).Nodup := by
          rw [← hedge_ws]; exact htrail.2
        rw [List.nodup_append] at hnd_ws
        have hdisj_cs : ∀ e ∈ edgeList cs, e ∉ edgeList ws := by
          intro e he hmem
          have heE' := hcs_trail.1 e he
          have heEws : e ∈ Ews := List.mem_toFinset.mpr hmem
          exact (Finset.mem_sdiff.mp heE').2 heEws
        rw [hedge_ws', List.nodup_append, List.nodup_append]
        refine ⟨⟨hnd_ws.1, hcs_trail.2, fun x hx y hy hxy => ?_⟩, hnd_ws.2.1, fun x hx y hy hxy => ?_⟩
        · subst hxy
          exact hdisj_cs x hy (by rw [hedge_ws, List.mem_append]; exact Or.inl hx)
        · subst hxy
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hnd_ws.2.2 x hx x hy rfl
          · exact hdisj_cs x hx (by rw [hedge_ws, List.mem_append]; exact Or.inr hy)
    have hlen_ws' := hmax ws' hws'_ne hws'_head hws'_trail
    have hws_len : ws.length = pref.length + 1 + suff.length := by
      rw [hws_eq]; simp; omega
    have hws'_len : ws'.length = pref.length + cs.length + suff.length := by
      simp [ws', List.length_append]; omega
    omega
  have hEws_eq : Ews = E := by
    ext e
    constructor
    · exact fun h => hEws_sub h
    · intro he
      by_contra hnot
      have : e ∈ E' := Finset.mem_sdiff.mpr ⟨he, hnot⟩
      rw [hE'_empty] at this
      exact Finset.notMem_empty e this
  refine ⟨ws, htrail, ?_⟩
  rw [← edgeList_length, ← List.toFinset_card_of_nodup htrail.2]
  exact congrArg Finset.card hEws_eq

end EulerTrail

section LowerBound

def IsInterior {n : ℕ} (p : Point n) : Prop :=
  0 < p.1.val ∧ p.1.val + 1 < n ∧ 0 < p.2.val ∧ p.2.val + 1 < n

lemma reachable_interior {n : ℕ} (hn : 2 < n) {H0 : Finset (Sym2 (Point n))}
    (hH_bdry : ∀ e ∈ H0, ∀ p : Point n, p ∈ e → ¬ IsInterior p)
    (p : Point n) (hp : IsInterior p) :
    Reachable (gridEdges n \ H0) (⟨1, by omega⟩, ⟨1, by omega⟩) p := by
  have hedge : ∀ u v : Point n, Adjacent u v → (IsInterior u ∨ IsInterior v) →
      s(u, v) ∈ gridEdges n \ H0 := by
    intro u v hadj hint
    refine Finset.mem_sdiff.mpr ⟨mem_gridEdges_iff.mpr hadj, fun hmem => ?_⟩
    rcases hint with hu | hv
    · exact hH_bdry _ hmem u (by simp) hu
    · exact hH_bdry _ hmem v (by simp) hv
  have hrow : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjn : j + 1 < n) →
      Reachable (gridEdges n \ H0) (⟨1, by omega⟩, ⟨1, by omega⟩) (⟨1, by omega⟩, ⟨j, by omega⟩) := by
    intro j hj1 hjn
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0; exact Relation.ReflTransGen.refl
      · have ih' := ih (by omega) (by omega)
        refine Relation.ReflTransGen.tail ih'
          (hedge _ _ (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩))
  have hcol : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hin : i + 1 < n) →
      Reachable (gridEdges n \ H0) (⟨1, by omega⟩, p.2) (⟨i, by omega⟩, p.2) := by
    intro i hi1 hin
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hi0 : i = 0
      · subst hi0; exact Relation.ReflTransGen.refl
      · have ih' := ih (by omega) (by omega)
        refine Relation.ReflTransGen.tail ih'
          (hedge _ _ (Or.inr ⟨rfl, Or.inl rfl⟩) (Or.inr ⟨by dsimp; omega, by dsimp; omega, hp.2.2.1, hp.2.2.2⟩))
  rcases hp with ⟨hp1a, hp1b, hp2a, hp2b⟩
  have h1 := hrow p.2.val (by omega) hp2b
  have h2 := hcol p.1.val (by omega) hp1b
  exact Relation.ReflTransGen.trans h1 h2

lemma reachable_noncorner {n : ℕ} (hn : 2 < n) {H0 : Finset (Sym2 (Point n))}
    (hH_bdry : ∀ e ∈ H0, ∀ p : Point n, p ∈ e → ¬ IsInterior p)
    (p : Point n) (hp : (0 < p.1.val ∧ p.1.val + 1 < n) ∨ (0 < p.2.val ∧ p.2.val + 1 < n)) :
    Reachable (gridEdges n \ H0) (⟨1, by omega⟩, ⟨1, by omega⟩) p := by
  have hedge : ∀ u v : Point n, Adjacent u v → IsInterior u → s(u, v) ∈ gridEdges n \ H0 := by
    intro u v hadj hu
    exact Finset.mem_sdiff.mpr ⟨mem_gridEdges_iff.mpr hadj, fun hmem => hH_bdry _ hmem u (by simp) hu⟩
  by_cases hint : IsInterior p
  · exact reachable_interior hn hH_bdry p hint
  · have hp1 := p.1.isLt; have hp2 := p.2.isLt
    rcases hp with ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
    · by_cases h20 : p.2.val = 0
      · let q : Point n := (p.1, ⟨1, by omega⟩)
        have hq : IsInterior q := ⟨h1a, h1b, by dsimp [q]; omega, by dsimp [q]; omega⟩
        exact Relation.ReflTransGen.tail (reachable_interior hn hH_bdry q hq)
          (hedge q p (Or.inl ⟨rfl, Or.inr (by simp [q, h20])⟩) hq)
      · have h2n : p.2.val + 1 = n := by unfold IsInterior at hint; omega
        let q : Point n := (p.1, ⟨n - 2, by omega⟩)
        have hq : IsInterior q := ⟨h1a, h1b, by dsimp [q]; omega, by dsimp [q]; omega⟩
        exact Relation.ReflTransGen.tail (reachable_interior hn hH_bdry q hq)
          (hedge q p (Or.inl ⟨rfl, Or.inl (by simp [q]; omega)⟩) hq)
    · by_cases h10 : p.1.val = 0
      · let q : Point n := (⟨1, by omega⟩, p.2)
        have hq : IsInterior q := ⟨by dsimp [q]; omega, by dsimp [q]; omega, h2a, h2b⟩
        exact Relation.ReflTransGen.tail (reachable_interior hn hH_bdry q hq)
          (hedge q p (Or.inr ⟨rfl, Or.inr (by simp [q, h10])⟩) hq)
      · have h1n : p.1.val + 1 = n := by unfold IsInterior at hint; omega
        let q : Point n := (⟨n - 2, by omega⟩, p.2)
        have hq : IsInterior q := ⟨by dsimp [q]; omega, by dsimp [q]; omega, h2a, h2b⟩
        exact Relation.ReflTransGen.tail (reachable_interior hn hH_bdry q hq)
          (hedge q p (Or.inr ⟨rfl, Or.inl (by simp [q]; omega)⟩) hq)

lemma deg_image_pair_horiz {n m : ℕ} (row offset : ℕ) (hrow : row < n)
    (hoff : ∀ j : Fin m, 2 * j.val + offset + 1 < n) (p : Point n) :
    let f : Fin m → Sym2 (Point n) :=
      fun j => s((⟨row, hrow⟩, ⟨2 * j.val + offset, by have := hoff j; omega⟩),
                 (⟨row, hrow⟩, ⟨2 * j.val + offset + 1, hoff j⟩))
    deg ((Finset.univ : Finset (Fin m)).image f) p =
      if p.1.val = row ∧ offset ≤ p.2.val ∧ p.2.val < offset + 2 * m then 1 else 0 := by
  intro f
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at hab
    ext; omega
  unfold deg
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf_inj]
  split_ifs with h
  · let j0 : Fin m := ⟨(p.2.val - offset) / 2, by omega⟩
    have hset : (Finset.univ : Finset (Fin m)).filter (fun j => p ∈ f j) = {j0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f,
        Sym2.mem_iff, Prod.ext_iff, Fin.ext_iff, j0]
      constructor
      · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> omega
      · intro hj
        have : p.2.val = 2 * j.val + offset ∨ p.2.val = 2 * j.val + offset + 1 := by omega
        rcases this with h2 | h2
        · exact Or.inl ⟨h.1, h2⟩
        · exact Or.inr ⟨h.1, h2⟩
    rw [hset, Finset.card_singleton]
  · have hset : (Finset.univ : Finset (Fin m)).filter (fun j => p ∈ f j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, f,
        Sym2.mem_iff, Prod.ext_iff, Fin.ext_iff]
      have hj := j.isLt
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    rw [hset, Finset.card_empty]

lemma deg_image_pair_vert {n m : ℕ} (col offset : ℕ) (hcol : col < n)
    (hoff : ∀ i : Fin m, 2 * i.val + offset + 1 < n) (p : Point n) :
    let f : Fin m → Sym2 (Point n) :=
      fun i => s((⟨2 * i.val + offset, by have := hoff i; omega⟩, ⟨col, hcol⟩),
                 (⟨2 * i.val + offset + 1, hoff i⟩, ⟨col, hcol⟩))
    deg ((Finset.univ : Finset (Fin m)).image f) p =
      if p.2.val = col ∧ offset ≤ p.1.val ∧ p.1.val < offset + 2 * m then 1 else 0 := by
  intro f
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at hab
    ext; omega
  unfold deg
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf_inj]
  split_ifs with h
  · let i0 : Fin m := ⟨(p.1.val - offset) / 2, by omega⟩
    have hset : (Finset.univ : Finset (Fin m)).filter (fun i => p ∈ f i) = {i0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f,
        Sym2.mem_iff, Prod.ext_iff, Fin.ext_iff, i0]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
      · intro hi
        have : p.1.val = 2 * i.val + offset ∨ p.1.val = 2 * i.val + offset + 1 := by omega
        rcases this with h1 | h1
        · exact Or.inl ⟨h1, h.1⟩
        · exact Or.inr ⟨h1, h.1⟩
    rw [hset, Finset.card_singleton]
  · have hset : (Finset.univ : Finset (Fin m)).filter (fun i => p ∈ f i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, f,
        Sym2.mem_iff, Prod.ext_iff, Fin.ext_iff]
      have hi := i.isLt
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    rw [hset, Finset.card_empty]

lemma lower_bound_even {k : ℕ} (hk : 2 ≤ k) : answer (2 * k) ∈ lengths (2 * k) := by
  set n := 2 * k with hn_def
  have hn : 2 < n := by omega
  let fTop : Fin (k - 1) → Sym2 (Point n) :=
    fun j => s((⟨0, by omega⟩, ⟨2 * j.val + 1, by omega⟩),
               (⟨0, by omega⟩, ⟨2 * j.val + 2, by omega⟩))
  let fBot : Fin (k - 1) → Sym2 (Point n) :=
    fun j => s((⟨n - 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩),
               (⟨n - 1, by omega⟩, ⟨2 * j.val + 2, by omega⟩))
  let fLeft : Fin (k - 1) → Sym2 (Point n) :=
    fun i => s((⟨2 * i.val + 1, by omega⟩, ⟨0, by omega⟩),
               (⟨2 * i.val + 2, by omega⟩, ⟨0, by omega⟩))
  let fRight : Fin (k - 2) → Sym2 (Point n) :=
    fun i => s((⟨2 * i.val + 1, by omega⟩, ⟨n - 1, by omega⟩),
               (⟨2 * i.val + 2, by omega⟩, ⟨n - 1, by omega⟩))
  let hTop := (Finset.univ : Finset (Fin (k - 1))).image fTop
  let hBot := (Finset.univ : Finset (Fin (k - 1))).image fBot
  let hLeft := (Finset.univ : Finset (Fin (k - 1))).image fLeft
  let hRight := (Finset.univ : Finset (Fin (k - 2))).image fRight
  let H0 := ((hTop ∪ hBot) ∪ hLeft) ∪ hRight
  have hH0_sub : H0 ⊆ gridEdges n := by
    intro e he
    simp only [H0, hTop, hBot, hLeft, hRight, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at he
    rcases he with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact mem_gridEdges_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact mem_gridEdges_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hd_tb : Disjoint hTop hBot := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [hTop, hBot, fTop, fBot, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨j1, rfl⟩; rcases h2 with ⟨j2, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h1 <;> omega
  have hd_tbl : Disjoint (hTop ∪ hBot) hLeft := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [hTop, hBot, hLeft, fTop, fBot, fLeft, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨i, rfl⟩
    rcases h1 with ⟨j, h⟩ | ⟨j, h⟩ <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h1 <;> omega
  have hd_tblr : Disjoint ((hTop ∪ hBot) ∪ hLeft) hRight := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [hTop, hBot, hLeft, hRight, fTop, fBot, fLeft, fRight, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨i, rfl⟩
    rcases h1 with (⟨j, h⟩ | ⟨j, h⟩) | ⟨j, h⟩ <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h1 <;> omega
  have hcard_H0 : H0.card = 2 * n - 5 := by
    have hinj1 : Function.Injective fTop := fun a b h => by
      simp only [fTop, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at h; ext; omega
    have hinj2 : Function.Injective fBot := fun a b h => by
      simp only [fBot, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at h; ext; omega
    have hinj3 : Function.Injective fLeft := fun a b h => by
      simp only [fLeft, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at h; ext; omega
    have hinj4 : Function.Injective fRight := fun a b h => by
      simp only [fRight, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at h; ext; omega
    simp only [H0, Finset.card_union_of_disjoint hd_tblr, Finset.card_union_of_disjoint hd_tbl,
      Finset.card_union_of_disjoint hd_tb, hTop, hBot, hLeft, hRight,
      Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      Finset.card_image_of_injective _ hinj3, Finset.card_image_of_injective _ hinj4,
      Finset.card_univ, Fintype.card_fin]
    omega
  let E := gridEdges n \ H0
  have hcard_E : E.card = answer n := by
    have h1 : H0.card + E.card = (gridEdges n).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hH0_sub]
    rw [card_gridEdges, hcard_H0] at h1
    unfold answer
    have hev : Even n := ⟨k, by omega⟩
    rw [if_pos hev]
    have h1' : 2 * (2 * k) - 5 + E.card = 2 * (2 * k) * (2 * k - 1) := by
      simpa [hn_def] using h1
    have h2 : E.card = 2 * (2 * k) * (2 * k - 1) - (2 * (2 * k) - 5) := by omega
    rw [h2, hn_def, ← even_arith hk]
  let a : Point n := (⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)
  let b : Point n := (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
  have hab : a ≠ b := by
    intro h; simp only [a, b, Prod.mk.injEq, Fin.mk.injEq] at h; omega
  have hdeg_H0 : ∀ p : Point n,
      deg H0 p =
        (if p.1.val = 0 ∧ 1 ≤ p.2.val ∧ p.2.val < 1 + 2 * (k - 1) then 1 else 0) +
        (if p.1.val = n - 1 ∧ 1 ≤ p.2.val ∧ p.2.val < 1 + 2 * (k - 1) then 1 else 0) +
        (if p.2.val = 0 ∧ 1 ≤ p.1.val ∧ p.1.val < 1 + 2 * (k - 1) then 1 else 0) +
        (if p.2.val = n - 1 ∧ 1 ≤ p.1.val ∧ p.1.val < 1 + 2 * (k - 2) then 1 else 0) := by
    intro p
    simp only [H0, deg_union_disjoint hd_tblr, deg_union_disjoint hd_tbl, deg_union_disjoint hd_tb]
    rw [deg_image_pair_horiz 0 1 (by omega) (fun j => by omega) p,
        deg_image_pair_horiz (n - 1) 1 (by omega) (fun j => by omega) p,
        deg_image_pair_vert 0 1 (by omega) (fun i => by omega) p,
        deg_image_pair_vert (n - 1) 1 (by omega) (fun i => by omega) p]
  have hodd_E : ∀ v : Point n, Odd (deg E v) ↔ (a ≠ b ∧ (v = a ∨ v = b)) := by
    intro v
    have hsum : deg H0 v + deg E v = deg (gridEdges n) v := deg_sdiff_add hH0_sub v
    rw [hdeg_H0 v, deg_gridEdges n v] at hsum
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    rw [Nat.odd_iff]
    constructor
    · intro hodd
      refine ⟨hab, ?_⟩
      by_cases h1 : v.1.val = 0
      · by_cases h2 : v.2.val = 0
        · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
          omega
        · by_cases h2n : v.2.val = n - 1
          · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
            omega
          · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
            omega
      · by_cases h1n : v.1.val = n - 1
        · by_cases h2 : v.2.val = 0
          · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
            omega
          · by_cases h2n : v.2.val = n - 1
            · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
              omega
            · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
              omega
        · by_cases h2 : v.2.val = 0
          · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
            omega
          · by_cases h2n : v.2.val = n - 1
            · by_cases h1ab : v.1.val < 1 + 2 * (k - 2)
              · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
                omega
              · have : v.1.val = n - 3 ∨ v.1.val = n - 2 := by omega
                rcases this with h | h
                · left; ext <;> dsimp [a] <;> omega
                · right; ext <;> dsimp [b] <;> omega
            · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
              omega
    · rintro ⟨_, rfl | rfl⟩
      · have ha1 : a.1.val = n - 3 := rfl
        have ha2 : a.2.val = n - 1 := rfl
        rw [ha1, ha2] at hsum
        repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
        omega
      · have hb1 : b.1.val = n - 2 := rfl
        have hb2 : b.2.val = n - 1 := rfl
        rw [hb1, hb2] at hsum
        repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
        omega
  have hH_bdry : ∀ e ∈ H0, ∀ p : Point n, p ∈ e → ¬ IsInterior p := by
    intro e he p hp hint
    simp only [H0, hTop, hBot, hLeft, hRight, fTop, fBot, fLeft, fRight, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;>
      rw [Sym2.mem_iff] at hp <;> rcases hp with rfl | rfl <;>
      rcases hint with ⟨h1, h2, h3, h4⟩ <;> dsimp at h1 h2 h3 h4 <;> omega
  have hreach_center : ∀ v : Point n, Reachable E (⟨1, by omega⟩, ⟨1, by omega⟩) v := by
    intro v
    by_cases hnc : (0 < v.1.val ∧ v.1.val + 1 < n) ∨ (0 < v.2.val ∧ v.2.val + 1 < n)
    · exact reachable_noncorner hn hH_bdry v hnc
    · have hv1 := v.1.isLt; have hv2 := v.2.isLt
      have hcorner : (v.1.val = 0 ∨ v.1.val = n - 1) ∧ (v.2.val = 0 ∨ v.2.val = n - 1) := by omega
      have hnot_H0 : ∀ p q : Point n,
          s(p, q) ∈ gridEdges n → (p.1.val = 0 ∧ p.2.val = 0 ∨ p.1.val = 0 ∧ p.2.val = n - 1 ∨
            p.1.val = n - 1 ∧ p.2.val = 0 ∨ p.1.val = n - 1 ∧ p.2.val = n - 1) →
          s(p, q) ∈ E := by
        intro p q hge hp
        refine Finset.mem_sdiff.mpr ⟨hge, fun hmem => ?_⟩
        simp only [H0, hTop, hBot, hLeft, hRight, fTop, fBot, fLeft, fRight, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with ((⟨j, h⟩ | ⟨j, h⟩) | ⟨i, h⟩) | ⟨i, h⟩ <;>
          rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;>
          simp only [Prod.ext_iff, Fin.ext_iff] at h1 <;>
          rcases hp with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rcases hcorner with ⟨h1 | h1, h2 | h2⟩
      · let u : Point n := (⟨0, by omega⟩, ⟨1, by omega⟩)
        have hv_eq : v = (⟨0, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [hv_eq]
        refine Relation.ReflTransGen.tail (reachable_noncorner hn hH_bdry u (Or.inr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩)) ?_
        rw [Sym2.eq_swap]
        exact hnot_H0 _ u (mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
      · let u : Point n := (⟨0, by omega⟩, ⟨n - 2, by omega⟩)
        have hv_eq : v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [hv_eq]
        refine Relation.ReflTransGen.tail (reachable_noncorner hn hH_bdry u (Or.inr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩)) ?_
        rw [Sym2.eq_swap]
        exact hnot_H0 _ u (mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp [u]; omega)⟩))
          (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · let u : Point n := (⟨n - 2, by omega⟩, ⟨0, by omega⟩)
        have hv_eq : v = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [hv_eq]
        refine Relation.ReflTransGen.tail (reachable_noncorner hn hH_bdry u (Or.inl ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩)) ?_
        rw [Sym2.eq_swap]
        exact hnot_H0 _ u (mem_gridEdges_iff.mpr (Or.inr ⟨rfl, Or.inr (by dsimp [u]; omega)⟩))
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · let u : Point n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
        have hv_eq : v = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [hv_eq]
        refine Relation.ReflTransGen.tail (reachable_noncorner hn hH_bdry u (Or.inr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩)) ?_
        rw [Sym2.eq_swap]
        exact hnot_H0 _ u (mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp [u]; omega)⟩))
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  obtain ⟨vs, htrail, hlen⟩ := exists_euler_trail (E := E) (a := a) (b := b)
    (fun e he => not_isDiag_of_mem_gridEdges (Finset.sdiff_subset he))
    hodd_E
    (fun v _ => Relation.ReflTransGen.trans (reachable_symm (hreach_center a)) (hreach_center v))
  refine ⟨vs, ⟨(edgewise_iff_subset_gridEdges vs).mpr
    (fun e he => Finset.sdiff_subset (htrail.1 e he)), htrail.2⟩, ?_⟩
  rw [hlen, hcard_E]

lemma lower_bound_odd {k : ℕ} (hk : 1 ≤ k) : answer (2 * k + 1) ∈ lengths (2 * k + 1) := by
  set n := 2 * k + 1 with hn_def
  have hn : 2 < n := by omega
  let fTop : Fin (k - 1) → Sym2 (Point n) :=
    fun j => s((⟨0, by omega⟩, ⟨2 * j.val + 2, by omega⟩),
               (⟨0, by omega⟩, ⟨2 * j.val + 3, by omega⟩))
  let fLeft : Fin (k - 1) → Sym2 (Point n) :=
    fun i => s((⟨2 * i.val + 2, by omega⟩, ⟨0, by omega⟩),
               (⟨2 * i.val + 3, by omega⟩, ⟨0, by omega⟩))
  let fBot : Fin (k - 1) → Sym2 (Point n) :=
    fun j => s((⟨n - 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩),
               (⟨n - 1, by omega⟩, ⟨2 * j.val + 2, by omega⟩))
  let fRight : Fin (k - 1) → Sym2 (Point n) :=
    fun i => s((⟨2 * i.val + 1, by omega⟩, ⟨n - 1, by omega⟩),
               (⟨2 * i.val + 2, by omega⟩, ⟨n - 1, by omega⟩))
  let c1 : Sym2 (Point n) := s((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨0, by omega⟩, ⟨1, by omega⟩))
  let c2 : Sym2 (Point n) := s((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩))
  let hCorner : Finset (Sym2 (Point n)) := {c1, c2}
  let hTop := (Finset.univ : Finset (Fin (k - 1))).image fTop
  let hLeft := (Finset.univ : Finset (Fin (k - 1))).image fLeft
  let hBot := (Finset.univ : Finset (Fin (k - 1))).image fBot
  let hRight := (Finset.univ : Finset (Fin (k - 1))).image fRight
  let H0 := (((hTop ∪ hLeft) ∪ hBot) ∪ hRight) ∪ hCorner
  have hH0_sub : H0 ⊆ gridEdges n := by
    intro e he
    simp only [H0, hTop, hLeft, hBot, hRight, hCorner, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with (((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨i, rfl⟩) | (rfl | rfl)
    · exact mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact mem_gridEdges_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact mem_gridEdges_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact mem_gridEdges_iff.mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hd_tl : Disjoint hTop hLeft := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [hTop, hLeft, fTop, fLeft, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨j1, rfl⟩; rcases h2 with ⟨i1, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h1 <;> omega
  have hd_tlb : Disjoint (hTop ∪ hLeft) hBot := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [hTop, hLeft, hBot, fTop, fLeft, fBot, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨j2, rfl⟩
    rcases h1 with ⟨j1, h⟩ | ⟨i1, h⟩ <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h1 <;> omega
  have hd_tlbr : Disjoint ((hTop ∪ hLeft) ∪ hBot) hRight := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [hTop, hLeft, hBot, hRight, fTop, fLeft, fBot, fRight, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h2 with ⟨i2, rfl⟩
    rcases h1 with (⟨j1, h⟩ | ⟨i1, h⟩) | ⟨j1, h⟩ <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h1 <;> omega
  have hd_all : Disjoint (((hTop ∪ hLeft) ∪ hBot) ∪ hRight) hCorner := by
    rw [Finset.disjoint_left]; intro e h1 h2
    simp only [hTop, hLeft, hBot, hRight, hCorner, fTop, fLeft, fBot, fRight, c1, c2,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    rcases h2 with rfl | rfl <;>
      rcases h1 with ((⟨j, h⟩ | ⟨j, h⟩) | ⟨j, h⟩) | ⟨j, h⟩ <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at h1 <;> omega
  have hc12 : c1 ≠ c2 := by
    intro h
    simp only [c1, c2, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at h
    omega
  have hcard_H0 : H0.card = 2 * n - 4 := by
    have hinj1 : Function.Injective fTop := fun a b h => by
      simp only [fTop, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at h; ext; omega
    have hinj2 : Function.Injective fLeft := fun a b h => by
      simp only [fLeft, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at h; ext; omega
    have hinj3 : Function.Injective fBot := fun a b h => by
      simp only [fBot, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at h; ext; omega
    have hinj4 : Function.Injective fRight := fun a b h => by
      simp only [fRight, Sym2.eq_iff, Prod.mk.injEq, Fin.mk.injEq] at h; ext; omega
    simp only [H0, Finset.card_union_of_disjoint hd_all, Finset.card_union_of_disjoint hd_tlbr,
      Finset.card_union_of_disjoint hd_tlb, Finset.card_union_of_disjoint hd_tl,
      hTop, hLeft, hBot, hRight, hCorner, Finset.card_pair hc12,
      Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
      Finset.card_image_of_injective _ hinj3, Finset.card_image_of_injective _ hinj4,
      Finset.card_univ, Fintype.card_fin]
    omega
  let E := gridEdges n \ H0
  have hcard_E : E.card = answer n := by
    have h1 : H0.card + E.card = (gridEdges n).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hH0_sub]
    rw [card_gridEdges, hcard_H0] at h1
    unfold answer
    have hodd_n : ¬ Even n := by rw [Nat.not_even_iff_odd]; exact ⟨k, by omega⟩
    rw [if_neg hodd_n]
    have h1' : 2 * (2 * k + 1) - 4 + E.card = 2 * (2 * k + 1) * (2 * k + 1 - 1) := by
      simpa [hn_def] using h1
    have h2 : E.card = 2 * (2 * k + 1) * (2 * k + 1 - 1) - (2 * (2 * k + 1) - 4) := by omega
    rw [h2, hn_def, ← odd_arith hk]
  let a : Point n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
  let b : Point n := (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)
  have hab : a ≠ b := by
    intro h; simp only [a, b, Prod.mk.injEq, Fin.mk.injEq] at h; omega
  have hdeg_corner : ∀ p : Point n,
      deg hCorner p = (if p ∈ c1 then 1 else 0) + (if p ∈ c2 then 1 else 0) := by
    intro p
    have : hCorner = insert c1 {c2} := rfl
    rw [this, deg_insert_of_not_mem (by simp [hc12])]
    have hsing : deg ({c2} : Finset (Sym2 (Point n))) p = if p ∈ c2 then 1 else 0 := by
      unfold deg; rw [Finset.filter_singleton]; split_ifs <;> simp
    rw [hsing, add_comm]
  have hdeg_H0 : ∀ p : Point n,
      deg H0 p =
        (if p.1.val = 0 ∧ 2 ≤ p.2.val ∧ p.2.val < 2 + 2 * (k - 1) then 1 else 0) +
        (if p.2.val = 0 ∧ 2 ≤ p.1.val ∧ p.1.val < 2 + 2 * (k - 1) then 1 else 0) +
        (if p.1.val = n - 1 ∧ 1 ≤ p.2.val ∧ p.2.val < 1 + 2 * (k - 1) then 1 else 0) +
        (if p.2.val = n - 1 ∧ 1 ≤ p.1.val ∧ p.1.val < 1 + 2 * (k - 1) then 1 else 0) +
        ((if p.1.val = 0 ∧ p.2.val = 0 ∨ p.1.val = 0 ∧ p.2.val = 1 then 1 else 0) +
         (if p.1.val = 0 ∧ p.2.val = 0 ∨ p.1.val = 1 ∧ p.2.val = 0 then 1 else 0)) := by
    intro p
    simp only [H0, deg_union_disjoint hd_all, deg_union_disjoint hd_tlbr,
      deg_union_disjoint hd_tlb, deg_union_disjoint hd_tl]
    rw [deg_image_pair_horiz 0 2 (by omega) (fun j => by omega) p,
        deg_image_pair_vert 0 2 (by omega) (fun i => by omega) p,
        deg_image_pair_horiz (n - 1) 1 (by omega) (fun j => by omega) p,
        deg_image_pair_vert (n - 1) 1 (by omega) (fun i => by omega) p,
        hdeg_corner p]
    simp only [c1, c2, Sym2.mem_iff, Prod.ext_iff, Fin.ext_iff]
  have hodd_E : ∀ v : Point n, Odd (deg E v) ↔ (a ≠ b ∧ (v = a ∨ v = b)) := by
    intro v
    have hsum : deg H0 v + deg E v = deg (gridEdges n) v := deg_sdiff_add hH0_sub v
    rw [hdeg_H0 v, deg_gridEdges n v] at hsum
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    rw [Nat.odd_iff]
    constructor
    · intro hodd
      refine ⟨hab, ?_⟩
      by_cases h1 : v.1.val = 0
      · by_cases h2 : v.2.val = 0
        · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
          omega
        · by_cases h21 : v.2.val = 1
          · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
            omega
          · by_cases h2n : v.2.val = n - 1
            · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
              omega
            · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
              omega
      · by_cases h1n : v.1.val = n - 1
        · by_cases h2 : v.2.val = 0
          · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
            omega
          · by_cases h2n : v.2.val = n - 1
            · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
              omega
            · by_cases h2lt : v.2.val < 1 + 2 * (k - 1)
              · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
                omega
              · left; ext <;> dsimp [a] <;> omega
        · by_cases h2 : v.2.val = 0
          · by_cases h11 : v.1.val = 1
            · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
              omega
            · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
              omega
          · by_cases h2n : v.2.val = n - 1
            · by_cases h1lt' : v.1.val < 1 + 2 * (k - 1)
              · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
                omega
              · right; ext <;> dsimp [b] <;> omega
            · repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
              omega
    · rintro ⟨_, rfl | rfl⟩
      · have ha1 : a.1.val = n - 1 := rfl
        have ha2 : a.2.val = n - 2 := rfl
        rw [ha1, ha2] at hsum
        repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
        omega
      · have hb1 : b.1.val = n - 2 := rfl
        have hb2 : b.2.val = n - 1 := rfl
        rw [hb1, hb2] at hsum
        repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
        omega
  have hH_bdry : ∀ e ∈ H0, ∀ p : Point n, p ∈ e → ¬ IsInterior p := by
    intro e he p hp hint
    simp only [H0, hTop, hLeft, hBot, hRight, hCorner, fTop, fLeft, fBot, fRight, c1, c2,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with (((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨i, rfl⟩) | (rfl | rfl) <;>
      rw [Sym2.mem_iff] at hp <;> rcases hp with rfl | rfl <;>
      rcases hint with ⟨h1, h2, h3, h4⟩ <;> dsimp at h1 h2 h3 h4 <;> omega
  have hreach_center : ∀ v : Point n, 0 < deg E v →
      Reachable E (⟨1, by omega⟩, ⟨1, by omega⟩) v := by
    intro v hv_pos
    by_cases hnc : (0 < v.1.val ∧ v.1.val + 1 < n) ∨ (0 < v.2.val ∧ v.2.val + 1 < n)
    · exact reachable_noncorner hn hH_bdry v hnc
    · have hv1 := v.1.isLt; have hv2 := v.2.isLt
      have hcorner : (v.1.val = 0 ∨ v.1.val = n - 1) ∧ (v.2.val = 0 ∨ v.2.val = n - 1) := by omega
      have hnot_H0 : ∀ p q : Point n,
          s(p, q) ∈ gridEdges n → (p.1.val = 0 ∧ p.2.val = n - 1 ∨
            p.1.val = n - 1 ∧ p.2.val = 0 ∨ p.1.val = n - 1 ∧ p.2.val = n - 1) →
          s(p, q) ∈ E := by
        intro p q hge hp
        refine Finset.mem_sdiff.mpr ⟨hge, fun hmem => ?_⟩
        simp only [H0, hTop, hLeft, hBot, hRight, hCorner, fTop, fLeft, fBot, fRight, c1, c2,
          Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hmem
        rcases hmem with (((⟨j, h⟩ | ⟨j, h⟩) | ⟨j, h⟩) | ⟨j, h⟩) | (h | h) <;>
          rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [Prod.ext_iff, Fin.ext_iff] at h1 h2 <;>
          rcases hp with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rcases hcorner with ⟨h1 | h1, h2 | h2⟩
      · exfalso
        have hsum : deg H0 v + deg E v = deg (gridEdges n) v := deg_sdiff_add hH0_sub v
        rw [hdeg_H0 v, deg_gridEdges n v] at hsum
        repeat (first | rw [if_pos (by omega)] at hsum | rw [if_neg (by omega)] at hsum)
        omega
      · let u : Point n := (⟨0, by omega⟩, ⟨n - 2, by omega⟩)
        have hv_eq : v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [hv_eq]
        refine Relation.ReflTransGen.tail (reachable_noncorner hn hH_bdry u (Or.inr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩)) ?_
        rw [Sym2.eq_swap]
        exact hnot_H0 _ u (mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp [u]; omega)⟩))
          (Or.inl ⟨rfl, rfl⟩)
      · let u : Point n := (⟨n - 2, by omega⟩, ⟨0, by omega⟩)
        have hv_eq : v = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [hv_eq]
        refine Relation.ReflTransGen.tail (reachable_noncorner hn hH_bdry u (Or.inl ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩)) ?_
        rw [Sym2.eq_swap]
        exact hnot_H0 _ u (mem_gridEdges_iff.mpr (Or.inr ⟨rfl, Or.inr (by dsimp [u]; omega)⟩))
          (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · let u : Point n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
        have hv_eq : v = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := Prod.ext (Fin.ext h1) (Fin.ext h2)
        rw [hv_eq]
        refine Relation.ReflTransGen.tail (reachable_noncorner hn hH_bdry u (Or.inr ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩)) ?_
        rw [Sym2.eq_swap]
        exact hnot_H0 _ u (mem_gridEdges_iff.mpr (Or.inl ⟨rfl, Or.inr (by dsimp [u]; omega)⟩))
          (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have ha_pos : 0 < deg E a := by
    have := (hodd_E a).mpr ⟨hab, Or.inl rfl⟩
    rcases this with ⟨x, hx⟩; omega
  obtain ⟨vs, htrail, hlen⟩ := exists_euler_trail (E := E) (a := a) (b := b)
    (fun e he => not_isDiag_of_mem_gridEdges (Finset.sdiff_subset he))
    hodd_E
    (fun v hv => Relation.ReflTransGen.trans (reachable_symm (hreach_center a ha_pos)) (hreach_center v hv))
  refine ⟨vs, ⟨(edgewise_iff_subset_gridEdges vs).mpr
    (fun e he => Finset.sdiff_subset (htrail.1 e he)), htrail.2⟩, ?_⟩
  rw [hlen, hcard_E]

theorem main_proof : ∀ n : ℕ, 2 < n → IsGreatest (lengths n) (answer n) := by
  intro n hn
  constructor
  · by_cases heven : Even n
    · rcases heven with ⟨k, rfl⟩
      have hk : 2 ≤ k := by omega
      have h2k : k + k = 2 * k := by omega
      rw [h2k]
      exact lower_bound_even hk
    · rcases Nat.not_even_iff_odd.mp heven with ⟨k, rfl⟩
      have hk : 1 ≤ k := by omega
      exact lower_bound_odd hk
  · intro m hm
    rcases hm with ⟨vs, hT, rfl⟩
    exact upper_bound_aux hn hT

end LowerBound

end OMA.A049486Proof

open OMA.A049486Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a049486.main :=
  main_proof
