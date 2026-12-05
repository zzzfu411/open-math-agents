import OMAStatements.S_mo_332554
import Mathlib

/-!
# Nonnegative optimal dual for metric minimum weight perfect matching (mo-332554)

We prove that for any finite vertex set `V` of even cardinality with a symmetric pseudometric
`w : V → V → ℝ`, the odd-cut dual LP for minimum-weight perfect matching admits an optimal
solution `y` that is nonnegative on all odd cuts (including trivial ones).

The proof has three self-contained steps:
1. Primal relaxation `P_+` on `[0, 1]^E` (requiring `x(δ(S)) ≥ 1` for all odd cuts `S`).
   Nonemptiness comes from pairing `V` into a perfect matching; compactness yields a
   lexicographic minimizer `x*` of `(w · x, ∑_e x_e)`.
2. Odd-cut uncrossing (submodularity and posimodularity) + Lovász splitting-off with the
   triangle inequality shows `x*(δ(v)) = 1` for every vertex `v`. Weak duality then bounds
   every dual-feasible `y'` (including negative trivial variables) by `w · x*`.
3. Closedness of finitely generated cones in finite-dimensional real vector spaces (via
   Carathéodory reduction to linearly independent subsets) + Mathlib's Farkas lemma
   (`ProperCone.hyperplane_separation_point`) yields a nonnegative dual `y` attaining `w · x*`.
-/

namespace MO332554

open Finset

section FinCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conical hull of a finite family of vectors `g : ι → E`. -/
def finConeSet (g : ι → E) : Set E :=
  {z | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • g i = z}

omit [Fintype ι] in
lemma exists_li_nonneg_comb (g : ι → E) (s : Finset ι) :
    ∀ (z : E), (∃ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) ∧ ∑ i ∈ s, c i • g i = z) →
      ∃ t : Finset ι, t ⊆ s ∧ LinearIndependent ℝ (fun i : t => g i) ∧
        ∃ c : t → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i : t, c i • g i = z := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    intro z ⟨c, hc, hsum⟩
    by_cases hli : LinearIndependent ℝ (fun i : s => g i)
    · refine ⟨s, Finset.Subset.rfl, hli, fun i => c i.1, fun i => hc i.1 i.2, ?_⟩
      calc ∑ i : s, c i.1 • g i.1
          = ∑ i ∈ s.attach, c i.1 • g i.1 := by rw [Finset.univ_eq_attach]
        _ = ∑ i ∈ s, c i • g i := Finset.sum_attach s (fun i => c i • g i)
        _ = z := hsum
    · by_cases hzero : ∃ i ∈ s, c i = 0
      · obtain ⟨i₀, hi₀, hci₀⟩ := hzero
        have hlt : (s.erase i₀).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hi₀
        have hsum' : ∑ i ∈ s.erase i₀, c i • g i = z := by
          rw [← hsum]
          have := Finset.add_sum_erase s (fun i => c i • g i) hi₀
          rw [hci₀, zero_smul, zero_add] at this
          exact this
        obtain ⟨t, hts, htli, c', hc', htsum⟩ :=
          ih (s.erase i₀).card hlt (s.erase i₀) rfl z
            ⟨c, fun i hi => hc i (Finset.mem_of_mem_erase hi), hsum'⟩
        exact ⟨t, hts.trans (Finset.erase_subset _ _), htli, c', hc', htsum⟩
      · push Not at hzero
        have hcpos : ∀ i ∈ s, 0 < c i := fun i hi => lt_of_le_of_ne (hc i hi) (Ne.symm (hzero i hi))
        rw [Fintype.not_linearIndependent_iff] at hli
        obtain ⟨d, hdsum, i₀, hdi₀⟩ := hli
        have hexpos : ∃ d' : s → ℝ, (∑ i : s, d' i • g i = 0) ∧ ∃ j : s, 0 < d' j := by
          rcases lt_or_gt_of_ne hdi₀ with hneg | hpos
          · refine ⟨-d, ?_, i₀, by simp [hneg]⟩
            calc ∑ i : s, (-d) i • g i
                = -(∑ i : s, d i • g i) := by
                    rw [← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun i _ => by simp [neg_smul]
              _ = 0 := by rw [hdsum, neg_zero]
          · exact ⟨d, hdsum, i₀, hpos⟩
        obtain ⟨d', hd'sum, j₀, hdj₀⟩ := hexpos
        let pos : Finset s := Finset.univ.filter (fun i : s => 0 < d' i)
        have hpos_ne : pos.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj₀⟩⟩
        obtain ⟨j, hj_mem, hj_min⟩ :=
          Finset.exists_min_image pos (fun i : s => c i.1 / d' i) hpos_ne
        have hdj_pos : 0 < d' j := (Finset.mem_filter.mp hj_mem).2
        let lam : ℝ := c j.1 / d' j
        have hlam_pos : 0 < lam := div_pos (hcpos j.1 j.2) hdj_pos
        let c1 : ι → ℝ := fun i => if h : i ∈ s then c i - lam * d' ⟨i, h⟩ else 0
        have hc1_nonneg : ∀ i ∈ s, 0 ≤ c1 i := by
          intro i hi
          simp only [c1, dif_pos hi]
          by_cases hdi : 0 < d' ⟨i, hi⟩
          · have hle := hj_min ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩)
            have : lam * d' ⟨i, hi⟩ ≤ c i := (le_div_iff₀ hdi).mp hle
            linarith
          · push Not at hdi
            have : lam * d' ⟨i, hi⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le hdi
            linarith [hc i hi]
        have hc1_j : c1 j.1 = 0 := by
          simp only [c1, dif_pos j.2, lam]
          rw [div_mul_cancel₀ _ hdj_pos.ne', sub_self]
        have hc1_sum : ∑ i ∈ s, c1 i • g i = z := by
          have h1 : ∑ i ∈ s, c1 i • g i =
              ∑ i : s, (c i.1 - lam * d' i) • g i.1 := by
            rw [← Finset.sum_attach s (fun i => c1 i • g i), Finset.univ_eq_attach]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [c1, i.2]
          rw [h1]
          simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hd'sum,
            smul_zero, sub_zero]
          calc ∑ i : s, c i.1 • g i.1
              = ∑ i ∈ s.attach, c i.1 • g i.1 := by rw [Finset.univ_eq_attach]
            _ = ∑ i ∈ s, c i • g i := Finset.sum_attach s (fun i => c i • g i)
            _ = z := hsum
        have hlt : (s.erase j.1).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem j.2
        have hsum' : ∑ i ∈ s.erase j.1, c1 i • g i = z := by
          rw [← hc1_sum]
          have := Finset.add_sum_erase s (fun i => c1 i • g i) j.2
          rw [hc1_j, zero_smul, zero_add] at this
          exact this
        obtain ⟨t, hts, htli, c', hc', htsum⟩ :=
          ih (s.erase j.1).card hlt (s.erase j.1) rfl z
            ⟨c1, fun i hi => hc1_nonneg i (Finset.mem_of_mem_erase hi), hsum'⟩
        exact ⟨t, hts.trans (Finset.erase_subset _ _), htli, c', hc', htsum⟩

omit [Fintype ι] [DecidableEq ι] in
lemma isClosed_li_cone (g : ι → E) (t : Finset ι)
    (hli : LinearIndependent ℝ (fun i : t => g i)) :
    IsClosed ((fun c : t → ℝ => ∑ i : t, c i • g i) '' {c : t → ℝ | ∀ i, 0 ≤ c i}) := by
  let L : (t → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ (fun i : t => g i)
  have hL_apply : ∀ c : t → ℝ, L c = ∑ i : t, c i • g i := fun c => by
    simp [L, Fintype.linearCombination_apply]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext i
    exact Fintype.linearIndependent_iff.mp hli c (by simpa [hL_apply] using hc) i
  let eL : (t → ℝ) ≃L[ℝ] LinearMap.range L :=
    (LinearEquiv.ofInjective L hinj).toContinuousLinearEquiv
  have hO_closed : IsClosed {c : t → ℝ | ∀ i, 0 ≤ c i} := by
    have : {c : t → ℝ | ∀ i, 0 ≤ c i} = ⋂ i : t, {c : t → ℝ | 0 ≤ c i} := by ext c; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have himg_range : IsClosed (eL '' {c : t → ℝ | ∀ i, 0 ≤ c i}) :=
    eL.toHomeomorph.isClosedMap _ hO_closed
  have hrange_closed : IsClosed (LinearMap.range L : Set E) :=
    Submodule.closed_of_finiteDimensional (LinearMap.range L)
  have himg_E : IsClosed ((Subtype.val : LinearMap.range L → E) ''
      (eL '' {c : t → ℝ | ∀ i, 0 ≤ c i})) :=
    hrange_closed.isClosedMap_subtype_val _ himg_range
  convert himg_E using 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, (hL_apply c).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, hL_apply c⟩

lemma isClosed_finConeSet (g : ι → E) : IsClosed (finConeSet g) := by
  classical
  let T : Finset (Finset ι) :=
    Finset.univ.filter (fun t : Finset ι => LinearIndependent ℝ (fun i : t => g i))
  have heq : finConeSet g =
      ⋃ t ∈ T, (fun c : t → ℝ => ∑ i : t, c i • g i) '' {c : t → ℝ | ∀ i, 0 ≤ c i} := by
    ext z
    simp only [finConeSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image,
      T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, hsum⟩
      obtain ⟨t, -, hli, c', hc', htsum⟩ :=
        exists_li_nonneg_comb g Finset.univ z ⟨c, fun i _ => hc i, hsum⟩
      exact ⟨t, hli, c', hc', htsum⟩
    · rintro ⟨t, _, c', hc', htsum⟩
      refine ⟨fun i => if h : i ∈ t then c' ⟨i, h⟩ else 0, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs with h
        · exact hc' ⟨i, h⟩
        · exact le_rfl
      · rw [← htsum]
        have h1 : ∑ i : ι, (if h : i ∈ t then c' ⟨i, h⟩ else 0) • g i =
            ∑ i ∈ t, (if h : i ∈ t then c' ⟨i, h⟩ else 0) • g i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ t) fun i _ hi => ?_
          simp [hi]
        rw [h1, ← Finset.sum_attach t, Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [i.2]
  rw [heq]
  exact T.finite_toSet.isClosed_biUnion fun t ht =>
    isClosed_li_cone g t (Finset.mem_filter.mp ht).2

/-- The finitely generated cone as a `ProperCone ℝ E`. -/
noncomputable def finProperCone (g : ι → E) : ProperCone ℝ E where
  carrier := finConeSet g
  smul_mem' := by
    rintro ⟨a, ha⟩ z ⟨c, hc, rfl⟩
    refine ⟨fun i => a * c i, fun i => mul_nonneg ha (hc i), ?_⟩
    change ∑ i, (a * c i) • g i = a • ∑ i, c i • g i
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
  add_mem' := by
    rintro z₁ z₂ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨fun i => c₁ i + c₂ i, fun i => add_nonneg (hc₁ i) (hc₂ i), ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => add_smul _ _ _
  isClosed' := isClosed_finConeSet g
  zero_mem' := ⟨0, fun _ => le_rfl, by simp⟩

end FinCone

section Matching

variable {V : Type} [Fintype V] [DecidableEq V]

open OMA.S_mo_332554

/-- Unordered edges of the complete graph on `V`, represented as 2-element finsets. -/
abbrev Edge (V : Type) [DecidableEq V] := {e : Finset V // e.card = 2}

/-- Construct an edge from two distinct vertices. -/
def mkEdge {a b : V} (hab : a ≠ b) : Edge V := ⟨{a, b}, Finset.card_pair hab⟩

lemma mkEdge_comm {a b : V} (hab : a ≠ b) : mkEdge hab = mkEdge hab.symm :=
  Subtype.ext (Finset.pair_comm a b)

/-- Edge weight induced by a symmetric function `w : V → V → ℝ` vanishing on the diagonal. -/
noncomputable def ew (w : V → V → ℝ) (e : Edge V) : ℝ :=
  (∑ a ∈ e.1, ∑ b ∈ e.1, w a b) / 2

lemma ew_mkEdge {w : V → V → ℝ} (hw0 : ∀ a, w a a = 0) (hwsym : ∀ a b, w a b = w b a)
    {a b : V} (hab : a ≠ b) : ew w (mkEdge hab) = w a b := by
  unfold ew mkEdge
  simp only [Finset.sum_pair hab, hw0, hwsym b a, zero_add, add_zero]
  ring

lemma w_nonneg {w : V → V → ℝ} (hw0 : ∀ a, w a a = 0) (hwsym : ∀ a b, w a b = w b a)
    (hwtri : ∀ a b c, w a c ≤ w a b + w b c) (a b : V) : 0 ≤ w a b := by
  have h := hwtri a b a
  rw [hw0, hwsym b a] at h
  linarith

lemma ew_nonneg {w : V → V → ℝ} (hw0 : ∀ a, w a a = 0) (hwsym : ∀ a b, w a b = w b a)
    (hwtri : ∀ a b c, w a c ≤ w a b + w b c) (e : Edge V) : 0 ≤ ew w e := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp e.2
  have hEq : e = mkEdge hab := Subtype.ext he
  rw [hEq, ew_mkEdge hw0 hwsym hab]
  exact w_nonneg hw0 hwsym hwtri a b

/-- An edge `e` crosses `S` iff exactly one of its endpoints lies in `S`. -/
def crosses (e : Edge V) (S : Finset V) : Prop := (e.1 ∩ S).card = 1

instance (e : Edge V) (S : Finset V) : Decidable (crosses e S) :=
  inferInstanceAs (Decidable ((e.1 ∩ S).card = 1))

lemma crosses_mkEdge {a b : V} (hab : a ≠ b) (S : Finset V) :
    crosses (mkEdge hab) S ↔ (a ∈ S ↔ b ∉ S) := by
  unfold crosses mkEdge
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · have : ({a, b} : Finset V) ∩ S = {a, b} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    rw [this, Finset.card_pair hab]; simp [ha, hb]
  · have : ({a, b} : Finset V) ∩ S = {a} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    rw [this]; simp [ha, hb]
  · have : ({a, b} : Finset V) ∩ S = {b} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    rw [this]; simp [ha, hb]
  · have : ({a, b} : Finset V) ∩ S = ∅ := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty]; aesop
    rw [this]; simp [ha, hb]

lemma crosses_compl (e : Edge V) (S : Finset V) :
    crosses e (Finset.univ \ S) ↔ crosses e S := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp e.2
  have hEq : e = mkEdge hab := Subtype.ext he
  rw [hEq, crosses_mkEdge, crosses_mkEdge]
  simp only [mem_sdiff, mem_univ, true_and]
  tauto

/-- Total `x`-weight of edges crossing `S`. -/
def cutVal (x : Edge V → ℝ) (S : Finset V) : ℝ :=
  ∑ e : Edge V, if crosses e S then x e else 0

lemma cutVal_compl (x : Edge V → ℝ) (S : Finset V) :
    cutVal x (Finset.univ \ S) = cutVal x S := by
  unfold cutVal
  refine Finset.sum_congr rfl fun e _ => by simp only [crosses_compl]

lemma cutVal_submodular {x : Edge V → ℝ} (hx : ∀ e, 0 ≤ x e) (S T : Finset V) :
    cutVal x (S ∩ T) + cutVal x (S ∪ T) ≤ cutVal x S + cutVal x T := by
  unfold cutVal
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp e.2
  have hEq : e = mkEdge hab := Subtype.ext he
  have hxe := hx e
  rw [hEq] at hxe ⊢
  simp only [crosses_mkEdge, mem_inter, mem_union]
  by_cases haS : a ∈ S <;> by_cases haT : a ∈ T <;>
    by_cases hbS : b ∈ S <;> by_cases hbT : b ∈ T <;>
    simp [haS, haT, hbS, hbT] <;> linarith

lemma cutVal_posimodular_edge {x : Edge V → ℝ} (hx : ∀ e, 0 ≤ x e) (S T : Finset V)
    {v a : V} (hvS : v ∉ S) (hvT : v ∉ T) (haS : a ∈ S) (haT : a ∈ T) (hva : v ≠ a) :
    cutVal x (S \ T) + cutVal x (T \ S) + 2 * x (mkEdge hva) ≤ cutVal x S + cutVal x T := by
  let e₀ : Edge V := mkEdge hva
  have hstep : ∀ e : Edge V,
      (if crosses e (S \ T) then x e else 0) + (if crosses e (T \ S) then x e else 0) +
        (if e = e₀ then 2 * x e else 0) ≤
      (if crosses e S then x e else 0) + (if crosses e T then x e else 0) := by
    intro e
    by_cases he0 : e = e₀
    · subst he0
      simp only [e₀, ↓reduceIte, crosses_mkEdge, mem_sdiff, hvS, hvT, haS, haT]
      simp
      linarith
    · simp only [he0, ↓reduceIte, add_zero]
      obtain ⟨u, w, huw, he⟩ := Finset.card_eq_two.mp e.2
      have hEq : e = mkEdge huw := Subtype.ext he
      have hxe := hx e
      rw [hEq] at hxe ⊢
      simp only [crosses_mkEdge, mem_sdiff]
      by_cases huS : u ∈ S <;> by_cases huT : u ∈ T <;>
        by_cases hwS : w ∈ S <;> by_cases hwT : w ∈ T <;>
        simp [huS, huT, hwS, hwT] <;> linarith
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hstep e
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
  exact hsum

/-- Weight on the edge `{v, u}`, or `0` if `v = u`. -/
def edgeInc (v u : V) (x : Edge V → ℝ) : ℝ :=
  if h : v ≠ u then x (mkEdge h) else 0

lemma edgeInc_self (v : V) (x : Edge V → ℝ) : edgeInc v v x = 0 := by
  simp [edgeInc]

lemma edgeInc_of_ne {v u : V} (h : v ≠ u) (x : Edge V → ℝ) : edgeInc v u x = x (mkEdge h) := by
  simp [edgeInc, h]

lemma cutVal_singleton (x : Edge V → ℝ) (v : V) :
    cutVal x {v} = ∑ u : V, edgeInc v u x := by
  unfold cutVal
  have hsum1 : ∑ e : Edge V, (if crosses e {v} then x e else 0) =
      ∑ e ∈ Finset.univ.filter (fun e : Edge V => crosses e {v}), x e := by
    rw [Finset.sum_filter]
  have hsum2 : ∑ u : V, edgeInc v u x = ∑ u ∈ Finset.univ.erase v, edgeInc v u x := by
    symm
    refine Finset.sum_subset (Finset.erase_subset v Finset.univ) fun u _ hu => ?_
    have : u = v := by simpa using hu
    subst this
    exact edgeInc_self u x
  rw [hsum1, hsum2]
  symm
  refine Finset.sum_bij (fun u hu => mkEdge (Finset.ne_of_mem_erase hu).symm) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [crosses_mkEdge]
    have huv : u ≠ v := Finset.ne_of_mem_erase hu
    simp [huv]
  · intro u₁ hu₁ u₂ hu₂ hEq
    have h1 : ({v, u₁} : Finset V) = {v, u₂} := congrArg Subtype.val hEq
    have hu₁v : u₁ ≠ v := Finset.ne_of_mem_erase hu₁
    have hmem : u₁ ∈ ({v, u₂} : Finset V) := by rw [← h1]; simp
    simp only [mem_insert, mem_singleton] at hmem
    exact hmem.resolve_left hu₁v
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨a, b, hab, hval⟩ := Finset.card_eq_two.mp e.2
    have hEq : e = mkEdge hab := Subtype.ext hval
    have hcr := he.2
    rw [hEq, crosses_mkEdge] at hcr
    simp only [mem_singleton] at hcr
    by_cases hav : a = v
    · subst hav
      refine ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩, ?_⟩
      exact hEq.symm
    · have hbv : b = v := by tauto
      subst hbv
      refine ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩, ?_⟩
      exact (mkEdge_comm hab).symm.trans hEq.symm
  · intro u hu
    exact edgeInc_of_ne (Finset.ne_of_mem_erase hu).symm x

lemma exists_perfect_matching_aux (A : Finset V) (hEven : Even A.card) :
    ∃ M : Finset (Edge V), (∀ e ∈ M, e.1 ⊆ A) ∧
      (∀ u ∈ A, ∃! e ∈ M, u ∈ e.1) := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hA : A = ∅
    · subst hA
      exact ⟨∅, by simp, by simp⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      have hcard_ge2 : 2 ≤ A.card := by
        obtain ⟨k, hk⟩ := hEven
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      have herase_ne : (A.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
        omega
      obtain ⟨b, hb⟩ := herase_ne
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      have hbA : b ∈ A := Finset.mem_of_mem_erase hb
      let A' := (A.erase a).erase b
      have hcard' : A'.card + 2 = A.card := by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
        omega
      have hEven' : Even A'.card := by
        obtain ⟨k, hk⟩ := hEven
        exact ⟨k - 1, by omega⟩
      have hlt : A'.card < n := by omega
      obtain ⟨M', hM'sub, hM'uniq⟩ := ih A'.card hlt A' hEven' rfl
      let e₀ : Edge V := mkEdge hab
      have he₀_not : e₀ ∉ M' := by
        intro hmem
        have haA' : a ∈ A' := hM'sub e₀ hmem (by simp [e₀, mkEdge])
        simp [A'] at haA'
      refine ⟨insert e₀ M', ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · intro x hx
          simp only [e₀, mkEdge, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · exact (hM'sub e he').trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      · intro u hu
        by_cases hua : u = a
        · subst hua
          refine ⟨e₀, ⟨Finset.mem_insert_self _ _, by simp [e₀, mkEdge]⟩, ?_⟩
          rintro e ⟨he, hue⟩
          rcases Finset.mem_insert.mp he with rfl | he'
          · rfl
          · exfalso
            have : u ∈ A' := hM'sub e he' hue
            simp [A'] at this
        · by_cases hub : u = b
          · subst hub
            refine ⟨e₀, ⟨Finset.mem_insert_self _ _, by simp [e₀, mkEdge]⟩, ?_⟩
            rintro e ⟨he, hue⟩
            rcases Finset.mem_insert.mp he with rfl | he'
            · rfl
            · exfalso
              have : u ∈ A' := hM'sub e he' hue
              simp [A'] at this
          · have huA' : u ∈ A' :=
              Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, hu⟩⟩
            obtain ⟨e, ⟨heM', hue⟩, huniq⟩ := hM'uniq u huA'
            refine ⟨e, ⟨Finset.mem_insert_of_mem heM', hue⟩, ?_⟩
            rintro e' ⟨he', hue'⟩
            rcases Finset.mem_insert.mp he' with rfl | he''
            · exfalso
              simp only [e₀, mkEdge, mem_insert, mem_singleton] at hue'
              exact hue'.elim hua hub
            · exact huniq e' ⟨he'', hue'⟩

/-- Primal feasible polytope `P_+ ∩ [0, 1]^E`. -/
def PrimalSet (V : Type) [Fintype V] [DecidableEq V] : Set (Edge V → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ e, x e ≤ 1) ∧ ∀ S : Finset V, S.card % 2 = 1 → 1 ≤ cutVal x S}

lemma primalSet_nonempty (hEven : Even (Fintype.card V)) : (PrimalSet V).Nonempty := by
  have hEven' : Even (Finset.univ : Finset V).card := by simpa using hEven
  obtain ⟨M, -, hMuniq⟩ := exists_perfect_matching_aux (Finset.univ : Finset V) hEven'
  let x₀ : Edge V → ℝ := fun e => if e ∈ M then 1 else 0
  refine ⟨x₀, fun e => ?_, fun e => ?_, fun S hSodd => ?_⟩
  · simp only [x₀]; split_ifs <;> norm_num
  · simp only [x₀]; split_ifs <;> norm_num
  · have hpart : S.card = ∑ e ∈ M, (e.1 ∩ S).card := by
      have hbi : S = M.biUnion (fun e => e.1 ∩ S) := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · intro hu
          obtain ⟨e, ⟨heM, hue⟩, -⟩ := hMuniq u (Finset.mem_univ u)
          exact ⟨e, heM, hue, hu⟩
        · rintro ⟨_, _, _, hu⟩; exact hu
      have hdisj : (M : Set (Edge V)).PairwiseDisjoint (fun e => e.1 ∩ S) := by
        intro e₁ he₁ e₂ he₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        obtain ⟨_, -, huniq⟩ := hMuniq u (Finset.mem_univ u)
        have h1 := huniq e₁ ⟨he₁, (Finset.mem_inter.mp hu₁).1⟩
        have h2 := huniq e₂ ⟨he₂, (Finset.mem_inter.mp hu₂).1⟩
        exact hne (h1.trans h2.symm)
      conv_lhs => rw [hbi]
      exact Finset.card_biUnion hdisj
    have hex : ∃ e ∈ M, crosses e S := by
      by_contra hno
      push Not at hno
      have hall_even : ∀ e ∈ M, (e.1 ∩ S).card % 2 = 0 := by
        intro e he
        have hle : (e.1 ∩ S).card ≤ 2 := by
          calc (e.1 ∩ S).card ≤ e.1.card := Finset.card_le_card Finset.inter_subset_left
            _ = 2 := e.2
        have hne1 : (e.1 ∩ S).card ≠ 1 := hno e he
        omega
      have hsum_even : (∑ e ∈ M, (e.1 ∩ S).card) % 2 = 0 := by
        rw [Finset.sum_nat_mod]
        have : ∑ e ∈ M, (e.1 ∩ S).card % 2 = 0 :=
          Finset.sum_eq_zero fun e he => hall_even e he
        simp [this]
      omega
    obtain ⟨e₀, he₀M, he₀cr⟩ := hex
    unfold cutVal
    have hle : (if crosses e₀ S then x₀ e₀ else 0) ≤
        ∑ e : Edge V, if crosses e S then x₀ e else 0 :=
      Finset.single_le_sum (f := fun e : Edge V => if crosses e S then x₀ e else 0)
        (fun e _ => by simp only [x₀]; split_ifs <;> norm_num)
        (Finset.mem_univ e₀)
    simpa [he₀cr, x₀, he₀M] using hle

lemma primalSet_isCompact : IsCompact (PrimalSet V) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Edge V => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : PrimalSet V ⊆ Set.pi Set.univ (fun _ : Edge V => Set.Icc (0 : ℝ) 1) := by
    intro x hx e _
    exact ⟨hx.1 e, hx.2.1 e⟩
  have hclosed : IsClosed (PrimalSet V) := by
    have heq : PrimalSet V =
        (⋂ e : Edge V, {x : Edge V → ℝ | 0 ≤ x e}) ∩
        (⋂ e : Edge V, {x : Edge V → ℝ | x e ≤ 1}) ∩
        (⋂ S : {S : Finset V // S.card % 2 = 1}, {x : Edge V → ℝ | 1 ≤ cutVal x S.1}) := by
      ext x
      simp [PrimalSet, Set.mem_iInter, and_assoc]
    rw [heq]
    refine ((isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
      (isClosed_iInter fun e => isClosed_le (continuous_apply e) continuous_const)).inter ?_
    refine isClosed_iInter fun S => isClosed_le continuous_const ?_
    unfold cutVal
    refine continuous_finsetSum _ fun e _ => ?_
    by_cases h : crosses e S.1 <;> simp [h, continuous_apply, continuous_const]
  exact hbox.of_isClosed_subset hclosed hsub

/-- Primal objective `w · x`. -/
noncomputable def objP (w : V → V → ℝ) (x : Edge V → ℝ) : ℝ :=
  ∑ e : Edge V, ew w e * x e

/-- Secondary objective `∑_e x_e` minimized lexicographically to force tight degrees. -/
def totalWeight (x : Edge V → ℝ) : ℝ :=
  ∑ e : Edge V, x e

lemma continuous_objP (w : V → V → ℝ) : Continuous (objP w) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)

lemma continuous_totalWeight : Continuous (totalWeight (V := V)) :=
  continuous_finsetSum _ fun e _ => continuous_apply e

/-- Capping any nonnegative `P_+`-feasible vector at `1` stays feasible without increasing `objP`. -/
lemma cap_primal {w : V → V → ℝ} (hw0 : ∀ a, w a a = 0) (hwsym : ∀ a b, w a b = w b a)
    (hwtri : ∀ a b c, w a c ≤ w a b + w b c)
    {x : Edge V → ℝ} (hx0 : ∀ e, 0 ≤ x e)
    (hcut : ∀ S : Finset V, S.card % 2 = 1 → 1 ≤ cutVal x S) :
    ∃ x' ∈ PrimalSet V, objP w x' ≤ objP w x := by
  let x' : Edge V → ℝ := fun e => min (x e) 1
  refine ⟨x', ⟨fun e => le_min (hx0 e) zero_le_one, fun e => min_le_right _ _, ?_⟩, ?_⟩
  · intro S hS
    by_cases hbig : ∃ e : Edge V, crosses e S ∧ 1 ≤ x e
    · obtain ⟨e₀, he₀cr, he₀ge⟩ := hbig
      unfold cutVal
      have hle : (if crosses e₀ S then x' e₀ else 0) ≤
          ∑ e : Edge V, if crosses e S then x' e else 0 :=
        Finset.single_le_sum (f := fun e : Edge V => if crosses e S then x' e else 0)
          (fun e _ => by
            split_ifs
            · exact le_min (hx0 e) zero_le_one
            · exact le_rfl) (Finset.mem_univ e₀)
      have hx'e₀ : x' e₀ = 1 := min_eq_right he₀ge
      simpa [he₀cr, hx'e₀] using hle
    · push Not at hbig
      have heq : cutVal x' S = cutVal x S := by
        unfold cutVal
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs with hcr
        · exact min_eq_left (hbig e hcr).le
        · rfl
      rw [heq]
      exact hcut S hS
  · unfold objP
    refine Finset.sum_le_sum fun e _ => ?_
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (ew_nonneg hw0 hwsym hwtri e)

/-- Core splitting-off step: a lexicographic minimizer `x*` of `(objP w, totalWeight)` on
`PrimalSet V` has degree `cutVal x* {v} = 1` at every vertex `v`. -/
lemma degree_eq_one_of_lex_min {w : V → V → ℝ} (hEven : Even (Fintype.card V))
    (hw0 : ∀ a, w a a = 0) (hwsym : ∀ a b, w a b = w b a)
    (hwtri : ∀ a b c, w a c ≤ w a b + w b c)
    {x : Edge V → ℝ} (hx : x ∈ PrimalSet V)
    (hminP : ∀ y ∈ PrimalSet V, objP w x ≤ objP w y)
    (hminW : ∀ y ∈ PrimalSet V, objP w y = objP w x → totalWeight x ≤ totalWeight y)
    (v : V) : cutVal x {v} = 1 := by
  have hge1 : 1 ≤ cutVal x {v} := hx.2.2 {v} (by simp)
  by_contra hne
  have hgt1 : 1 < cutVal x {v} := lt_of_le_of_ne hge1 (Ne.symm hne)
  let N : Finset V := Finset.univ.filter (fun u : V => 0 < edgeInc v u x)
  have hv_not_N : v ∉ N := by simp [N, edgeInc_self]
  have hdeg_eq_N : cutVal x {v} = ∑ u ∈ N, edgeInc v u x := by
    rw [cutVal_singleton]
    symm
    refine Finset.sum_subset (Finset.subset_univ N) fun u _ hu => ?_
    have hle0 : edgeInc v u x ≤ 0 := by simpa [N] using hu
    have hge0 : 0 ≤ edgeInc v u x := by
      unfold edgeInc; split_ifs with h
      · exact hx.1 _
      · exact le_rfl
    linarith
  have hN_card : 2 ≤ N.card := by
    by_contra hlt2
    have hle1 : N.card ≤ 1 := by omega
    have hsum_le : ∑ u ∈ N, edgeInc v u x ≤ (N.card : ℝ) := by
      have := Finset.sum_le_sum (s := N) (f := fun u => edgeInc v u x) (g := fun _ => (1 : ℝ))
        fun u _ => by
          unfold edgeInc; split_ifs with h
          · exact hx.2.1 _
          · exact zero_le_one
      simpa using this
    have hcard_r : (N.card : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  -- Find distinct `a, b ∈ N` not lying together in any tight odd cut avoiding `v`.
  let IsTight : Finset V → Prop := fun S => S.card % 2 = 1 ∧ v ∉ S ∧ cutVal x S = 1
  have hex_pair : ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ ∀ S : Finset V, IsTight S → ¬ (a ∈ S ∧ b ∈ S) := by
    by_cases hfree : ∃ a ∈ N, ∀ S : Finset V, IsTight S → a ∉ S
    · obtain ⟨a, haN, hafree⟩ := hfree
      have hne_er : (N.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem haN]
        omega
      obtain ⟨b, hb⟩ := hne_er
      refine ⟨a, haN, b, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm, ?_⟩
      intro S hS ⟨haS, _⟩
      exact hafree S hS haS
    · push Not at hfree
      have hN_ne : N.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haN⟩ := hN_ne
      obtain ⟨S_init, hS_init_tight, haS_init⟩ := hfree a haN
      let 𝒯 : Finset (Finset V) := Finset.univ.filter (fun S => IsTight S ∧ a ∈ S)
      have h𝒯_ne : 𝒯.Nonempty := ⟨S_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_init_tight, haS_init⟩⟩
      obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image 𝒯 Finset.card h𝒯_ne
      have hS₀_tight : IsTight S₀ := (Finset.mem_filter.mp hS₀_mem).2.1
      have haS₀ : a ∈ S₀ := (Finset.mem_filter.mp hS₀_mem).2.2
      have hnot_sub : ¬ (N ⊆ S₀) := by
        intro hsub
        have hle_cut : cutVal x {v} ≤ cutVal x S₀ := by
          unfold cutVal
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases hcrv : crosses e {v}
          · simp only [hcrv, ↓reduceIte]
            by_cases hxe : x e = 0
            · rw [hxe]; split_ifs <;> linarith [hx.1 e]
            · have hxepos : 0 < x e := lt_of_le_of_ne (hx.1 e) (Ne.symm hxe)
              obtain ⟨u₁, u₂, hu12, hval⟩ := Finset.card_eq_two.mp e.2
              have hEq : e = mkEdge hu12 := Subtype.ext hval
              rw [hEq, crosses_mkEdge] at hcrv
              simp only [mem_singleton] at hcrv
              have hcrS₀ : crosses e S₀ := by
                rw [hEq, crosses_mkEdge]
                by_cases h1 : u₁ = v
                · subst h1
                  have hu2N : u₂ ∈ N := by
                    rw [Finset.mem_filter]
                    refine ⟨Finset.mem_univ _, ?_⟩
                    rw [edgeInc_of_ne hu12]
                    rwa [← hEq]
                  have hu2S₀ : u₂ ∈ S₀ := hsub hu2N
                  simp [hS₀_tight.2.1, hu2S₀]
                · have h2 : u₂ = v := by tauto
                  subst h2
                  have hu1N : u₁ ∈ N := by
                    rw [Finset.mem_filter]
                    refine ⟨Finset.mem_univ _, ?_⟩
                    rw [edgeInc_of_ne hu12.symm, ← mkEdge_comm hu12]
                    rwa [← hEq]
                  have hu1S₀ : u₁ ∈ S₀ := hsub hu1N
                  simp [hS₀_tight.2.1, hu1S₀]
              simp [hcrS₀]
          · simp only [hcrv, ↓reduceIte]
            split_ifs
            · exact hx.1 e
            · exact le_rfl
        linarith [hS₀_tight.2.2]
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨b, hbN, hb_not_S₀⟩ := hnot_sub
      have hab : a ≠ b := fun h => hb_not_S₀ (h ▸ haS₀)
      refine ⟨a, haN, b, hbN, hab, ?_⟩
      intro T hT ⟨haT, hbT⟩
      by_cases hinter_odd : (S₀ ∩ T).card % 2 = 1
      · have hunion_odd : (S₀ ∪ T).card % 2 = 1 := by
          have hcu := Finset.card_union_add_card_inter S₀ T
          have h1 := hS₀_tight.1
          have h2 := hT.1
          omega
        have hv_union : v ∉ S₀ ∪ T := by
          simp [Finset.mem_union, hS₀_tight.2.1, hT.2.1]
        have hsubmod := cutVal_submodular hx.1 S₀ T
        have hge_inter : 1 ≤ cutVal x (S₀ ∩ T) := hx.2.2 (S₀ ∩ T) hinter_odd
        have hge_union : 1 ≤ cutVal x (S₀ ∪ T) := hx.2.2 (S₀ ∪ T) hunion_odd
        have hunion_eq1 : cutVal x (S₀ ∪ T) = 1 := by linarith [hS₀_tight.2.2, hT.2.2]
        have hunion_mem : S₀ ∪ T ∈ 𝒯 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hunion_odd, hv_union, hunion_eq1⟩,
            Finset.mem_union_left T haS₀⟩
        have hle_max := hS₀_max (S₀ ∪ T) hunion_mem
        have hss : S₀ ⊂ S₀ ∪ T := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_left, fun h => hb_not_S₀ (h.symm ▸ Finset.mem_union_right S₀ hbT)⟩
        have hlt_card : S₀.card < (S₀ ∪ T).card := Finset.card_lt_card hss
        omega
      · have hinter_even : (S₀ ∩ T).card % 2 = 0 := by omega
        have hst_odd : (S₀ \ T).card % 2 = 1 := by
          have h1 := Finset.card_sdiff_add_card_inter S₀ T
          have h2 := hS₀_tight.1
          omega
        have hts_odd : (T \ S₀).card % 2 = 1 := by
          have h1 := Finset.card_sdiff_add_card_inter T S₀
          have h2 := hT.1
          rw [Finset.inter_comm] at h1
          omega
        have hva : v ≠ a := fun h => hv_not_N (h ▸ haN)
        have hpos := cutVal_posimodular_edge hx.1 S₀ T hS₀_tight.2.1 hT.2.1 haS₀ haT hva
        have hge_st : 1 ≤ cutVal x (S₀ \ T) := hx.2.2 (S₀ \ T) hst_odd
        have hge_ts : 1 ≤ cutVal x (T \ S₀) := hx.2.2 (T \ S₀) hts_odd
        have hxa_pos : 0 < x (mkEdge hva) := by
          have := (Finset.mem_filter.mp haN).2
          rwa [edgeInc_of_ne hva] at this
        linarith [hS₀_tight.2.2, hT.2.2]
  obtain ⟨a, haN, b, hbN, hab, hno_tight⟩ := hex_pair
  have hva : v ≠ a := fun h => hv_not_N (h ▸ haN)
  have hvb : v ≠ b := fun h => hv_not_N (h ▸ hbN)
  let eva : Edge V := mkEdge hva
  let evb : Edge V := mkEdge hvb
  let eab : Edge V := mkEdge hab
  have hne_va_vb : eva ≠ evb := by
    intro h
    have h1 : ({v, a} : Finset V) = {v, b} := congrArg Subtype.val h
    have hmem : a ∈ ({v, b} : Finset V) := by rw [← h1]; simp
    simp only [mem_insert, mem_singleton] at hmem
    exact hmem.elim hva.symm hab
  have hne_va_ab : eva ≠ eab := by
    intro h
    have h1 : ({v, a} : Finset V) = {a, b} := congrArg Subtype.val h
    have hmem : v ∈ ({a, b} : Finset V) := by rw [← h1]; simp
    simp only [mem_insert, mem_singleton] at hmem
    exact hmem.elim hva hvb
  have hne_vb_ab : evb ≠ eab := by
    intro h
    have h1 : ({v, b} : Finset V) = {a, b} := congrArg Subtype.val h
    have hmem : v ∈ ({a, b} : Finset V) := by rw [← h1]; simp
    simp only [mem_insert, mem_singleton] at hmem
    exact hmem.elim hva hvb
  have hxva_pos : 0 < x eva := by
    have := (Finset.mem_filter.mp haN).2
    rwa [edgeInc_of_ne hva] at this
  have hxvb_pos : 0 < x evb := by
    have := (Finset.mem_filter.mp hbN).2
    rwa [edgeInc_of_ne hvb] at this
  -- Positive slack over all odd cuts avoiding `v` that contain both `a` and `b`.
  let BadCuts : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V => S.card % 2 = 1 ∧ v ∉ S ∧ a ∈ S ∧ b ∈ S)
  have hslack_exists : ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ BadCuts, 2 * δ ≤ cutVal x S - 1 := by
    by_cases hneB : BadCuts.Nonempty
    · obtain ⟨S₁, hS₁mem, hS₁min⟩ :=
        Finset.exists_min_image BadCuts (fun S => (cutVal x S - 1) / 2) hneB
      have hS₁prop := (Finset.mem_filter.mp hS₁mem).2
      have hge := hx.2.2 S₁ hS₁prop.1
      have hne1 : cutVal x S₁ ≠ 1 := fun heq =>
        hno_tight S₁ ⟨hS₁prop.1, hS₁prop.2.1, heq⟩ ⟨hS₁prop.2.2.1, hS₁prop.2.2.2⟩
      refine ⟨(cutVal x S₁ - 1) / 2, by linarith [lt_of_le_of_ne hge (Ne.symm hne1)], ?_⟩
      intro S hS
      have := hS₁min S hS
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hneB
      exact ⟨1, zero_lt_one, by simp [hneB]⟩
  obtain ⟨δ, hδpos, hδ⟩ := hslack_exists
  -- Helper: reducing any odd cut `S` to an odd cut avoiding `v`.
  have hcut_wlog : ∀ (x' : Edge V → ℝ),
      (∀ S : Finset V, S.card % 2 = 1 → v ∉ S → 1 ≤ cutVal x' S) →
      (∀ S : Finset V, S.card % 2 = 1 → 1 ≤ cutVal x' S) := by
    intro x' havoid S hSodd
    by_cases hvS : v ∈ S
    · rw [← cutVal_compl x' S]
      apply havoid
      · have hcomp : (Finset.univ \ S).card = Fintype.card V - S.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        obtain ⟨k, hk⟩ := hEven
        have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
        omega
      · simp [hvS]
    · exact havoid S hSodd hvS
  by_cases hxab_lt : x eab < 1
  · -- Case A: split off `ε` from `eva, evb` into `eab`.
    let ε : ℝ := min (min (x eva) (x evb)) (min (1 - x eab) δ)
    have hεpos : 0 < ε := by
      simp only [ε, lt_min_iff]
      exact ⟨⟨hxva_pos, hxvb_pos⟩, ⟨by linarith, hδpos⟩⟩
    have hε_va : ε ≤ x eva := (min_le_left _ _).trans (min_le_left _ _)
    have hε_vb : ε ≤ x evb := (min_le_left _ _).trans (min_le_right _ _)
    have hε_ab : ε ≤ 1 - x eab := (min_le_right _ _).trans (min_le_left _ _)
    have hε_δ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
    let x' : Edge V → ℝ := fun e =>
      if e = eva then x e - ε else if e = evb then x e - ε else if e = eab then x e + ε else x e
    have hx'_mem : x' ∈ PrimalSet V := by
      refine ⟨fun e => ?_, fun e => ?_, hcut_wlog x' fun S hSodd hvS => ?_⟩
      · simp only [x']; split_ifs with h1 h2 h3
        · subst h1; linarith
        · subst h2; linarith
        · subst h3; linarith [hx.1 eab]
        · exact hx.1 e
      · simp only [x']; split_ifs with h1 h2 h3
        · subst h1; linarith [hx.2.1 eva]
        · subst h2; linarith [hx.2.1 evb]
        · subst h3; linarith
        · exact hx.2.1 e
      · have hdiff : cutVal x' S - cutVal x S =
            (if crosses eva S then -ε else 0) +
            (if crosses evb S then -ε else 0) +
            (if crosses eab S then ε else 0) := by
          unfold cutVal
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ e : Edge V,
              (if crosses e S then x' e else 0) - (if crosses e S then x e else 0) =
              (if e = eva then (if crosses eva S then -ε else 0) else 0) +
              (if e = evb then (if crosses evb S then -ε else 0) else 0) +
              (if e = eab then (if crosses eab S then ε else 0) else 0) := by
            intro e
            by_cases h1 : e = eva
            · subst h1; simp [x', hne_va_vb, hne_va_ab]; split_ifs <;> ring
            · by_cases h2 : e = evb
              · subst h2; simp [x', h1, hne_vb_ab]; split_ifs <;> ring
              · by_cases h3 : e = eab
                · subst h3; simp [x', h1, h2]; split_ifs <;> ring
                · simp [x', h1, h2, h3]
          simp_rw [hterm]
          simp [Finset.sum_add_distrib]
        simp only [eva, evb, eab, crosses_mkEdge] at hdiff
        by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
        · simp [hvS, haS, hbS] at hdiff
          have hSbad : S ∈ BadCuts :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSodd, hvS, haS, hbS⟩
          have := hδ S hSbad
          linarith
        · simp [hvS, haS, hbS] at hdiff
          linarith [hx.2.2 S hSodd]
        · simp [hvS, haS, hbS] at hdiff
          linarith [hx.2.2 S hSodd]
        · simp [hvS, haS, hbS] at hdiff
          linarith [hx.2.2 S hSodd]
    have hobj_diff : objP w x' - objP w x = ε * (ew w eab - ew w eva - ew w evb) := by
      unfold objP
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ e : Edge V,
          ew w e * x' e - ew w e * x e =
          (if e = eva then -ε * ew w eva else 0) +
          (if e = evb then -ε * ew w evb else 0) +
          (if e = eab then ε * ew w eab else 0) := by
        intro e
        by_cases h1 : e = eva
        · subst h1; simp [x', hne_va_vb, hne_va_ab]; ring
        · by_cases h2 : e = evb
          · subst h2; simp [x', h1, hne_vb_ab]; ring
          · by_cases h3 : e = eab
            · subst h3; simp [x', h1, h2]; ring
            · simp [x', h1, h2, h3]
      simp_rw [hterm]
      simp [Finset.sum_add_distrib]
      ring
    have htri_e : ew w eab ≤ ew w eva + ew w evb := by
      rw [ew_mkEdge hw0 hwsym hab, ew_mkEdge hw0 hwsym hva, ew_mkEdge hw0 hwsym hvb, hwsym v a]
      exact hwtri a v b
    have hobj_le : objP w x' ≤ objP w x := by
      have : ε * (ew w eab - ew w eva - ew w evb) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hεpos.le (by linarith)
      linarith
    have hobj_eq : objP w x' = objP w x := le_antisymm hobj_le (hminP x' hx'_mem)
    have hW_diff : totalWeight x' - totalWeight x = -ε := by
      unfold totalWeight
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ e : Edge V, x' e - x e =
          (if e = eva then -ε else 0) + (if e = evb then -ε else 0) +
          (if e = eab then ε else 0) := by
        intro e
        by_cases h1 : e = eva
        · subst h1; simp [x', hne_va_vb, hne_va_ab]
        · by_cases h2 : e = evb
          · subst h2; simp [x', h1, hne_vb_ab]
          · by_cases h3 : e = eab
            · subst h3; simp [x', h1, h2]
            · simp [x', h1, h2, h3]
      simp_rw [hterm]
      simp [Finset.sum_add_distrib]
    linarith [hminW x' hx'_mem hobj_eq]
  · -- Case B: `x eab = 1`, just decrease `eva` and `evb` by `ε`.
    have hxab_eq1 : x eab = 1 := le_antisymm (hx.2.1 eab) (not_lt.mp hxab_lt)
    let ε : ℝ := min (min (x eva) (x evb)) δ
    have hεpos : 0 < ε := by
      simp only [ε, lt_min_iff]
      exact ⟨⟨hxva_pos, hxvb_pos⟩, hδpos⟩
    have hε_va : ε ≤ x eva := (min_le_left _ _).trans (min_le_left _ _)
    have hε_vb : ε ≤ x evb := (min_le_left _ _).trans (min_le_right _ _)
    have hε_δ : ε ≤ δ := min_le_right _ _
    let x' : Edge V → ℝ := fun e =>
      if e = eva then x e - ε else if e = evb then x e - ε else x e
    have hx'_mem : x' ∈ PrimalSet V := by
      refine ⟨fun e => ?_, fun e => ?_, hcut_wlog x' fun S hSodd hvS => ?_⟩
      · simp only [x']; split_ifs with h1 h2
        · subst h1; linarith
        · subst h2; linarith
        · exact hx.1 e
      · simp only [x']; split_ifs with h1 h2
        · subst h1; linarith [hx.2.1 eva]
        · subst h2; linarith [hx.2.1 evb]
        · exact hx.2.1 e
      · have hdiff : cutVal x' S - cutVal x S =
            (if crosses eva S then -ε else 0) + (if crosses evb S then -ε else 0) := by
          unfold cutVal
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ e : Edge V,
              (if crosses e S then x' e else 0) - (if crosses e S then x e else 0) =
              (if e = eva then (if crosses eva S then -ε else 0) else 0) +
              (if e = evb then (if crosses evb S then -ε else 0) else 0) := by
            intro e
            by_cases h1 : e = eva
            · subst h1; simp [x', hne_va_vb]; split_ifs <;> ring
            · by_cases h2 : e = evb
              · subst h2; simp [x', h1]; split_ifs <;> ring
              · simp [x', h1, h2]
          simp_rw [hterm]
          simp [Finset.sum_add_distrib]
        by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
        · simp only [eva, evb, crosses_mkEdge] at hdiff
          simp [hvS, haS, hbS] at hdiff
          have hSbad : S ∈ BadCuts :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSodd, hvS, haS, hbS⟩
          have := hδ S hSbad
          linarith
        · have hcr_ab : crosses eab S := (crosses_mkEdge hab S).mpr (by simp [haS, hbS])
          have hx'ab : x' eab = 1 := by simp [x', hne_va_ab.symm, hne_vb_ab.symm, hxab_eq1]
          unfold cutVal
          have hle : (if crosses eab S then x' eab else 0) ≤
              ∑ e : Edge V, if crosses e S then x' e else 0 :=
            Finset.single_le_sum (f := fun e : Edge V => if crosses e S then x' e else 0)
              (fun e _ => by
                split_ifs
                · simp only [x']; split_ifs with h1 h2
                  · subst h1; linarith
                  · subst h2; linarith
                  · exact hx.1 e
                · exact le_rfl) (Finset.mem_univ eab)
          simpa [hcr_ab, hx'ab] using hle
        · have hcr_ab : crosses eab S := (crosses_mkEdge hab S).mpr (by simp [haS, hbS])
          have hx'ab : x' eab = 1 := by simp [x', hne_va_ab.symm, hne_vb_ab.symm, hxab_eq1]
          unfold cutVal
          have hle : (if crosses eab S then x' eab else 0) ≤
              ∑ e : Edge V, if crosses e S then x' e else 0 :=
            Finset.single_le_sum (f := fun e : Edge V => if crosses e S then x' e else 0)
              (fun e _ => by
                split_ifs
                · simp only [x']; split_ifs with h1 h2
                  · subst h1; linarith
                  · subst h2; linarith
                  · exact hx.1 e
                · exact le_rfl) (Finset.mem_univ eab)
          simpa [hcr_ab, hx'ab] using hle
        · simp only [eva, evb, crosses_mkEdge] at hdiff
          simp [hvS, haS, hbS] at hdiff
          linarith [hx.2.2 S hSodd]
    have hobj_diff : objP w x' - objP w x = -ε * (ew w eva + ew w evb) := by
      unfold objP
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ e : Edge V,
          ew w e * x' e - ew w e * x e =
          (if e = eva then -ε * ew w eva else 0) + (if e = evb then -ε * ew w evb else 0) := by
        intro e
        by_cases h1 : e = eva
        · subst h1; simp [x', hne_va_vb]; ring
        · by_cases h2 : e = evb
          · subst h2; simp [x', h1]; ring
          · simp [x', h1, h2]
      simp_rw [hterm]
      simp [Finset.sum_add_distrib]
      ring
    have hobj_le : objP w x' ≤ objP w x := by
      have h1 := ew_nonneg hw0 hwsym hwtri eva
      have h2 := ew_nonneg hw0 hwsym hwtri evb
      nlinarith
    have hobj_eq : objP w x' = objP w x := le_antisymm hobj_le (hminP x' hx'_mem)
    have hW_diff : totalWeight x' - totalWeight x = -2 * ε := by
      unfold totalWeight
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ e : Edge V, x' e - x e =
          (if e = eva then -ε else 0) + (if e = evb then -ε else 0) := by
        intro e
        by_cases h1 : e = eva
        · subst h1; simp [x', hne_va_vb]
        · by_cases h2 : e = evb
          · subst h2; simp [x', h1]
          · simp [x', h1, h2]
      simp_rw [hterm]
      simp [Finset.sum_add_distrib]
      ring
    linarith [hminW x' hx'_mem hobj_eq]

/-- Weak duality: any feasible dual `y'` (possibly negative on trivial cuts) has objective at most
`objP w x` for any `x ∈ PrimalSet V` with unit degree at every vertex. -/
lemma weak_duality {v₀ : V} {w : V → V → ℝ}
    (hw0 : ∀ a, w a a = 0) (hwsym : ∀ a b, w a b = w b a)
    {x : Edge V → ℝ} (hx : x ∈ PrimalSet V) (hdeg : ∀ v : V, cutVal x {v} = 1)
    {y' : Finset V → ℝ} (hy' : Feasible v₀ w y') :
    obj v₀ y' ≤ objP w x := by
  let Cuts := Finset.univ.filter (fun S : Finset V => IsCut v₀ S)
  have h1 : obj v₀ y' ≤ ∑ S ∈ Cuts, y' S * cutVal x S := by
    unfold obj
    refine Finset.sum_le_sum fun S hS => ?_
    have hScut : IsCut v₀ S := (Finset.mem_filter.mp hS).2
    by_cases htriv : IsTrivial S
    · have hcut1 : cutVal x S = 1 := by
        rcases htriv with hcard1 | hcardn
        · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard1
          exact hdeg u
        · have hcompl : Finset.univ \ S = {v₀} := by
            have hv0_mem : v₀ ∈ Finset.univ \ S :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hScut.2⟩
            have hcard_c : (Finset.univ \ S).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
              omega
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_c
            have : v₀ = u := by
              rw [hu, Finset.mem_singleton] at hv0_mem
              exact hv0_mem
            rw [hu, ← this]
          rw [← cutVal_compl x S, hcompl]
          exact hdeg v₀
      rw [hcut1, mul_one]
    · have hyS : 0 ≤ y' S := hy'.1 S hScut htriv
      have hcut_ge1 : 1 ≤ cutVal x S := hx.2.2 S hScut.1
      nlinarith
  have h2 : ∑ S ∈ Cuts, y' S * cutVal x S =
      ∑ e : Edge V, x e * ∑ S ∈ Cuts.filter (fun S => crosses e S), y' S := by
    calc ∑ S ∈ Cuts, y' S * cutVal x S
        = ∑ S ∈ Cuts, ∑ e : Edge V, if crosses e S then y' S * x e else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            unfold cutVal
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      _ = ∑ e : Edge V, ∑ S ∈ Cuts, if crosses e S then y' S * x e else 0 :=
            Finset.sum_comm
      _ = ∑ e : Edge V, x e * ∑ S ∈ Cuts.filter (fun S => crosses e S), y' S := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_filter (s := Cuts) (p := fun S => crosses e S), Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  have h3 : ∑ e : Edge V, x e * ∑ S ∈ Cuts.filter (fun S => crosses e S), y' S ≤ objP w x := by
    unfold objP
    refine Finset.sum_le_sum fun e _ => ?_
    obtain ⟨a, b, hab, hval⟩ := Finset.card_eq_two.mp e.2
    have hEq : e = mkEdge hab := Subtype.ext hval
    have hfilter_eq : Cuts.filter (fun S => crosses e S) =
        Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)) := by
      ext S
      simp only [Cuts, Finset.mem_filter, Finset.mem_univ, true_and, hEq, crosses_mkEdge]
    have hdual_e : ∑ S ∈ Cuts.filter (fun S => crosses e S), y' S ≤ ew w e := by
      rw [hfilter_eq, hEq, ew_mkEdge hw0 hwsym hab]
      exact hy'.2 a b hab
    have hxe : 0 ≤ x e := hx.1 e
    nlinarith
  linarith

/-- Strong duality via Farkas' lemma (`ProperCone.hyperplane_separation_point`): there exists a
nonnegative dual `y` feasible for `w` with `obj v₀ y ≥ opt`. -/
lemma exists_nonneg_dual {v₀ : V} {w : V → V → ℝ} (hEven : Even (Fintype.card V))
    (hw0 : ∀ a, w a a = 0) (hwsym : ∀ a b, w a b = w b a)
    (hwtri : ∀ a b c, w a c ≤ w a b + w b c)
    {opt : ℝ} (hopt : ∀ x ∈ PrimalSet V, opt ≤ objP w x) :
    ∃ y : Finset V → ℝ, Feasible v₀ w y ∧ (∀ S : Finset V, IsCut v₀ S → 0 ≤ y S) ∧
      opt ≤ obj v₀ y := by
  let CutType := {S : Finset V // IsCut v₀ S}
  let ι := CutType ⊕ Edge V ⊕ Unit
  let g : ι → (Edge V → ℝ) × ℝ := fun i =>
    match i with
    | Sum.inl S => (fun e => if crosses e S.1 then 1 else 0, 1)
    | Sum.inr (Sum.inl e₀) => (Pi.single e₀ 1, 0)
    | Sum.inr (Sum.inr ()) => (0, -1)
  let C : ProperCone ℝ ((Edge V → ℝ) × ℝ) := finProperCone g
  have hmem : (ew w, opt) ∈ C := by
    by_contra hnot
    obtain ⟨f, hfC, hf_neg⟩ := C.hyperplane_separation_point hnot
    let x : Edge V → ℝ := fun e => f (Pi.single e 1, 0)
    let α : ℝ := f (0, 1)
    have hf_eval : ∀ (u : Edge V → ℝ) (r : ℝ),
        f (u, r) = (∑ e : Edge V, u e * x e) + r * α := by
      intro u r
      have hdecomp : (u, r) =
          (∑ e : Edge V, u e • ((Pi.single e (1 : ℝ) : Edge V → ℝ), (0 : ℝ))) +
          r • ((0 : Edge V → ℝ), (1 : ℝ)) := by
        apply Prod.ext
        · ext e
          simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul, x, α]
    have hx_nonneg : ∀ e : Edge V, 0 ≤ x e := by
      intro e
      have hge : g (Sum.inr (Sum.inl e)) ∈ C :=
        ⟨Pi.single (Sum.inr (Sum.inl e)) 1, fun j => by simp [Pi.single_apply]; split_ifs <;> norm_num,
          by simp [Pi.single_apply]⟩
      simpa [g, x] using hfC _ hge
    have hα_nonpos : α ≤ 0 := by
      have hge : g (Sum.inr (Sum.inr ())) ∈ C :=
        ⟨Pi.single (Sum.inr (Sum.inr ())) 1, fun j => by simp [Pi.single_apply]; split_ifs <;> norm_num,
          by simp [Pi.single_apply]⟩
      have h1 := hfC _ hge
      have h2 : f (g (Sum.inr (Sum.inr ()))) = -α := by
        have := hf_eval 0 (-1)
        simpa [g] using this
      linarith
    have hf_target : (∑ e : Edge V, ew w e * x e) + opt * α < 0 := by
      rwa [← hf_eval]
    have hα_neg : α < 0 := by
      rcases lt_or_eq_of_le hα_nonpos with hlt | heq
      · exact hlt
      · exfalso
        rw [heq, mul_zero, add_zero] at hf_target
        have hsum_nonneg : 0 ≤ ∑ e : Edge V, ew w e * x e :=
          Finset.sum_nonneg fun e _ => mul_nonneg (ew_nonneg hw0 hwsym hwtri e) (hx_nonneg e)
        linarith
    have hnegα_pos : 0 < -α := by linarith
    let x' : Edge V → ℝ := fun e => x e / (-α)
    have hx'_nonneg : ∀ e : Edge V, 0 ≤ x' e := fun e => div_nonneg (hx_nonneg e) hnegα_pos.le
    have hx'_cut_v0 : ∀ S : Finset V, IsCut v₀ S → 1 ≤ cutVal x' S := by
      intro S hS
      have hge : g (Sum.inl ⟨S, hS⟩) ∈ C :=
        ⟨Pi.single (Sum.inl ⟨S, hS⟩) 1, fun j => by simp [Pi.single_apply]; split_ifs <;> norm_num,
          by simp [Pi.single_apply]⟩
      have h1 := hfC _ hge
      rw [show g (Sum.inl ⟨S, hS⟩) = (fun e => if crosses e S then 1 else 0, 1) from rfl,
        hf_eval] at h1
      have hsum_eq : (∑ e : Edge V, (if crosses e S then (1 : ℝ) else 0) * x e) = cutVal x S := by
        unfold cutVal
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      rw [hsum_eq, one_mul] at h1
      have hscale : cutVal x' S = cutVal x S / (-α) := by
        unfold cutVal x'
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      rw [hscale, le_div_iff₀ hnegα_pos]
      linarith
    have hx'_cut : ∀ S : Finset V, S.card % 2 = 1 → 1 ≤ cutVal x' S := by
      intro S hSodd
      by_cases hv0S : v₀ ∈ S
      · rw [← cutVal_compl x' S]
        apply hx'_cut_v0
        refine ⟨?_, by simp [hv0S]⟩
        have hcomp : (Finset.univ \ S).card = Fintype.card V - S.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        obtain ⟨k, hk⟩ := hEven
        have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
        omega
      · exact hx'_cut_v0 S ⟨hSodd, hv0S⟩
    obtain ⟨x'', hx''_mem, hx''_le⟩ := cap_primal hw0 hwsym hwtri hx'_nonneg hx'_cut
    have hopt_le : opt ≤ objP w x' := (hopt x'' hx''_mem).trans hx''_le
    have hobj_x' : objP w x' = (∑ e : Edge V, ew w e * x e) / (-α) := by
      unfold objP x'
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hobj_x', le_div_iff₀ hnegα_pos] at hopt_le
    linarith
  obtain ⟨c, hc_nonneg, hc_sum⟩ := hmem
  let y : Finset V → ℝ := fun S => if h : IsCut v₀ S then c (Sum.inl ⟨S, h⟩) else 0
  have hy_nonneg : ∀ S : Finset V, IsCut v₀ S → 0 ≤ y S := by
    intro S hS
    simp only [y, dif_pos hS]
    exact hc_nonneg _
  have hsum_split :
      (∑ S : CutType, c (Sum.inl S) • g (Sum.inl S)) +
      (∑ e : Edge V, c (Sum.inr (Sum.inl e)) • g (Sum.inr (Sum.inl e))) +
      c (Sum.inr (Sum.inr ())) • g (Sum.inr (Sum.inr ())) = (ew w, opt) := by
    rw [← hc_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, PUnit.default_eq_unit, add_assoc]
  have hy_obj : opt ≤ obj v₀ y := by
    have h2 : (∑ S : CutType, c (Sum.inl S)) - c (Sum.inr (Sum.inr ())) = opt := by
      have hraw := congrArg Prod.snd hsum_split
      dsimp only [g] at hraw
      simp [Prod.snd_sum] at hraw
      linarith
    have hsum_cuts : ∑ S : CutType, c (Sum.inl S) = obj v₀ y := by
      unfold obj
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun S : Finset V => IsCut v₀ S))]
      refine Finset.sum_bij (fun (S : CutType) _ => ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro S₁ _ S₂ _ hEq
        exact Subtype.ext (congrArg (fun x : {S : Finset V // S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S)} => x.1) hEq)
      · intro S _
        refine ⟨⟨S.1, (Finset.mem_filter.mp S.2).2⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro S _
        simp [y, S.2]
    have hc_u : 0 ≤ c (Sum.inr (Sum.inr ())) := hc_nonneg _
    linarith
  have hy_feas : Feasible v₀ w y := by
    refine ⟨fun S hS _ => hy_nonneg S hS, fun a b hab => ?_⟩
    let e₀ : Edge V := mkEdge hab
    have h1 : (∑ S : CutType, if crosses e₀ S.1 then c (Sum.inl S) else 0) +
        c (Sum.inr (Sum.inl e₀)) = ew w e₀ := by
      have hraw := congrFun (congrArg Prod.fst hsum_split) e₀
      dsimp only [g] at hraw
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply] at hraw
      linarith
    have hcut_sum :
        (∑ S : CutType, if crosses e₀ S.1 then c (Sum.inl S) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)), y S := by
      rw [← Finset.sum_filter (p := fun S : CutType => crosses e₀ S.1)]
      symm
      refine Finset.sum_bij (fun S hS => ⟨S, (Finset.mem_filter.mp hS).2.1⟩) ?_ ?_ ?_ ?_
      · intro S hS
        have hprop := (Finset.mem_filter.mp hS).2
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (crosses_mkEdge hab S).mpr hprop.2⟩
      · intro S₁ _ S₂ _ hEq
        exact congrArg (fun x : CutType => x.1) hEq
      · intro S hS
        have hcr := (Finset.mem_filter.mp hS).2
        refine ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2, (crosses_mkEdge hab S.1).mp hcr⟩,
          by ext; rfl⟩
      · intro S hS
        have hprop := (Finset.mem_filter.mp hS).2
        exact dif_pos hprop.1
    rw [hcut_sum, ew_mkEdge hw0 hwsym hab] at h1
    have hc_e₀ : 0 ≤ c (Sum.inr (Sum.inl e₀)) := hc_nonneg _
    linarith
  exact ⟨y, hy_feas, hy_nonneg, hy_obj⟩

theorem mo_332554_main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (v₀ : V) (w : V → V → ℝ),
      Even (Fintype.card V) →
      (∀ a : V, w a a = 0) → (∀ a b : V, w a b = w b a) →
      (∀ a b c : V, w a c ≤ w a b + w b c) →
      ∃ y : Finset V → ℝ, Feasible v₀ w y ∧ (∀ S : Finset V, IsCut v₀ S → 0 ≤ y S) ∧
        ∀ y' : Finset V → ℝ, Feasible v₀ w y' → obj v₀ y' ≤ obj v₀ y := by
  intro V _ _ v₀ w hEven hw0 hwsym hwtri
  have hPne : (PrimalSet V).Nonempty := primalSet_nonempty hEven
  have hPcomp : IsCompact (PrimalSet V) := primalSet_isCompact
  obtain ⟨x₁, hx₁_mem, hx₁_min⟩ :=
    hPcomp.exists_isMinOn hPne (continuous_objP w).continuousOn
  let opt : ℝ := objP w x₁
  let OptSet : Set (Edge V → ℝ) := PrimalSet V ∩ {x | objP w x = opt}
  have hOne : OptSet.Nonempty := ⟨x₁, hx₁_mem, rfl⟩
  have hOcomp : IsCompact OptSet :=
    hPcomp.inter_right (isClosed_eq (continuous_objP w) continuous_const)
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    hOcomp.exists_isMinOn hOne continuous_totalWeight.continuousOn
  have hxstar_opt : objP w xstar = opt := hxstar_mem.2
  have hminP : ∀ y ∈ PrimalSet V, objP w xstar ≤ objP w y := by
    intro y hy
    rw [hxstar_opt]
    exact hx₁_min hy
  have hminW : ∀ y ∈ PrimalSet V, objP w y = objP w xstar → totalWeight xstar ≤ totalWeight y := by
    intro y hy hyeq
    exact hxstar_min ⟨hy, hyeq.trans hxstar_opt⟩
  have hdeg : ∀ v : V, cutVal xstar {v} = 1 := fun v =>
    degree_eq_one_of_lex_min hEven hw0 hwsym hwtri hxstar_mem.1 hminP hminW v
  obtain ⟨y, hy_feas, hy_nonneg, hy_obj⟩ :=
    exists_nonneg_dual (v₀ := v₀) hEven hw0 hwsym hwtri (opt := opt) (fun x hx => hx₁_min hx)
  refine ⟨y, hy_feas, hy_nonneg, fun y' hy' => ?_⟩
  have hweak := weak_duality hw0 hwsym hxstar_mem.1 hdeg hy'
  linarith

end Matching

end MO332554


theorem OMA.solution : type_of% @OMA.S_mo_332554.main :=
  MO332554.mo_332554_main
