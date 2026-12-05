import OMAStatements.S_mo_163888
import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Mo163888Work

open OMA.S_mo_163888 (μI μS Admissible err)

/-! ### Part 0: Small Lp helpers -/

private lemma μS_eq_prod : μS = μI.prod μI := by
  rw [μS, μI, Measure.prod_restrict, Measure.volume_eq_prod]

private instance instIsFiniteMeasure_μI : IsFiniteMeasure μI := by
  constructor
  rw [μI, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private instance instIsFiniteMeasure_μS : IsFiniteMeasure μS := by
  rw [μS_eq_prod]
  infer_instance

private lemma lp_coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (s : Finset ι) (f : ι → Lp ℂ p μ) :
    ((∑ i ∈ s, f i : Lp ℂ p μ) : α → ℂ) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ p μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma eLpNorm_top_le_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {C : ℝ} (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f ⊤ μ ≤ ENNReal.ofReal C := by
  have h1 := eLpNorm_le_of_ae_bound (p := ⊤) (μ := μ) (C := C) h
  simpa using h1

private lemma ae_norm_le_toReal_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have h1 := ae_le_eLpNormEssSup (f := f) (μ := μ)
  have hlt : eLpNormEssSup f μ ≠ ⊤ := by
    simpa [eLpNorm_exponent_top] using hf.eLpNorm_lt_top.ne
  filter_upwards [h1] with x hx
  have h2 := ENNReal.toReal_mono hlt hx
  simpa [eLpNorm_exponent_top, ofReal_norm] using h2

private lemma memLp_top_mul_prod {f g : ℝ → ℂ} (hf : MemLp f ⊤ μI) (hg : MemLp g ⊤ μI) :
    MemLp (fun p : ℝ × ℝ => f p.1 * g p.2) ⊤ (μI.prod μI) := by
  let Mf : ℝ := (eLpNorm f ⊤ μI).toReal
  let Mg : ℝ := (eLpNorm g ⊤ μI).toReal
  have hMf : ∀ᵐ x ∂μI, ‖f x‖ ≤ Mf := ae_norm_le_toReal_eLpNorm_top hf
  have hMg : ∀ᵐ y ∂μI, ‖g y‖ ≤ Mg := ae_norm_le_toReal_eLpNorm_top hg
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 * g p.2) (μI.prod μI) :=
    (hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)
  refine MemLp.of_bound hmeas (Mf * Mg) ?_
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), ‖f p.1‖ ≤ Mf :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hMf
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), ‖g p.2‖ ≤ Mg :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hMg
  filter_upwards [h1, h2] with p hp1 hp2
  rw [norm_mul]
  exact mul_le_mul hp1 hp2 (norm_nonneg _) ENNReal.toReal_nonneg

/-! ### Part 1: `(L¹(μ; ℂ))* → L^∞(μ; ℂ)` representation via positive Radon-Nikodym -/

private lemma norm_indicatorConstLp_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) (c : ℂ) :
    ‖indicatorConstLp 1 hs (measure_ne_top μ s) c‖ = μ.real s * ‖c‖ := by
  rw [norm_indicatorConstLp (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)]
  simp [Measure.real, ENNReal.toReal_one, mul_comm]

private lemma indicatorConstLp_iUnion_tendsto {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    {f : ℕ → Set α} (hf : ∀ n, MeasurableSet (f n)) (hd : Pairwise (Function.onFun Disjoint f)) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, indicatorConstLp 1 (hf k) (measure_ne_top μ (f k)) (1 : ℂ))
      atTop
      (𝓝 (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top μ _) (1 : ℂ))) := by
  have hsum_eq : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, indicatorConstLp 1 (hf k) (measure_ne_top μ (f k)) (1 : ℂ) =
      indicatorConstLp 1 (MeasurableSet.biUnion (Finset.countable_toSet (Finset.range N))
        (fun k _ => hf k)) (measure_ne_top μ _) (1 : ℂ) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      symm
      rw [← norm_eq_zero, norm_indicatorConstLp_one]
      simp [Measure.real]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      apply Lp.ext_iff.2
      have hU : MeasurableSet (⋃ k ∈ Finset.range N, f k) :=
        MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hf k
      have hU1 : MeasurableSet (⋃ k ∈ Finset.range (N + 1), f k) :=
        MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hf k
      filter_upwards [Lp.coeFn_add
          (indicatorConstLp 1 hU (measure_ne_top μ _) (1 : ℂ))
          (indicatorConstLp 1 (hf N) (measure_ne_top μ _) (1 : ℂ)),
        indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hU) (hμs := measure_ne_top μ _) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hf N) (hμs := measure_ne_top μ _) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hU1) (hμs := measure_ne_top μ _) (c := (1 : ℂ))]
        with x hadd h1 h2 h3
      rw [hadd, Pi.add_apply, h1, h2, h3]
      by_cases hxN : x ∈ f N
      · have hxnot : x ∉ ⋃ k ∈ Finset.range N, f k := by
          simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
          intro k hk hxk
          exact Set.disjoint_left.1 (hd (Nat.ne_of_lt hk)) hxk hxN
        have hxin : x ∈ ⋃ k ∈ Finset.range (N + 1), f k :=
          Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self N)) hxN
        rw [Set.indicator_of_notMem hxnot, Set.indicator_of_mem hxN, Set.indicator_of_mem hxin, zero_add]
      · by_cases hxU : x ∈ ⋃ k ∈ Finset.range N, f k
        · have hxin : x ∈ ⋃ k ∈ Finset.range (N + 1), f k := by
            rcases Set.mem_iUnion₂.1 hxU with ⟨k, hk, hxk⟩
            exact Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hk))) hxk
          rw [Set.indicator_of_mem hxU, Set.indicator_of_notMem hxN, Set.indicator_of_mem hxin, add_zero]
        · have hxout : x ∉ ⋃ k ∈ Finset.range (N + 1), f k := by
            intro h
            rcases Set.mem_iUnion₂.1 h with ⟨k, hk, hxk⟩
            rw [Finset.mem_range] at hk
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
            · exact hxU (Set.mem_biUnion (Finset.mem_range.2 hlt) hxk)
            · exact hxN hxk
          rw [Set.indicator_of_notMem hxU, Set.indicator_of_notMem hxN, Set.indicator_of_notMem hxout, add_zero]
  rw [Metric.tendsto_atTop]
  have htail_tend : Tendsto (fun N : ℕ => μ ((⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k)) atTop (𝓝 0) := by
    have hanti : Antitone fun N : ℕ => (⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k := by
      intro M N hMN x hx
      refine ⟨hx.1, fun h => hx.2 ?_⟩
      rcases Set.mem_iUnion₂.1 h with ⟨k, hk, hxk⟩
      exact Set.mem_biUnion (Finset.range_mono hMN hk) hxk
    have hinter : (⋂ N : ℕ, (⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range,
        Set.mem_empty_iff_false, iff_false]
      intro h
      rcases (h 0).1 with ⟨k, hxk⟩
      exact (h (k + 1)).2 ⟨k, Nat.lt_succ_self k, hxk⟩
    have hmeas : ∀ N, NullMeasurableSet ((⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k) μ := fun N =>
      ((MeasurableSet.iUnion hf).diff
        (MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hf k)).nullMeasurableSet
    have ht := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at ht
  have htail_real : Tendsto (fun N : ℕ => μ.real ((⋃ k, f k) \ ⋃ k ∈ Finset.range N, f k)) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp htail_tend
    simpa [Function.comp_def, Measure.real] using h
  intro ε hε
  rcases Metric.tendsto_atTop.1 htail_real ε hε with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rw [hsum_eq N, dist_eq_norm]
  let U : Set α := ⋃ k ∈ Finset.range N, f k
  let A : Set α := ⋃ k, f k
  have hU : MeasurableSet U :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => hf k
  have hA : MeasurableSet A := MeasurableSet.iUnion hf
  have hdiff_eq :
      indicatorConstLp 1 hU (measure_ne_top μ U) (1 : ℂ) -
      indicatorConstLp 1 hA (measure_ne_top μ A) (1 : ℂ) =
      -(indicatorConstLp 1 (hA.diff hU) (measure_ne_top μ (A \ U)) (1 : ℂ)) := by
    apply Lp.ext_iff.2
    filter_upwards [Lp.coeFn_sub
        (indicatorConstLp 1 hU (measure_ne_top μ U) (1 : ℂ))
        (indicatorConstLp 1 hA (measure_ne_top μ A) (1 : ℂ)),
      Lp.coeFn_neg (indicatorConstLp 1 (hA.diff hU) (measure_ne_top μ (A \ U)) (1 : ℂ)),
      indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hU) (hμs := measure_ne_top μ U) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hA) (hμs := measure_ne_top μ A) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hA.diff hU) (hμs := measure_ne_top μ (A \ U)) (c := (1 : ℂ))]
      with x hsub hneg h1 h2 h3
    rw [hsub, hneg, Pi.sub_apply, Pi.neg_apply, h1, h2, h3]
    by_cases hxU : x ∈ U
    · have hxA : x ∈ A := by
        rcases Set.mem_iUnion₂.1 hxU with ⟨k, _, hxk⟩
        exact Set.mem_iUnion.2 ⟨k, hxk⟩
      have hxD : x ∉ A \ U := fun h => h.2 hxU
      rw [Set.indicator_of_mem hxU, Set.indicator_of_mem hxA, Set.indicator_of_notMem hxD]
      ring
    · by_cases hxA : x ∈ A
      · have hxD : x ∈ A \ U := ⟨hxA, hxU⟩
        rw [Set.indicator_of_notMem hxU, Set.indicator_of_mem hxA, Set.indicator_of_mem hxD]
        ring
      · have hxD : x ∉ A \ U := fun h => hxA h.1
        rw [Set.indicator_of_notMem hxU, Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxD]
        ring
  change ‖indicatorConstLp 1 hU (measure_ne_top μ U) (1 : ℂ) -
    indicatorConstLp 1 hA (measure_ne_top μ A) (1 : ℂ)‖ < ε
  rw [hdiff_eq, norm_neg, norm_indicatorConstLp_one, norm_one, mul_one]
  have hle := hN₀ N hN
  rw [Real.dist_eq, sub_zero, Measure.real, abs_of_nonneg ENNReal.toReal_nonneg] at hle
  exact hle

private lemma L1_dual_real_part {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (Φ : Lp ℂ 1 μ →L[ℝ] ℝ) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ᵐ x ∂μ, |g x| ≤ ‖Φ‖) ∧
      ∀ (s : Set α) (hs : MeasurableSet s),
        Φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ)) = ∫ x in s, g x ∂μ := by
  let C : ℝ := ‖Φ‖
  have hval_nn : ∀ (s : Set α) (hs : MeasurableSet s),
      0 ≤ C * μ.real s + Φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ)) := by
    intro s hs
    have h1 : |Φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ))| ≤ C * μ.real s := by
      have hb := Φ.le_opNorm (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ))
      rw [Real.norm_eq_abs, norm_indicatorConstLp_one, norm_one, mul_one] at hb
      exact hb
    linarith [(abs_le.1 h1).1]
  let ν : Measure α := Measure.ofMeasurable
    (fun s hs => ENNReal.ofReal (C * μ.real s + Φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ))))
    (by
      have h0 : indicatorConstLp 1 MeasurableSet.empty (measure_ne_top μ ∅) (1 : ℂ) = 0 := by
        rw [← norm_eq_zero, norm_indicatorConstLp_one]
        simp [Measure.real]
      rw [h0, map_zero, add_zero]
      simp [Measure.real])
    (by
      intro f hf hd
      have htend_ind := indicatorConstLp_iUnion_tendsto μ hf hd
      have htend_Φ : Tendsto (fun N : ℕ =>
          ∑ k ∈ Finset.range N, Φ (indicatorConstLp 1 (hf k) (measure_ne_top μ (f k)) (1 : ℂ)))
          atTop (𝓝 (Φ (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top μ _) (1 : ℂ)))) := by
        have h := Φ.continuous.continuousAt.tendsto.comp htend_ind
        simpa only [Function.comp_def, map_sum] using h
      have hsum_μ : HasSum (fun k => C * μ.real (f k)) (C * μ.real (⋃ k, f k)) := by
        have h1 : ∑' k, μ (f k) = μ (⋃ k, f k) := (measure_iUnion hd hf).symm
        have h2 : HasSum (fun k => μ.real (f k)) (μ.real (⋃ k, f k)) := by
          rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => measureReal_nonneg)]
          have htend : Tendsto (fun N => ∑ k ∈ Finset.range N, μ (f k)) atTop (𝓝 (μ (⋃ k, f k))) := by
            rw [← h1]; exact ENNReal.summable.hasSum.tendsto_sum_nat
          have hcont := (ENNReal.continuousAt_toReal (measure_ne_top μ (⋃ k, f k))).tendsto.comp htend
          refine hcont.congr fun N => ?_
          simp [Measure.real, ENNReal.toReal_sum (fun k _ => measure_ne_top μ (f k))]
        exact h2.mul_left C
      have hsum_total : HasSum
          (fun k => C * μ.real (f k) + Φ (indicatorConstLp 1 (hf k) (measure_ne_top μ (f k)) (1 : ℂ)))
          (C * μ.real (⋃ k, f k) + Φ (indicatorConstLp 1 (MeasurableSet.iUnion hf) (measure_ne_top μ _) (1 : ℂ))) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => hval_nn (f k) (hf k))]
        have hadd := hsum_μ.tendsto_sum_nat.add htend_Φ
        simpa [Finset.sum_add_distrib] using hadd
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hval_nn (f k) (hf k)) hsum_total.summable,
        hsum_total.tsum_eq])
  have hν_apply : ∀ (s : Set α) (hs : MeasurableSet s),
      ν s = ENNReal.ofReal (C * μ.real s + Φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ))) :=
    fun s hs => Measure.ofMeasurable_apply s hs
  have hν_real : ∀ (s : Set α) (hs : MeasurableSet s),
      ν.real s = C * μ.real s + Φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ)) := by
    intro s hs
    rw [Measure.real, hν_apply s hs, ENNReal.toReal_ofReal (hval_nn s hs)]
  have hν_fin : IsFiniteMeasure ν := by
    constructor
    rw [hν_apply Set.univ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  have hν_ac : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμ0 => ?_
    rw [hν_apply s hs]
    have hind0 : indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ) = 0 := by
      rw [← norm_eq_zero, norm_indicatorConstLp_one, Measure.real, hμ0]
      simp
    simp [Measure.real, hμ0, hind0]
  let g : α → ℝ := fun x => (ν.rnDeriv μ x).toReal - C
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub measurable_const
  have hg_int : ∀ (s : Set α) (hs : MeasurableSet s),
      Φ (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ)) = ∫ x in s, g x ∂μ := by
    intro s hs
    have hrn : ∫ x in s, (ν.rnDeriv μ x).toReal ∂μ = ν.real s := by
      have h := MeasureTheory.setIntegral_rnDeriv_smul (μ := ν) (ν := μ) hν_ac hs (f := fun _ => (1 : ℝ))
      simpa [Measure.real] using h
    have hint1 : IntegrableOn (fun x => (ν.rnDeriv μ x).toReal) s μ :=
      (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ)).integrableOn
    have hint2 : IntegrableOn (fun _ : α => C) s μ := integrableOn_const (measure_ne_top μ s)
    dsimp only [g]
    rw [integral_sub hint1 hint2, hrn, hν_real s hs, setIntegral_const, smul_eq_mul, mul_comm]
    ring
  have hg_bound : ∀ᵐ x ∂μ, |g x| ≤ C := by
    have hupper : ∀ᵐ x ∂μ, g x ≤ C := by
      have hnull : ∀ m : ℕ, μ {x | C + 1 / ((m : ℝ) + 1) ≤ g x} = 0 := by
        intro m
        let ε : ℝ := 1 / ((m : ℝ) + 1)
        have hε : 0 < ε := by positivity
        let E : Set α := {x | C + ε ≤ g x}
        have hE : MeasurableSet E := measurableSet_le measurable_const hg_meas
        have h1 : (C + ε) * μ.real E ≤ ∫ x in E, g x ∂μ := by
          have hint_g : IntegrableOn g E μ :=
            ((Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ)).sub (integrable_const C)).integrableOn
          calc (C + ε) * μ.real E
              = ∫ _ in E, (C + ε) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ x in E, g x ∂μ := setIntegral_mono_on (integrableOn_const (measure_ne_top μ E))
                hint_g hE fun x hx => hx
        have h2 : ∫ x in E, g x ∂μ ≤ C * μ.real E := by
          rw [← hg_int E hE]
          have hb := Φ.le_opNorm (indicatorConstLp 1 hE (measure_ne_top μ E) (1 : ℂ))
          rw [Real.norm_eq_abs, norm_indicatorConstLp_one, norm_one, mul_one] at hb
          exact (abs_le.1 hb).2
        have hμE0 : μ.real E = 0 := by
          have hnn : 0 ≤ μ.real E := ENNReal.toReal_nonneg
          nlinarith
        exact (ENNReal.toReal_eq_zero_iff _).1 hμE0 |>.resolve_right (measure_ne_top μ E)
      have hU : μ (⋃ m : ℕ, {x | C + 1 / ((m : ℝ) + 1) ≤ g x}) = 0 := measure_iUnion_null hnull
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hU
      have hgt : C < g x := lt_of_not_ge hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
      refine Set.mem_iUnion.2 ⟨m, ?_⟩
      show C + 1 / ((m : ℝ) + 1) ≤ g x
      linarith
    have hlower : ∀ᵐ x ∂μ, -C ≤ g x := by
      have hnull : ∀ m : ℕ, μ {x | g x ≤ -C - 1 / ((m : ℝ) + 1)} = 0 := by
        intro m
        let ε : ℝ := 1 / ((m : ℝ) + 1)
        have hε : 0 < ε := by positivity
        let E : Set α := {x | g x ≤ -C - ε}
        have hE : MeasurableSet E := measurableSet_le hg_meas measurable_const
        have h1 : ∫ x in E, g x ∂μ ≤ (-C - ε) * μ.real E := by
          have hint_g : IntegrableOn g E μ :=
            ((Measure.integrable_toReal_rnDeriv (μ := ν) (ν := μ)).sub (integrable_const C)).integrableOn
          calc ∫ x in E, g x ∂μ
              ≤ ∫ _ in E, (-C - ε) ∂μ := setIntegral_mono_on hint_g
                (integrableOn_const (measure_ne_top μ E)) hE fun x hx => hx
            _ = (-C - ε) * μ.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        have h2 : -C * μ.real E ≤ ∫ x in E, g x ∂μ := by
          rw [← hg_int E hE]
          have hb := Φ.le_opNorm (indicatorConstLp 1 hE (measure_ne_top μ E) (1 : ℂ))
          rw [Real.norm_eq_abs, norm_indicatorConstLp_one, norm_one, mul_one] at hb
          linarith [(abs_le.1 hb).1]
        have hμE0 : μ.real E = 0 := by
          have hnn : 0 ≤ μ.real E := ENNReal.toReal_nonneg
          nlinarith
        exact (ENNReal.toReal_eq_zero_iff _).1 hμE0 |>.resolve_right (measure_ne_top μ E)
      have hU : μ (⋃ m : ℕ, {x | g x ≤ -C - 1 / ((m : ℝ) + 1)}) = 0 := measure_iUnion_null hnull
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hU
      have hlt : g x < -C := lt_of_not_ge hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      refine Set.mem_iUnion.2 ⟨m, ?_⟩
      show g x ≤ -C - 1 / ((m : ℝ) + 1)
      linarith
    filter_upwards [hupper, hlower] with x hx1 hx2
    exact abs_le.2 ⟨hx2, hx1⟩
  exact ⟨g, hg_meas, hg_bound, hg_int⟩

private lemma eLpNorm_le_of_dual_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    {g : α → ℂ} (hg : MemLp g ⊤ μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : Lp ℂ 1 μ, ‖∫ x, g x * f x ∂μ‖ ≤ C * ‖f‖) :
    eLpNorm g ⊤ μ ≤ ENNReal.ofReal C := by
  refine eLpNorm_top_le_of_ae_bound ?_
  have hnull : ∀ m : ℕ, μ {x | C + 1 / ((m : ℝ) + 1) ≤ ‖g x‖} = 0 := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let g₀ : α → ℂ := hg.aestronglyMeasurable.mk g
    have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg_eq : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
    let E : Set α := {x | C + ε ≤ ‖g₀ x‖}
    have hE : MeasurableSet E := measurableSet_le measurable_const hg₀_meas.norm
    let φ : α → ℂ := E.indicator (fun x => starRingEnd ℂ (g₀ x) / (‖g₀ x‖ : ℂ))
    have hφ_meas : Measurable φ :=
      (Complex.continuous_conj.measurable.comp hg₀_meas |>.div
        (Complex.continuous_ofReal.measurable.comp hg₀_meas.norm)).indicator hE
    have hφ_norm : ∀ x, ‖φ x‖ = E.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ E
      · have hpos : 0 < ‖g₀ x‖ := lt_of_lt_of_le (by linarith) hx
        simp [φ, Set.indicator_of_mem hx, Complex.norm_real, div_self hpos.ne']
      · simp [φ, Set.indicator_of_notMem hx]
    have hφ_mem : MemLp φ 1 μ := by
      refine MemLp.of_bound hφ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
      rw [hφ_norm x]
      by_cases hx : x ∈ E <;> simp [hx]
    let φ_lp : Lp ℂ 1 μ := hφ_mem.toLp φ
    have hφ_lp_norm : ‖φ_lp‖ = μ.real E := by
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
        ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable φ_lp)]
      have hae : (fun x => ‖(φ_lp : α → ℂ) x‖) =ᵐ[μ] E.indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [hφ_mem.coeFn_toLp] with x hx
        rw [hx, hφ_norm x]
      rw [integral_congr_ae hae, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    have hint_eq : ∫ x, g x * (φ_lp : α → ℂ) x ∂μ = ((∫ x in E, ‖g₀ x‖ ∂μ : ℝ) : ℂ) := by
      have hae : (fun x => g x * (φ_lp : α → ℂ) x) =ᵐ[μ]
          fun x => (E.indicator (fun y => ‖g₀ y‖) x : ℂ) := by
        filter_upwards [hg_eq, hφ_mem.coeFn_toLp] with x hxg hxφ
        rw [hxg, hxφ]
        by_cases hx : x ∈ E
        · have hpos : 0 < ‖g₀ x‖ := lt_of_lt_of_le (by linarith) hx
          simp only [φ, Set.indicator_of_mem hx]
          rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hpos.ne')]
        · simp [φ, Set.indicator_of_notMem hx]
      rw [integral_congr_ae hae]
      have hint_ind : Integrable (E.indicator fun y => ‖g₀ y‖) μ := by
        have hg₀_mem : MemLp g₀ ⊤ μ := hg.ae_eq hg_eq
        exact (hg₀_mem.integrable le_top).norm.indicator hE
      have hclm := Complex.ofRealCLM.integral_comp_comm hint_ind
      rw [integral_indicator hE, Complex.ofRealCLM_apply] at hclm
      rw [← hclm]
      congr 1; ext x
      by_cases hx : x ∈ E <;> simp [hx, Complex.ofRealCLM_apply]
    have hge : (C + ε) * μ.real E ≤ ∫ x in E, ‖g₀ x‖ ∂μ := by
      have hg₀_int : IntegrableOn (fun y => ‖g₀ y‖) E μ :=
        ((hg.ae_eq hg_eq).integrable le_top).norm.integrableOn
      calc (C + ε) * μ.real E
          = ∫ _ in E, (C + ε) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in E, ‖g₀ x‖ ∂μ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top μ E)) hg₀_int hE fun x hx => hx
    have hle : ∫ x in E, ‖g₀ x‖ ∂μ ≤ C * μ.real E := by
      have hb := hbound φ_lp
      rw [hint_eq, hφ_lp_norm, Complex.norm_real,
        Real.norm_of_nonneg (setIntegral_nonneg hE fun _ _ => norm_nonneg _)] at hb
      exact hb
    have hμE0 : μ.real E = 0 := by
      have hnn : 0 ≤ μ.real E := ENNReal.toReal_nonneg
      nlinarith
    have hE0 : μ E = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 hμE0 |>.resolve_right (measure_ne_top μ E)
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hE0 (ae_iff.1 hg_eq))
    by_cases hxeq : g x = g₀ x
    · left; change C + ε ≤ ‖g₀ x‖; rw [← hxeq]; exact hx
    · right; exact hxeq
  have hU : μ (⋃ m : ℕ, {x | C + 1 / ((m : ℝ) + 1) ≤ ‖g x‖}) = 0 := measure_iUnion_null hnull
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hU
  have hgt : C < ‖g x‖ := lt_of_not_ge hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
  refine Set.mem_iUnion.2 ⟨m, ?_⟩
  show C + 1 / ((m : ℝ) + 1) ≤ ‖g x‖
  linarith

private lemma L1_dual_repr {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (Λ : StrongDual ℂ (Lp ℂ 1 μ)) :
    ∃ g : α → ℂ, MemLp g ⊤ μ ∧ eLpNorm g ⊤ μ ≤ ENNReal.ofReal ‖Λ‖ ∧
      ∀ f : Lp ℂ 1 μ, Λ f = ∫ x, g x * f x ∂μ := by
  let Φre : Lp ℂ 1 μ →L[ℝ] ℝ := Complex.reCLM.comp (Λ.restrictScalars ℝ)
  let Φim : Lp ℂ 1 μ →L[ℝ] ℝ := Complex.imCLM.comp (Λ.restrictScalars ℝ)
  obtain ⟨gre, hgre_m, hgre_b, hgre_i⟩ := L1_dual_real_part μ Φre
  obtain ⟨gim, hgim_m, hgim_b, hgim_i⟩ := L1_dual_real_part μ Φim
  let g : α → ℂ := fun x => (gre x : ℂ) + (gim x : ℂ) * Complex.I
  have hg_meas : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp hgre_m).add
      ((Complex.continuous_ofReal.measurable.comp hgim_m).mul measurable_const)
  have hg_mem : MemLp g ⊤ μ := by
    refine MemLp.of_bound hg_meas.aestronglyMeasurable (‖Φre‖ + ‖Φim‖) ?_
    filter_upwards [hgre_b, hgim_b] with x h1 h2
    calc ‖g x‖ ≤ ‖(gre x : ℂ)‖ + ‖(gim x : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |gre x| + |gim x| := by simp [Complex.norm_real]
      _ ≤ ‖Φre‖ + ‖Φim‖ := add_le_add h1 h2
  let M : ℝ := ‖Φre‖ + ‖Φim‖
  have hM_ae : ∀ᵐ x ∂μ, ‖g x‖ ≤ M := by
    filter_upwards [hgre_b, hgim_b] with x h1 h2
    calc ‖g x‖ ≤ ‖(gre x : ℂ)‖ + ‖(gim x : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |gre x| + |gim x| := by simp [Complex.norm_real]
      _ ≤ M := add_le_add h1 h2
  have hint_mul : ∀ f : Lp ℂ 1 μ, Integrable (fun x => g x * f x) μ := by
    intro f
    refine ((Lp.memLp f).integrable le_rfl).norm.const_mul M |>.mono' ?_ ?_
    · exact hg_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
    · filter_upwards [hM_ae] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let Ψ : Lp ℂ 1 μ →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f => ∫ x, g x * f x ∂μ
      map_add' := fun f₁ f₂ => by
        have hae : (fun x => g x * (f₁ + f₂) x) =ᵐ[μ] fun x => g x * f₁ x + g x * f₂ x := by
          filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hint_mul f₁) (hint_mul f₂)]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hae : (fun x => g x * (c • f) x) =ᵐ[μ] fun x => c * (g x * f x) := by
          filter_upwards [Lp.coeFn_smul c f] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
    M
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖∫ x, g x * f x ∂μ‖ ≤ ∫ x, M * ‖f x‖ ∂μ := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hint_mul f).norm
          (((Lp.memLp f).integrable le_rfl).norm.const_mul M) ?_)
        filter_upwards [hM_ae] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      rw [integral_const_mul] at h1
      have hnorm : ∫ x, ‖(f : α → ℂ) x‖ ∂μ = ‖f‖ := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
          ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
      rwa [hnorm] at h1)
  have hEq : ∀ f : Lp ℂ 1 μ, Λ f = Ψ f := by
    refine MeasureTheory.Lp.induction (p := 1) (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
      (fun f : Lp ℂ 1 μ => Λ f = Ψ f) ?_ ?_ (isClosed_eq Λ.continuous Ψ.continuous)
    · intro c s hs hμs
      have hsmul : (Lp.simpleFunc.indicatorConst 1 hs hμs.ne c : Lp ℂ 1 μ) =
          c • indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ) := by
        rw [Lp.simpleFunc.coe_indicatorConst]
        apply Lp.ext_iff.2
        filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hs) (hμs := hμs.ne) (c := c),
          Lp.coeFn_smul c (indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℂ)),
          indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hs) (hμs := measure_ne_top μ s) (c := (1 : ℂ))]
          with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        by_cases hx : x ∈ s <;> simp [hx]
      rw [hsmul, map_smul, map_smul]
      congr 1
      change Λ (indicatorConstLp 1 hs (measure_ne_top μ s) 1) =
        ∫ x, g x * (indicatorConstLp 1 hs (measure_ne_top μ s) 1 : α → ℂ) x ∂μ
      have hae : (fun x => g x * (indicatorConstLp 1 hs (measure_ne_top μ s) 1 : α → ℂ) x) =ᵐ[μ]
          s.indicator g := by
        filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μ) (hs := hs)
          (hμs := measure_ne_top μ s) (c := (1 : ℂ))] with x hx
        rw [hx]
        by_cases hxs : x ∈ s <;> simp [hxs]
      rw [integral_congr_ae hae, integral_indicator hs]
      have hre_int : IntegrableOn gre s μ :=
        (MemLp.of_bound hgre_m.aestronglyMeasurable ‖Φre‖ hgre_b |>.integrable le_top).integrableOn
      have him_int : IntegrableOn gim s μ :=
        (MemLp.of_bound hgim_m.aestronglyMeasurable ‖Φim‖ hgim_b |>.integrable le_top).integrableOn
      have hgs : ∫ x in s, g x ∂μ =
          ((∫ x in s, gre x ∂μ : ℝ) : ℂ) + ((∫ x in s, gim x ∂μ : ℝ) : ℂ) * Complex.I := by
        change ∫ x in s, Complex.ofRealCLM (gre x) + Complex.ofRealCLM (gim x) * Complex.I ∂μ = _
        rw [integral_add (Complex.ofRealCLM.integrable_comp hre_int)
            ((Complex.ofRealCLM.integrable_comp him_int).mul_const Complex.I),
          integral_mul_const, Complex.ofRealCLM.integral_comp_comm hre_int,
          Complex.ofRealCLM.integral_comp_comm him_int]
        rfl
      rw [hgs, ← hgre_i s hs, ← hgim_i s hs]
      exact (Complex.re_add_im _).symm
    · intro f₁ f₂ _ _ _ h1 h2
      rw [map_add, map_add, h1, h2]
  have hnorm_le : eLpNorm g ⊤ μ ≤ ENNReal.ofReal ‖Λ‖ := by
    refine eLpNorm_le_of_dual_bound μ hg_mem (norm_nonneg Λ) fun f => ?_
    rw [← show Ψ f = ∫ x, g x * f x ∂μ from rfl, ← hEq f]
    exact Λ.le_opNorm f
  exact ⟨g, hg_mem, hnorm_le, hEq⟩

/-! ### Part 2: Product measure helpers, `dualOfMemLpTop`, and rank-`≤ n` factorization -/

private lemma integrable_mul_of_memLp_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    {K : α → ℂ} (hK : MemLp K ⊤ μ) (f : Lp ℂ 1 μ) :
    Integrable (fun x => K x * f x) μ := by
  let M : ℝ := (eLpNorm K ⊤ μ).toReal
  have hM_ae : ∀ᵐ x ∂μ, ‖K x‖ ≤ M := ae_norm_le_toReal_eLpNorm_top hK
  refine ((Lp.memLp f).integrable le_rfl).norm.const_mul M |>.mono' ?_ ?_
  · exact hK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · filter_upwards [hM_ae] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private noncomputable def dualOfMemLpTop {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (K : α → ℂ) (hK : MemLp K ⊤ μ) : StrongDual ℂ (Lp ℂ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, K x * f x ∂μ
      map_add' := fun f₁ f₂ => by
        have hae : (fun x => K x * (f₁ + f₂) x) =ᵐ[μ] fun x => K x * f₁ x + K x * f₂ x := by
          filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae,
          integral_add (integrable_mul_of_memLp_top μ hK f₁) (integrable_mul_of_memLp_top μ hK f₂)]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hae : (fun x => K x * (c • f) x) =ᵐ[μ] fun x => c * (K x * f x) := by
          filter_upwards [Lp.coeFn_smul c f] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
    (eLpNorm K ⊤ μ).toReal
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      let M : ℝ := (eLpNorm K ⊤ μ).toReal
      have hM_ae : ∀ᵐ x ∂μ, ‖K x‖ ≤ M := ae_norm_le_toReal_eLpNorm_top hK
      have h1 : ‖∫ x, K x * f x ∂μ‖ ≤ ∫ x, M * ‖f x‖ ∂μ := by
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono_ae (integrable_mul_of_memLp_top μ hK f).norm
            (((Lp.memLp f).integrable le_rfl).norm.const_mul M) ?_)
        filter_upwards [hM_ae] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      rw [integral_const_mul] at h1
      have hnorm : ∫ x, ‖(f : α → ℂ) x‖ ∂μ = ‖f‖ := by
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
          ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
      rwa [hnorm] at h1)

private lemma norm_dualOfMemLpTop_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (K : α → ℂ) (hK : MemLp K ⊤ μ) :
    ‖dualOfMemLpTop μ K hK‖ ≤ (eLpNorm K ⊤ μ).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

private lemma memLp_prod_of_memLp_one (ψ φ : Lp ℂ 1 μI) :
    MemLp (fun p : ℝ × ℝ => ψ p.1 * φ p.2) 1 μS := by
  rw [μS_eq_prod, memLp_one_iff_integrable]
  have h1 : Integrable (fun x => ψ x) μI := (Lp.memLp ψ).integrable le_rfl
  have h2 : Integrable (fun y => φ y) μI := (Lp.memLp φ).integrable le_rfl
  exact h1.mul_prod h2

private noncomputable def prodLp (ψ φ : Lp ℂ 1 μI) : Lp ℂ 1 μS :=
  (memLp_prod_of_memLp_one ψ φ).toLp (fun p : ℝ × ℝ => ψ p.1 * φ p.2)

private lemma prodLp_coeFn (ψ φ : Lp ℂ 1 μI) :
    (prodLp ψ φ : ℝ × ℝ → ℂ) =ᵐ[μS] fun p => ψ p.1 * φ p.2 :=
  (memLp_prod_of_memLp_one ψ φ).coeFn_toLp

private lemma integral_ker_prodLp {K : ℝ × ℝ → ℂ} (hK : MemLp K ⊤ μS)
    (ψ φ : Lp ℂ 1 μI) :
    ∫ p, K p * (prodLp ψ φ : ℝ × ℝ → ℂ) p ∂μS =
      ∫ x, ψ x * (∫ y, K (x, y) * φ y ∂μI) ∂μI := by
  have hae : (fun p : ℝ × ℝ => K p * (prodLp ψ φ : ℝ × ℝ → ℂ) p) =ᵐ[μS]
      fun p => K p * (ψ p.1 * φ p.2) := by
    filter_upwards [prodLp_coeFn ψ φ] with p hp
    rw [hp]
  rw [integral_congr_ae hae, μS_eq_prod]
  have hint : Integrable (fun p : ℝ × ℝ => K p * (ψ p.1 * φ p.2)) (μI.prod μI) := by
    rw [← μS_eq_prod]
    exact (integrable_mul_of_memLp_top μS hK (prodLp ψ φ)).congr hae
  rw [MeasureTheory.integral_prod _ hint]
  congr 1; ext x
  rw [← integral_const_mul]
  congr 1; ext y
  ring

private lemma det_rank_le_zero {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin n) ℂ) (B : Matrix (Fin n) (Fin (n + 1)) ℂ) :
    (A * B).det = 0 := by
  let rows : Fin (n + 1) → Fin n → ℂ := fun i j => A i j
  have hdep : ¬ LinearIndependent ℂ rows := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨v, hvsum, i₀, hvi₀⟩
  have hv_ne : v ≠ 0 := fun h => hvi₀ (by simp [h])
  have hvA : Matrix.vecMul v A = 0 := by
    ext j
    have hj := congrFun hvsum j
    simpa [rows, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hvAB : Matrix.vecMul v (A * B) = 0 := by
    rw [← Matrix.vecMul_vecMul, hvA, Matrix.zero_vecMul]
  by_contra hdet
  have hunit : IsUnit (A * B).det := isUnit_iff_ne_zero.2 hdet
  have hv0 : v = 0 := by
    calc v = Matrix.vecMul v ((A * B) * (A * B)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one]
      _ = Matrix.vecMul (Matrix.vecMul v (A * B)) (A * B)⁻¹ := (Matrix.vecMul_vecMul _ _ _).symm
      _ = 0 := by rw [hvAB, Matrix.zero_vecMul]
  exact hv_ne hv0

private lemma integralOp_memLp_top {K : ℝ × ℝ → ℂ} (hK : MemLp K ⊤ μS) (φ : Lp ℂ 1 μI) :
    MemLp (fun x => ∫ y, K (x, y) * φ y ∂μI) ⊤ μI ∧
    eLpNorm (fun x => ∫ y, K (x, y) * φ y ∂μI) ⊤ μI ≤
      ENNReal.ofReal ((eLpNorm K ⊤ μS).toReal * ‖φ‖) := by
  let M : ℝ := (eLpNorm K ⊤ μS).toReal
  have hK_prod : MemLp K ⊤ (μI.prod μI) := μS_eq_prod ▸ hK
  have hM_ae : ∀ᵐ p ∂(μI.prod μI), ‖K p‖ ≤ M := μS_eq_prod ▸ ae_norm_le_toReal_eLpNorm_top hK
  have hM_ae_x : ∀ᵐ x ∂μI, ∀ᵐ y ∂μI, ‖K (x, y)‖ ≤ M := Measure.ae_ae_of_ae_prod hM_ae
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, K (x, y) * φ y ∂μI) μI := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => K p * φ p.2) (μI.prod μI) :=
      hK_prod.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ).comp_snd
    exact hm.integral_prod_right'
  have hbound : ∀ᵐ x ∂μI, ‖∫ y, K (x, y) * φ y ∂μI‖ ≤ M * ‖φ‖ := by
    have hint_prod : Integrable (fun p : ℝ × ℝ => K p * φ p.2) (μI.prod μI) := by
      have hφ_int : Integrable (fun y => ‖φ y‖) μI := ((Lp.memLp φ).integrable le_rfl).norm
      have h1_int : Integrable (fun _ : ℝ => M) μI := integrable_const M
      refine (h1_int.mul_prod hφ_int).mono'
        (hK_prod.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ).comp_snd) ?_
      filter_upwards [hM_ae] with p hp
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    filter_upwards [hM_ae_x, hint_prod.prod_right_ae] with x hMx hintx
    have hle : ‖∫ y, K (x, y) * φ y ∂μI‖ ≤ ∫ y, M * ‖φ y‖ ∂μI := by
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hintx.norm (((Lp.memLp φ).integrable le_rfl).norm.const_mul M) ?_)
      filter_upwards [hMx] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    rw [integral_const_mul] at hle
    have hnorm : ∫ y, ‖(φ : ℝ → ℂ) y‖ ∂μI = ‖φ‖ := by
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
        ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable φ)]
    rwa [hnorm] at hle
  refine ⟨MemLp.of_bound hmeas (M * ‖φ‖) hbound, eLpNorm_top_le_of_ae_bound hbound⟩

private noncomputable def integralOp (K : ℝ × ℝ → ℂ) (hK : MemLp K ⊤ μS) :
    Lp ℂ 1 μI →L[ℂ] Lp ℂ ⊤ μI :=
  LinearMap.mkContinuous
    { toFun := fun φ => (integralOp_memLp_top hK φ).1.toLp _
      map_add' := fun φ₁ φ₂ => by
        apply Lp.ext_iff.2
        have h1 := (integralOp_memLp_top hK (φ₁ + φ₂)).1.coeFn_toLp
        have h2 := Lp.coeFn_add ((integralOp_memLp_top hK φ₁).1.toLp _) ((integralOp_memLp_top hK φ₂).1.toLp _)
        have h3 := (integralOp_memLp_top hK φ₁).1.coeFn_toLp
        have h4 := (integralOp_memLp_top hK φ₂).1.coeFn_toLp
        have hint_p : ∀ ψ : Lp ℂ 1 μI, ∀ᵐ x ∂μI, Integrable (fun y => K (x, y) * ψ y) μI := fun ψ => by
          have hK_prod : MemLp K ⊤ (μI.prod μI) := μS_eq_prod ▸ hK
          let M : ℝ := (eLpNorm K ⊤ μS).toReal
          have hM_ae : ∀ᵐ p ∂(μI.prod μI), ‖K p‖ ≤ M := μS_eq_prod ▸ ae_norm_le_toReal_eLpNorm_top hK
          have hint : Integrable (fun p : ℝ × ℝ => K p * ψ p.2) (μI.prod μI) :=
            ((integrable_const M).mul_prod ((Lp.memLp ψ).integrable le_rfl).norm).mono'
              (hK_prod.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ).comp_snd)
              (by filter_upwards [hM_ae] with p hp; rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))
          exact hint.prod_right_ae
        filter_upwards [h1, h2, h3, h4, hint_p φ₁, hint_p φ₂] with x hx1 hx2 hx3 hx4 hi1 hi2
        rw [hx1, hx2, Pi.add_apply, hx3, hx4]
        have hae : (fun y => K (x, y) * (φ₁ + φ₂) y) =ᵐ[μI] fun y => K (x, y) * φ₁ y + K (x, y) * φ₂ y := by
          filter_upwards [Lp.coeFn_add φ₁ φ₂] with y hy
          rw [hy, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add hi1 hi2]
      map_smul' := fun c φ => by
        simp only [RingHom.id_apply]
        apply Lp.ext_iff.2
        filter_upwards [(integralOp_memLp_top hK (c • φ)).1.coeFn_toLp,
          Lp.coeFn_smul c ((integralOp_memLp_top hK φ).1.toLp _),
          (integralOp_memLp_top hK φ).1.coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul]
        have hae : (fun y => K (x, y) * (c • φ) y) =ᵐ[μI] fun y => c * (K (x, y) * φ y) := by
          filter_upwards [Lp.coeFn_smul c φ] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
    (eLpNorm K ⊤ μS).toReal
    (fun φ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def]
      have h1 := (integralOp_memLp_top hK φ).2
      have h2 : eLpNorm ((integralOp_memLp_top hK φ).1.toLp _) ⊤ μI =
          eLpNorm (fun x => ∫ y, K (x, y) * φ y ∂μI) ⊤ μI :=
        eLpNorm_congr_ae (integralOp_memLp_top hK φ).1.coeFn_toLp
      rw [h2]
      calc (eLpNorm (fun x => ∫ y, K (x, y) * φ y ∂μI) ⊤ μI).toReal
          ≤ (ENNReal.ofReal ((eLpNorm K ⊤ μS).toReal * ‖φ‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = (eLpNorm K ⊤ μS).toReal * ‖φ‖ :=
            ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg φ)))

private lemma setIntegral_eq_of_rectangles {h : ℝ × ℝ → ℂ} (hh : Integrable h μS)
    (hrect : ∀ (A B : Set ℝ), MeasurableSet A → MeasurableSet B → ∫ p in A ×ˢ B, h p ∂μS = 0) :
    ∀ E : Set (ℝ × ℝ), MeasurableSet E → ∫ p in E, h p ∂μS = 0 := by
  let M_R : Set (Set ℝ) := {A : Set ℝ | MeasurableSet A}
  let C : Set (Set (ℝ × ℝ)) := Set.image2 (· ×ˢ ·) M_R M_R
  have hM_gen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom M_R :=
    MeasurableSpace.generateFrom_measurableSet.symm
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) = MeasurableSpace.generateFrom C := by
    have hA : IsCountablySpanning M_R :=
      ⟨fun _ => Set.univ, fun _ => Set.mem_ofPred.2 MeasurableSet.univ,
        Set.iUnion_const Set.univ⟩
    have hprod := generateFrom_prod_eq hA hA
    rwa [← hM_gen] at hprod
  have hpi : IsPiSystem C := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
    have hA₁' : MeasurableSet A₁ := hA₁
    have hA₂' : MeasurableSet A₂ := hA₂
    have hB₁' : MeasurableSet B₁ := hB₁
    have hB₂' : MeasurableSet B₂ := hB₂
    rw [Set.prod_inter_prod]
    exact ⟨A₁ ∩ A₂, hA₁'.inter hA₂', B₁ ∩ B₂, hB₁'.inter hB₂', rfl⟩
  intro E hE
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ E hE
  · simp
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A B hA hB
  · intro t ht ht0
    have hsplit : ∫ p in t, h p ∂μS + ∫ p in tᶜ, h p ∂μS = ∫ p, h p ∂μS :=
      integral_add_compl ht hh
    have huniv : ∫ p, h p ∂μS = 0 := by
      have := hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
      simpa [Set.univ_prod_univ] using this
    rw [ht0, zero_add, huniv] at hsplit
    exact hsplit
  · intro f hd hf h0
    have hsum := integral_iUnion hf hd hh.integrableOn
    rw [hsum]
    simp [h0]

private lemma factor_of_det_zero {n : ℕ} {K : ℝ × ℝ → ℂ} (hK : MemLp K ⊤ μS)
    (hdet : ∀ (ψ φ : Fin (n + 1) → Lp ℂ 1 μI),
      Matrix.det (fun i j : Fin (n + 1) =>
        ∫ p, K p * (prodLp (ψ i) (φ j) : ℝ × ℝ → ℂ) p ∂μS) = 0) :
    ∃ f g : Fin n → ℝ → ℂ, Admissible f g ∧
      K =ᵐ[μS] fun p => ∑ i, f i p.1 * g i p.2 := by
  let T : Lp ℂ 1 μI →L[ℂ] Lp ℂ ⊤ μI := integralOp K hK
  let W : Submodule ℂ (Lp ℂ ⊤ μI) := LinearMap.range T.toLinearMap
  have hno_indep : ∀ h : Fin (n + 1) → W, ¬ LinearIndependent ℂ h := by
    intro h hli
    choose φ hφ using fun j : Fin (n + 1) => (h j).2
    let Ψ : Lp ℂ 1 μI →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
      { toFun := fun ψ j => ∫ x, ψ x * ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) x ∂μI
        map_add' := fun ψ₁ ψ₂ => by
          ext j
          simp only [Pi.add_apply]
          have hmem : MemLp ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) ⊤ μI := Lp.memLp _
          have hae : (fun x => (ψ₁ + ψ₂) x * ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) x) =ᵐ[μI]
              fun x => ψ₁ x * ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) x + ψ₂ x * ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) x := by
            filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with x hx
            rw [hx, Pi.add_apply, add_mul]
          rw [integral_congr_ae hae, integral_add
            ((integrable_mul_of_memLp_top μI hmem ψ₁).congr (by filter_upwards with x; ring))
            ((integrable_mul_of_memLp_top μI hmem ψ₂).congr (by filter_upwards with x; ring))]
        map_smul' := fun c ψ => by
          ext j
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          have hae : (fun x => (c • ψ) x * ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) x) =ᵐ[μI]
              fun x => c * (ψ x * ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) x) := by
            filter_upwards [Lp.coeFn_smul c ψ] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul]; ring
          rw [integral_congr_ae hae, integral_const_mul] }
    have hsurj : Function.Surjective Ψ := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      have hlt : LinearMap.range Ψ < ⊤ := lt_top_iff_ne_top.2 hne
      obtain ⟨α, hα_ne, hα_ker⟩ := (LinearMap.range Ψ).exists_le_ker_of_lt_top hlt
      let c : Fin (n + 1) → ℂ := fun j => α (Pi.single j 1)
      have hc_ne : ∃ j, c j ≠ 0 := by
        by_contra hall; push Not at hall
        apply hα_ne
        refine LinearMap.ext fun v => ?_
        have hv : v = ∑ j, v j • Pi.single j (1 : ℂ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hv, map_sum]
        simp [c, hall]
      let H_lp : Lp ℂ ⊤ μI := ∑ j, c j • (h j : Lp ℂ ⊤ μI)
      have hH_zero : ∀ E : Set ℝ, MeasurableSet E → ∫ x in E, (H_lp : ℝ → ℂ) x ∂μI = 0 := by
        intro E hE
        let ψE : Lp ℂ 1 μI := indicatorConstLp 1 hE (measure_ne_top μI E) 1
        have h0 : α (Ψ ψE) = 0 := hα_ker (LinearMap.mem_range_self Ψ ψE)
        have hα_expand : α (Ψ ψE) = ∑ j, c j * Ψ ψE j := by
          have hv : Ψ ψE = ∑ j, Ψ ψE j • Pi.single j (1 : ℂ) := by
            ext k; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv]
          rw [map_sum]
          simp [c, smul_eq_mul, mul_comm]
        rw [hα_expand] at h0
        have hsum_int : ∑ j, c j * Ψ ψE j = ∫ x in E, (H_lp : ℝ → ℂ) x ∂μI := by
          have hterm : ∀ j : Fin (n + 1), c j * Ψ ψE j =
              ∫ x in E, ((c j • (h j : Lp ℂ ⊤ μI) : Lp ℂ ⊤ μI) : ℝ → ℂ) x ∂μI := by
            intro j
            change c j * ∫ x, (ψE : ℝ → ℂ) x * ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) x ∂μI = _
            rw [← integral_const_mul]
            have hae : (fun x => c j * ((ψE : ℝ → ℂ) x * ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) x)) =ᵐ[μI]
                E.indicator (fun x => ((c j • (h j : Lp ℂ ⊤ μI) : Lp ℂ ⊤ μI) : ℝ → ℂ) x) := by
              filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μI) (hs := hE)
                (hμs := measure_ne_top μI E) (c := (1 : ℂ)),
                Lp.coeFn_smul (c j) (h j : Lp ℂ ⊤ μI)] with x hx1 hx2
              by_cases hxE : x ∈ E <;> simp [ψE, hxE, hx1, hx2]
            rw [integral_congr_ae hae, integral_indicator hE]
          simp_rw [hterm]
          rw [← integral_finsetSum]
          · refine setIntegral_congr_ae hE ?_
            have hae_sum : (H_lp : ℝ → ℂ) =ᵐ[μI]
                fun x => ∑ j, ((c j • (h j : Lp ℂ ⊤ μI) : Lp ℂ ⊤ μI) : ℝ → ℂ) x :=
              lp_coeFn_finset_sum Finset.univ (fun j => c j • (h j : Lp ℂ ⊤ μI))
            filter_upwards [hae_sum] with x hx _
            exact hx.symm
          · intro j _
            exact ((Lp.memLp (c j • (h j : Lp ℂ ⊤ μI))).integrable le_top).integrableOn
        rw [← hsum_int]; exact h0
      have hH_ae : (H_lp : ℝ → ℂ) =ᵐ[μI] 0 := by
        refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero
          ((Lp.memLp H_lp).integrable le_top) fun E hE _ => hH_zero E hE
      have hH_eq0 : H_lp = 0 := Lp.ext_iff.2 (hH_ae.trans (Lp.coeFn_zero ℂ ⊤ μI).symm)
      have hW_eq0 : ∑ j, c j • h j = 0 := by
        apply Subtype.ext
        simpa [H_lp] using hH_eq0
      have hc0 := Fintype.linearIndependent_iff.1 hli c hW_eq0
      rcases hc_ne with ⟨j, hj⟩
      exact hj (hc0 j)
    choose ψ hψ using fun i : Fin (n + 1) => hsurj (Pi.single i 1)
    have hmat : (fun i j : Fin (n + 1) =>
        ∫ p, K p * (prodLp (ψ i) (φ j) : ℝ × ℝ → ℂ) p ∂μS) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      ext i j
      rw [integral_ker_prodLp hK (ψ i) (φ j)]
      have hTj : ((h j : Lp ℂ ⊤ μI) : ℝ → ℂ) =ᵐ[μI] fun x => ∫ y, K (x, y) * φ j y ∂μI := by
        have h1 : (h j : Lp ℂ ⊤ μI) = T (φ j) := (hφ j).symm
        rw [h1]
        exact (integralOp_memLp_top hK (φ j)).1.coeFn_toLp
      have heq_int : ∫ x, ψ i x * (∫ y, K (x, y) * φ j y ∂μI) ∂μI = Ψ (ψ i) j := by
        refine integral_congr_ae ?_
        filter_upwards [hTj] with x hx
        rw [hx]
      rw [heq_int, hψ i]
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    have h0 := hdet ψ φ
    rw [hmat, Matrix.det_one] at h0
    exact one_ne_zero h0
  let b0 := Module.Basis.ofVectorSpace ℂ W
  let ι := Module.Basis.ofVectorSpaceIndex ℂ W
  have hfin_ι : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let emb : ℕ ↪ ι := Infinite.natEmbedding ι
    have hli : LinearIndependent ℂ (fun i : Fin (n + 1) => b0 (emb i.val)) :=
      b0.linearIndependent.comp (fun i : Fin (n + 1) => emb i.val)
        (fun i j hij => Fin.ext (emb.injective hij))
    exact hno_indep _ hli
  let : Fintype ι := Fintype.ofFinite ι
  have hcard_le : Fintype.card ι ≤ n := by
    by_contra hgt; push Not at hgt
    let e := Fintype.equivFin ι
    let emb : Fin (n + 1) → ι := fun i => e.symm ⟨i.val, lt_of_lt_of_le i.isLt hgt⟩
    have hli : LinearIndependent ℂ (fun i : Fin (n + 1) => b0 (emb i)) :=
      b0.linearIndependent.comp emb fun i j hij => by
        have h1 : (⟨i.val, lt_of_lt_of_le i.isLt hgt⟩ : Fin (Fintype.card ι)) =
            ⟨j.val, lt_of_lt_of_le j.isLt hgt⟩ := e.symm.injective hij
        exact Fin.ext (by simpa using congrArg Fin.val h1)
    exact hno_indep _ hli
  let r : ℕ := Fintype.card ι
  let b : Module.Basis (Fin r) ℂ W := b0.reindex (Fintype.equivFin ι)
  have : FiniteDimensional ℂ W := Module.Finite.of_basis b
  let T_cod : Lp ℂ 1 μI →L[ℂ] W := T.codRestrict W (fun φ => LinearMap.mem_range_self T.toLinearMap φ)
  let Λ : Fin r → StrongDual ℂ (Lp ℂ 1 μI) := fun i =>
    ((b.coord i).toContinuousLinearMap).comp T_cod
  choose g₀ hg₀_mem _ hg₀_eq using fun i : Fin r => L1_dual_repr μI (Λ i)
  let f : Fin n → ℝ → ℂ := fun i =>
    if h : i.val < r then ((b ⟨i.val, h⟩ : Lp ℂ ⊤ μI) : ℝ → ℂ) else 0
  let g : Fin n → ℝ → ℂ := fun i =>
    if h : i.val < r then g₀ ⟨i.val, h⟩ else 0
  have hadm : Admissible f g := by
    intro i
    dsimp only [f, g]
    split_ifs with h
    · exact ⟨Lp.memLp _, hg₀_mem ⟨i.val, h⟩⟩
    · exact ⟨MemLp.zero, MemLp.zero⟩
  have hsum_mem : MemLp (fun p : ℝ × ℝ => ∑ i : Fin n, f i p.1 * g i p.2) ⊤ μS := by
    refine memLp_finsetSum Finset.univ fun i _ => ?_
    rw [μS_eq_prod]
    exact memLp_top_mul_prod (hadm i).1 (hadm i).2
  have hrect : ∀ (A B : Set ℝ), MeasurableSet A → MeasurableSet B →
      ∫ p in A ×ˢ B, (K p - ∑ i : Fin n, f i p.1 * g i p.2) ∂μS = 0 := by
    intro A B hA hB
    let ψA : Lp ℂ 1 μI := indicatorConstLp 1 hA (measure_ne_top μI A) 1
    let φB : Lp ℂ 1 μI := indicatorConstLp 1 hB (measure_ne_top μI B) 1
    have hLHS : ∫ p in A ×ˢ B, K p ∂μS = ∫ x, ψA x * (∫ y, K (x, y) * φB y ∂μI) ∂μI := by
      rw [← integral_ker_prodLp hK ψA φB, ← integral_indicator (hA.prod hB)]
      refine integral_congr_ae ?_
      have hprod_ae : (prodLp ψA φB : ℝ × ℝ → ℂ) =ᵐ[μS] (A ×ˢ B).indicator (fun _ => (1 : ℂ)) := by
        have h1 := prodLp_coeFn ψA φB
        have hA_ae := indicatorConstLp_coeFn (p := 1) (μ := μI) (hs := hA) (hμs := measure_ne_top μI A) (c := (1 : ℂ))
        have hB_ae := indicatorConstLp_coeFn (p := 1) (μ := μI) (hs := hB) (hμs := measure_ne_top μI B) (c := (1 : ℂ))
        have hAB : ∀ᵐ p : ℝ × ℝ ∂μS,
            (ψA : ℝ → ℂ) p.1 = A.indicator (fun _ => (1 : ℂ)) p.1 ∧
            (φB : ℝ → ℂ) p.2 = B.indicator (fun _ => (1 : ℂ)) p.2 := by
          rw [μS_eq_prod]
          exact (Measure.QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hA_ae).and
            (Measure.QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hB_ae)
        filter_upwards [h1, hAB] with p hp ⟨hpA, hpB⟩
        rw [hp, hpA, hpB]
        by_cases h1A : p.1 ∈ A <;> by_cases h2B : p.2 ∈ B <;> simp [Set.mem_prod, h1A, h2B]
      filter_upwards [hprod_ae] with p hp
      rw [hp]
      by_cases hpAB : p ∈ A ×ˢ B <;> simp [hpAB]
    have hT_exp : T φB = ∑ k : Fin r, (Λ k φB) • (b k : Lp ℂ ⊤ μI) := by
      have hrepr : T_cod φB = ∑ k : Fin r, (Λ k φB) • b k := (b.sum_repr (T_cod φB)).symm
      have hval := congrArg Subtype.val hrepr
      simpa [T_cod, Submodule.coe_sum] using hval
    have hLHS2 : ∫ x, ψA x * (∫ y, K (x, y) * φB y ∂μI) ∂μI =
        ∑ k : Fin r, (∫ x in A, ((b k : Lp ℂ ⊤ μI) : ℝ → ℂ) x ∂μI) * (∫ y in B, g₀ k y ∂μI) := by
      have hae_smul : ∀ᵐ x ∂μI, ∀ k : Fin r,
          ((Λ k φB • (b k : Lp ℂ ⊤ μI) : Lp ℂ ⊤ μI) : ℝ → ℂ) x =
            (Λ k φB) * ((b k : Lp ℂ ⊤ μI) : ℝ → ℂ) x := by
        rw [ae_all_iff]
        intro k
        filter_upwards [Lp.coeFn_smul (Λ k φB) (b k : Lp ℂ ⊤ μI)] with x hx
        simpa [Pi.smul_apply, smul_eq_mul] using hx
      have hae_T : (fun x => ∫ y, K (x, y) * φB y ∂μI) =ᵐ[μI]
          fun x => ∑ k : Fin r, (Λ k φB) * ((b k : Lp ℂ ⊤ μI) : ℝ → ℂ) x := by
        have h1 := (integralOp_memLp_top hK φB).1.coeFn_toLp.symm
        change (fun x => ∫ y, K (x, y) * φB y ∂μI) =ᵐ[μI] (T φB : ℝ → ℂ) at h1
        rw [hT_exp] at h1
        have h2 := lp_coeFn_finset_sum Finset.univ
          (fun k : Fin r => (Λ k φB) • (b k : Lp ℂ ⊤ μI))
        filter_upwards [h1, h2, hae_smul] with x hx1 hx2 hx3
        rw [hx1, hx2]
        exact Finset.sum_congr rfl fun k _ => hx3 k
      have hae_prod : (fun x => ψA x * (∫ y, K (x, y) * φB y ∂μI)) =ᵐ[μI]
          fun x => ∑ k : Fin r, A.indicator (fun z => (Λ k φB) * ((b k : Lp ℂ ⊤ μI) : ℝ → ℂ) z) x := by
        filter_upwards [hae_T,
          indicatorConstLp_coeFn (p := 1) (μ := μI) (hs := hA) (hμs := measure_ne_top μI A) (c := (1 : ℂ))]
          with x hx1 hx2
        rw [hx1, hx2]
        by_cases hxA : x ∈ A
        · simp [Set.indicator_of_mem hxA]
        · simp [Set.indicator_of_notMem hxA]
      rw [integral_congr_ae hae_prod, integral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_indicator hA, integral_const_mul, mul_comm]
        congr 1
        rw [hg₀_eq k φB]
        have hae_B : (fun y => g₀ k y * (φB : ℝ → ℂ) y) =ᵐ[μI] B.indicator (g₀ k) := by
          filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := μI) (hs := hB)
            (hμs := measure_ne_top μI B) (c := (1 : ℂ))] with y hy
          rw [hy]
          by_cases hyB : y ∈ B <;> simp [hyB]
        rw [integral_congr_ae hae_B, integral_indicator hB]
      · intro k _
        exact (((Lp.memLp (b k : Lp ℂ ⊤ μI)).integrable le_top).const_mul _).indicator hA
    have hRHS : ∫ p in A ×ˢ B, (∑ i : Fin n, f i p.1 * g i p.2) ∂μS =
        ∑ k : Fin r, (∫ x in A, ((b k : Lp ℂ ⊤ μI) : ℝ → ℂ) x ∂μI) * (∫ y in B, g₀ k y ∂μI) := by
      rw [integral_finsetSum]
      · have hterm : ∀ i : Fin n,
            ∫ p in A ×ˢ B, f i p.1 * g i p.2 ∂μS =
              (∫ x in A, f i x ∂μI) * (∫ y in B, g i y ∂μI) := by
          intro i
          rw [μS_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod_mul]
        simp_rw [hterm]
        have hsplit : ∑ i : Fin n, (∫ x in A, f i x ∂μI) * (∫ y in B, g i y ∂μI) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r),
              (∫ x in A, f i x ∂μI) * (∫ y in B, g i y ∂μI) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          have hf0 : f i = 0 := by simp [f, not_lt.2 hi]
          simp [hf0]
        rw [hsplit]
        refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hcard_le⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
          (fun i hi => ?_)
        have hik : i.val < r := (Finset.mem_filter.1 hi).2
        simp [f, g, dif_pos hik]
      · intro i _
        rw [μS_eq_prod]
        exact (((hadm i).1.integrable le_top).mul_prod ((hadm i).2.integrable le_top)).integrableOn
    rw [integral_sub (hK.integrable le_top).integrableOn (hsum_mem.integrable le_top).integrableOn,
      hLHS, hLHS2, hRHS, sub_self]
  have hdiff_int : Integrable (fun p : ℝ × ℝ => K p - ∑ i : Fin n, f i p.1 * g i p.2) μS :=
    (hK.integrable le_top).sub (hsum_mem.integrable le_top)
  have hall := setIntegral_eq_of_rectangles hdiff_int hrect
  have hae0 : (fun p : ℝ × ℝ => K p - ∑ i : Fin n, f i p.1 * g i p.2) =ᵐ[μS] 0 :=
    Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hdiff_int fun E hE _ => hall E hE
  refine ⟨f, g, hadm, ?_⟩
  filter_upwards [hae0] with p hp
  exact sub_eq_zero.1 hp

/-! ### Part 3: Banach-Alaoglu and main theorem -/

private lemma memLp_top_of_continuousOn_square {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    MemLp F ⊤ μS := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hF
  have hmeas : AEStronglyMeasurable F μS := hF.aestronglyMeasurable hS_meas
  refine MemLp.of_bound hmeas C ?_
  rw [μS, ae_restrict_iff' hS_meas]
  exact Filter.Eventually.of_forall fun p hp => hC p hp

private lemma adm_sum_memLp_top {n : ℕ} {f g : Fin n → ℝ → ℂ} (h : Admissible f g) :
    MemLp (fun p : ℝ × ℝ => ∑ i : Fin n, f i p.1 * g i p.2) ⊤ μS := by
  refine memLp_finsetSum Finset.univ fun i _ => ?_
  rw [μS_eq_prod]
  exact memLp_top_mul_prod (h i).1 (h i).2

theorem main_proof : ∀ (n : ℕ) (F : ℝ × ℝ → ℂ),
    ContinuousOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
    ∃ f g : Fin n → ℝ → ℂ, Admissible f g ∧
      ∀ f' g' : Fin n → ℝ → ℂ, Admissible f' g' → err F f g ≤ err F f' g' := by
  intro n F hF
  have hF_mem : MemLp F ⊤ μS := memLp_top_of_continuousOn_square hF
  let E_set : Set ℝ≥0∞ := {e | ∃ f g : Fin n → ℝ → ℂ, Admissible f g ∧ err F f g = e}
  let d_e : ℝ≥0∞ := sInf E_set
  have hzero_adm : Admissible (fun (_ : Fin n) (_ : ℝ) => (0 : ℂ)) (fun (_ : Fin n) (_ : ℝ) => (0 : ℂ)) :=
    fun _ => ⟨MemLp.zero, MemLp.zero⟩
  have hE_nonempty : E_set.Nonempty := ⟨eLpNorm F ⊤ μS, _, _, hzero_adm, by simp [err]⟩
  have hd_le_F : d_e ≤ eLpNorm F ⊤ μS := sInf_le ⟨_, _, hzero_adm, by simp [err]⟩
  have hd_ne_top : d_e ≠ ⊤ := ne_top_of_le_ne_top hF_mem.eLpNorm_lt_top.ne hd_le_F
  let d : ℝ := d_e.toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hd_ofReal : ENNReal.ofReal d = d_e := ENNReal.ofReal_toReal hd_ne_top
  have hex_seq : ∀ k : ℕ, ∃ f g : Fin n → ℝ → ℂ, Admissible f g ∧
      err F f g ≤ d_e + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hlt : d_e < d_e + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
        ENNReal.ofReal_pos.2 (by positivity)
      exact ENNReal.lt_add_right hd_ne_top hpos.ne'
    obtain ⟨e, ⟨f, g, hadm, rfl⟩, he_lt⟩ := exists_lt_of_csInf_lt hE_nonempty hlt
    exact ⟨f, g, hadm, he_lt.le⟩
  choose fk gk hfk_adm hfk_err using hex_seq
  let LF : StrongDual ℂ (Lp ℂ 1 μS) := dualOfMemLpTop μS F hF_mem
  let Kk : ℕ → ℝ × ℝ → ℂ := fun k p => ∑ i : Fin n, fk k i p.1 * gk k i p.2
  have hKk_mem : ∀ k, MemLp (Kk k) ⊤ μS := fun k => adm_sum_memLp_top (hfk_adm k)
  let Lk : ℕ → StrongDual ℂ (Lp ℂ 1 μS) := fun k => dualOfMemLpTop μS (Kk k) (hKk_mem k)
  have hdiff_bound : ∀ k : ℕ, ‖LF - Lk k‖ ≤ d + 1 / ((k : ℝ) + 1) := by
    intro k
    have hsub_eq : LF - Lk k = dualOfMemLpTop μS (fun p => F p - Kk k p) (hF_mem.sub (hKk_mem k)) := by
      ext h
      change ∫ p, F p * h p ∂μS - ∫ p, Kk k p * h p ∂μS = ∫ p, (F p - Kk k p) * h p ∂μS
      rw [← integral_sub (integrable_mul_of_memLp_top μS hF_mem h)
        (integrable_mul_of_memLp_top μS (hKk_mem k) h)]
      congr 1; ext p; ring
    rw [hsub_eq]
    have hle1 := norm_dualOfMemLpTop_le μS (fun p => F p - Kk k p) (hF_mem.sub (hKk_mem k))
    have hle2 : (eLpNorm (fun p => F p - Kk k p) ⊤ μS).toReal ≤ d + 1 / ((k : ℝ) + 1) := by
      have h1 : err F (fk k) (gk k) ≤ d_e + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := hfk_err k
      have hne : d_e + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨hd_ne_top, ENNReal.ofReal_ne_top⟩
      have h2 := ENNReal.toReal_mono hne h1
      rw [ENNReal.toReal_add hd_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h2
      exact h2
    exact hle1.trans hle2
  let R : ℝ := ‖LF‖ + d + 1
  have hLk_ball : ∀ k : ℕ, Lk k ∈ Metric.closedBall (0 : StrongDual ℂ (Lp ℂ 1 μS)) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : ‖Lk k‖ ≤ ‖LF‖ + ‖LF - Lk k‖ := by
      have := norm_sub_le LF (LF - Lk k)
      simpa using this
    linarith [hdiff_bound k]
  let seqW : ℕ → WeakDual ℂ (Lp ℂ 1 μS) := fun k => StrongDual.toWeakDual (Lk k)
  let B_w : Set (WeakDual ℂ (Lp ℂ 1 μS)) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R
  have hB_comp : IsCompact B_w := WeakDual.isCompact_closedBall 0 R
  have hmem_B : Filter.map seqW atTop ≤ 𝓟 B_w := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun k => hLk_ball k
  obtain ⟨Λw, _, hcl⟩ := hB_comp.exists_clusterPt hmem_B
  let Λ : StrongDual ℂ (Lp ℂ 1 μS) := WeakDual.toStrongDual Λw
  have hΛ_diff_norm : ‖LF - Λ‖ ≤ d := by
    refine ContinuousLinearMap.opNorm_le_bound _ hd_nn fun h => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (‖h‖ + 1) by positivity)
    let S_cl : Set (WeakDual ℂ (Lp ℂ 1 μS)) := {L | ‖LF h - L h‖ ≤ (d + ε / (‖h‖ + 1)) * ‖h‖}
    have hS_closed : IsClosed S_cl := by
      refine isClosed_le ?_ continuous_const
      exact (continuous_const.sub (WeakDual.eval_continuous h)).norm
    have hS_ev : ∀ᶠ k : ℕ in atTop, seqW k ∈ S_cl := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun k hk => ?_⟩
      change ‖LF h - Lk k h‖ ≤ (d + ε / (‖h‖ + 1)) * ‖h‖
      have h1 : ‖LF h - Lk k h‖ = ‖(LF - Lk k) h‖ := rfl
      rw [h1]
      have h2 := (LF - Lk k).le_opNorm h
      have h3 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have h4 : ‖LF - Lk k‖ ≤ d + ε / (‖h‖ + 1) := by linarith [hdiff_bound k]
      exact h2.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg h))
    have hΛ_in : Λw ∈ S_cl := by
      rw [← hS_closed.closure_eq, mem_closure_iff_clusterPt]
      exact hcl.mono (Filter.le_principal_iff.2 hS_ev)
    have hΛ_le : ‖(LF - Λ) h‖ ≤ (d + ε / (‖h‖ + 1)) * ‖h‖ := hΛ_in
    have hdiv : ε / (‖h‖ + 1) * ‖h‖ ≤ ε := by
      have hpos : 0 < ‖h‖ + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [norm_nonneg h]
    linarith
  have hΛ_det : ∀ (ψ φ : Fin (n + 1) → Lp ℂ 1 μI),
      Matrix.det (fun i j : Fin (n + 1) => Λ (prodLp (ψ i) (φ j))) = 0 := by
    intro ψ φ
    let detFn : WeakDual ℂ (Lp ℂ 1 μS) → ℂ := fun L =>
      Matrix.det (fun i j : Fin (n + 1) => L (prodLp (ψ i) (φ j)))
    have hdet_cont : Continuous detFn := by
      have hmat_cont : Continuous (fun (L : WeakDual ℂ (Lp ℂ 1 μS)) =>
          (fun i j : Fin (n + 1) => L (prodLp (ψ i) (φ j)))) :=
        continuous_pi fun i => continuous_pi fun j => WeakDual.eval_continuous (prodLp (ψ i) (φ j))
      exact Continuous.matrix_det hmat_cont
    have hdet_zero_seq : ∀ k : ℕ, detFn (seqW k) = 0 := by
      intro k
      let A : Matrix (Fin (n + 1)) (Fin n) ℂ := fun i r => ∫ x, fk k r x * ψ i x ∂μI
      let B : Matrix (Fin n) (Fin (n + 1)) ℂ := fun r j => ∫ y, gk k r y * φ j y ∂μI
      have hmat_eq : (fun i j : Fin (n + 1) => Lk k (prodLp (ψ i) (φ j))) = A * B := by
        ext i j
        change ∫ p, (∑ r : Fin n, fk k r p.1 * gk k r p.2) * (prodLp (ψ i) (φ j) : ℝ × ℝ → ℂ) p ∂μS = _
        have hae : (fun p : ℝ × ℝ =>
            (∑ r : Fin n, fk k r p.1 * gk k r p.2) * (prodLp (ψ i) (φ j) : ℝ × ℝ → ℂ) p) =ᵐ[μS]
            fun p => ∑ r : Fin n, (fk k r p.1 * ψ i p.1) * (gk k r p.2 * φ j p.2) := by
          filter_upwards [prodLp_coeFn (ψ i) (φ j)] with p hp
          rw [hp, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [integral_congr_ae hae, integral_finsetSum]
        · simp only [A, B]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [μS_eq_prod]
          exact MeasureTheory.integral_prod_mul (fun x => fk k r x * ψ i x) (fun y => gk k r y * φ j y)
        · intro r _
          rw [μS_eq_prod]
          exact (integrable_mul_of_memLp_top μI (hfk_adm k r).1 (ψ i)).mul_prod
            (integrable_mul_of_memLp_top μI (hfk_adm k r).2 (φ j))
      change Matrix.det (fun i j : Fin (n + 1) => Lk k (prodLp (ψ i) (φ j))) = 0
      rw [hmat_eq]
      exact det_rank_le_zero A B
    have hclosed : IsClosed {L : WeakDual ℂ (Lp ℂ 1 μS) | detFn L = 0} :=
      isClosed_eq hdet_cont continuous_const
    have hev : ∀ᶠ k : ℕ in atTop, seqW k ∈ {L : WeakDual ℂ (Lp ℂ 1 μS) | detFn L = 0} :=
      Filter.Eventually.of_forall hdet_zero_seq
    have hmem : Λw ∈ {L : WeakDual ℂ (Lp ℂ 1 μS) | detFn L = 0} := by
      rw [← hclosed.closure_eq, mem_closure_iff_clusterPt]
      exact hcl.mono (Filter.le_principal_iff.2 hev)
    exact hmem
  obtain ⟨K, hK_mem, _, hK_repr⟩ := L1_dual_repr μS Λ
  have hK_det : ∀ (ψ φ : Fin (n + 1) → Lp ℂ 1 μI),
      Matrix.det (fun i j : Fin (n + 1) =>
        ∫ p, K p * (prodLp (ψ i) (φ j) : ℝ × ℝ → ℂ) p ∂μS) = 0 := by
    intro ψ φ
    have := hΛ_det ψ φ
    simpa only [hK_repr] using this
  obtain ⟨f, g, hadm, hK_ae⟩ := factor_of_det_zero hK_mem hK_det
  refine ⟨f, g, hadm, fun f' g' hadm' => ?_⟩
  have herr_eq : err F f g = eLpNorm (fun p => F p - K p) ⊤ μS := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hK_ae] with p hp
    rw [hp]
  have herr_le_d : eLpNorm (fun p => F p - K p) ⊤ μS ≤ d_e := by
    rw [← hd_ofReal]
    refine eLpNorm_le_of_dual_bound μS (hF_mem.sub hK_mem) hd_nn fun h => ?_
    change ‖∫ p, (F p - K p) * h p ∂μS‖ ≤ d * ‖h‖
    have hint : ∫ p, (F p - K p) * h p ∂μS = (LF - Λ) h := by
      change ∫ p, (F p - K p) * h p ∂μS = ∫ p, F p * h p ∂μS - Λ h
      rw [hK_repr h, ← integral_sub (integrable_mul_of_memLp_top μS hF_mem h)
        (integrable_mul_of_memLp_top μS hK_mem h)]
      congr 1; ext p; ring
    rw [hint]
    exact ((LF - Λ).le_opNorm h).trans (mul_le_mul_of_nonneg_right hΛ_diff_norm (norm_nonneg h))
  rw [herr_eq]
  exact herr_le_d.trans (sInf_le ⟨f', g', hadm', rfl⟩)

end Mo163888Work

theorem OMA.solution : type_of% @OMA.S_mo_163888.main :=
  Mo163888Work.main_proof
