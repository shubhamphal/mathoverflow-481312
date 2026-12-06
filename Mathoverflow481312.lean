module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

namespace Mathoverflow481312

/-- A topological dynamical system `(X, T)` is minimal when `Set.univ` is the only nonempty
closed subset `A` satisfying `Set.MapsTo T A A`. -/
def IsMinimalSystem {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ A : Set X, IsClosed A → A.Nonempty → T '' A ⊆ A → A = Set.univ

/-- The set `Gen(mu)` of Birkhoff generic points of `mu` under `T`. -/
def genericPoints {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : X → X)
    (μ : MeasureTheory.Measure X) : Set X :=
  {x | ∀ f : C(X, ℝ), Filter.Tendsto (fun N : ℕ => birkhoffAverage ℝ T (fun y => f y) N x)
    Filter.atTop (nhds (∫ y, f y ∂μ))}

/-- A subset of a topological space is `F_sigma` when it is a countable union of closed sets. -/
def IsFSigma {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

/-- A subset of a topological space is `F_{sigma delta}` when it is a countable intersection of
`F_sigma` sets. -/
def IsFSigmaDelta {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ G : ℕ → Set X, (∀ n, IsFSigma (G n)) ∧ s = ⋂ n, G n

/-- The shift-invariance condition `mu.map T = mu` for a Borel probability measure. -/
def IsInvariantProb {X : Type*} [MeasurableSpace X] (T : X → X)
    (μ : MeasureTheory.Measure X) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ μ.map T = μ

section GeneralTheory

open scoped ENNReal
open Filter MeasureTheory Set Topology

private theorem birkhoffSum_shift_diff {X : Type*} (T : X → X) (g : X → ℝ) (N : ℕ) (x : X) :
    birkhoffSum T g N (T x) - birkhoffSum T g N x = g (T^[N] x) - g x :=
  birkhoffSum_apply_sub_birkhoffSum T g N x

private theorem birkhoffAverage_shift_bound {X : Type*} (T : X → X) (g : X → ℝ) {B : ℝ}
    (hB : ∀ y, |g y| ≤ B) {N : ℕ} (hN : 0 < N) (x : X) :
    |birkhoffAverage ℝ T g N (T x) - birkhoffAverage ℝ T g N x| ≤ 2 * B / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub,
    birkhoffSum_shift_diff, abs_mul, abs_of_pos (inv_pos.mpr hNr), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hNr.le
  have h1 : |g (T^[N] x)| ≤ B := hB (T^[N] x)
  have h2 : |g x| ≤ B := hB x
  have h3 : |g (T^[N] x) - g x| ≤ |g (T^[N] x)| + |g x| := abs_sub _ _
  linarith

private theorem birkhoffAverage_iterate_bound {X : Type*} (T : X → X) (g : X → ℝ) {B : ℝ}
    (hB : ∀ y, |g y| ≤ B) (k : ℕ) {N : ℕ} (hN : 0 < N) (x : X) :
    |birkhoffAverage ℝ T g N (T^[k] x) - birkhoffAverage ℝ T g N x| ≤
      2 * (k : ℝ) * B / (N : ℝ) := by
  induction k with
  | zero =>
    have hB0 : 0 ≤ B := (abs_nonneg (g x)).trans (hB x)
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hstep := birkhoffAverage_shift_bound T g hB hN (T^[m] x)
    have htri : |birkhoffAverage ℝ T g N (T (T^[m] x)) - birkhoffAverage ℝ T g N x| ≤
        |birkhoffAverage ℝ T g N (T (T^[m] x)) - birkhoffAverage ℝ T g N (T^[m] x)| +
        |birkhoffAverage ℝ T g N (T^[m] x) - birkhoffAverage ℝ T g N x| :=
      abs_sub_le _ _ _
    have heq : 2 * B / (N : ℝ) + 2 * (m : ℝ) * B / (N : ℝ) =
        2 * ((m + 1 : ℕ) : ℝ) * B / (N : ℝ) := by
      rw [Nat.cast_succ, ← add_div]
      ring
    linarith

private theorem tendsto_birkhoffAverage_shift_iff {X : Type*} (T : X → X) (g : X → ℝ) {B : ℝ}
    (hB : ∀ y, |g y| ≤ B) (c : ℝ) (x : X) :
    Tendsto (fun N : ℕ => birkhoffAverage ℝ T g N (T x)) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ => birkhoffAverage ℝ T g N x) atTop (𝓝 c) := by
  have hdiff : Tendsto (fun N : ℕ => birkhoffAverage ℝ T g N (T x) - birkhoffAverage ℝ T g N x)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun N : ℕ => 2 * B / (N : ℝ)) atTop (𝓝 0)))
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Real.norm_eq_abs]
    exact birkhoffAverage_shift_bound T g hB hN x
  constructor
  · intro h
    have hsub := h.sub hdiff
    simpa [sub_sub_cancel] using hsub
  · intro h
    have hadd := h.add hdiff
    simpa [add_sub_cancel] using hadd

private theorem continuousMap_abs_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y : X, |f y| ≤ B :=
  ⟨‖f‖, norm_nonneg f, fun y => ContinuousMap.norm_coe_le_norm f y⟩

/-- Complete invariance of `genericPoints`: `T x in Gen(mu)` if and only if `x in Gen(mu)`. -/
theorem genericPoints_shift_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (T : X → X) (μ : Measure X) (x : X) :
    T x ∈ genericPoints T μ ↔ x ∈ genericPoints T μ := by
  constructor <;> intro hx f
  · obtain ⟨B, _, hB⟩ := continuousMap_abs_bound f
    exact (tendsto_birkhoffAverage_shift_iff T (fun y => f y) hB _ x).mp (hx f)
  · obtain ⟨B, _, hB⟩ := continuousMap_abs_bound f
    exact (tendsto_birkhoffAverage_shift_iff T (fun y => f y) hB _ x).mpr (hx f)

private theorem genericPoints_iterate_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (T : X → X) (μ : Measure X) (k : ℕ) (x : X) :
    T^[k] x ∈ genericPoints T μ ↔ x ∈ genericPoints T μ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', genericPoints_shift_iff, ih]

private theorem isMinimal_orbit_dense {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) (hmin : IsMinimalSystem T) (x : X) :
    Dense (range (fun n : ℕ => T^[n] x)) := by
  rw [dense_iff_closure_eq]
  refine hmin (closure (range (fun n : ℕ => T^[n] x))) isClosed_closure
    (closure_nonempty_iff.mpr ⟨x, 0, rfl⟩) ?_
  have himg : T '' range (fun n : ℕ => T^[n] x) ⊆ range (fun n : ℕ => T^[n] x) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩
  exact (image_closure_subset_closure_image hT).trans (closure_mono himg)

private theorem isMinimal_surjective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] {T : X → X} (hT : Continuous T) (hmin : IsMinimalSystem T) :
    Function.Surjective T := by
  have hcl : IsClosed (range T) := (isCompact_range hT).isClosed
  have huniv : range T = univ :=
    hmin (range T) hcl (range_nonempty T) (image_subset_range T (range T))
  intro y
  rw [← mem_range, huniv]
  exact mem_univ y

private theorem genericPoints_dense_of_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] {T : X → X} (hT : Continuous T) (hmin : IsMinimalSystem T)
    {μ : Measure X} (hne : (genericPoints T μ).Nonempty) :
    Dense (genericPoints T μ) := by
  obtain ⟨x, hx⟩ := hne
  refine (isMinimal_orbit_dense hT hmin x).mono ?_
  rintro _ ⟨n, rfl⟩
  exact (genericPoints_iterate_iff T μ n x).mpr hx

private theorem genericPoints_eq_univ_of_interior_nonempty {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] {T : X → X} (hT : Continuous T)
    (hmin : IsMinimalSystem T) {μ : Measure X} (hint : (interior (genericPoints T μ)).Nonempty) :
    genericPoints T μ = univ := by
  ext x
  simp only [mem_univ, iff_true]
  obtain ⟨y, hyU, ⟨n, rfl⟩⟩ :=
    (isMinimal_orbit_dense hT hmin x).inter_open_nonempty _ isOpen_interior hint
  exact (genericPoints_iterate_iff T μ n x).mp (interior_subset hyU)

private theorem genericPoints_mem_of_dense_seq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (T : X → X) (μ : Measure X)
    [IsProbabilityMeasure μ] {seq : ℕ → C(X, ℝ)} (hdense : DenseRange seq) {x : X}
    (hx : ∀ k : ℕ, Tendsto (fun N : ℕ => birkhoffAverage ℝ T (fun y => seq k y) N x)
      atTop (𝓝 (∫ y, seq k y ∂μ))) :
    x ∈ genericPoints T μ := by
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hdense f) (ε / 3) hε3
  have hpt : ∀ y : X, |f y - seq k y| ≤ ε / 3 := fun y =>
    (ContinuousMap.norm_coe_le_norm (f - seq k) y).trans ((dist_eq_norm f (seq k)) ▸ hk.le)
  have hint : |∫ y, f y ∂μ - ∫ y, seq k y ∂μ| ≤ ε / 3 := by
    have hf_int : Integrable (fun y => f y) μ := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)
    have hk_int : Integrable (fun y => seq k y) μ :=
      (seq k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace (seq k))
    rw [← integral_sub hf_int hk_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ y, ‖f y - seq k y‖ ∂μ ≤ ∫ _ : X, (ε / 3) ∂μ :=
      integral_mono (hf_int.sub hk_int).norm (integrable_const _)
        (fun y => (Real.norm_eq_abs _).trans_le (hpt y))
    simpa [probReal_univ] using hle
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hx k) (ε / 3) hε3
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hN)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hba : |birkhoffAverage ℝ T (fun y => f y) N x -
      birkhoffAverage ℝ T (fun y => seq k y) N x| ≤ ε / 3 := by
    rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub,
      birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hNr), inv_mul_eq_div, div_le_iff₀ hNr]
    calc |∑ i ∈ Finset.range N, (f (T^[i] x) - seq k (T^[i] x))|
        ≤ ∑ i ∈ Finset.range N, |f (T^[i] x) - seq k (T^[i] x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, (ε / 3) := Finset.sum_le_sum fun i _ => hpt (T^[i] x)
      _ = (ε / 3) * (N : ℝ) := by simp [mul_comm]
  have hkN : |birkhoffAverage ℝ T (fun y => seq k y) N x - ∫ y, seq k y ∂μ| < ε / 3 := by
    simpa [Real.dist_eq] using hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq]
  have htri : |birkhoffAverage ℝ T (fun y => f y) N x - ∫ y, f y ∂μ| ≤
      |birkhoffAverage ℝ T (fun y => f y) N x - birkhoffAverage ℝ T (fun y => seq k y) N x| +
      |birkhoffAverage ℝ T (fun y => seq k y) N x - ∫ y, seq k y ∂μ| +
      |∫ y, seq k y ∂μ - ∫ y, f y ∂μ| := by
    have h1 := abs_sub_le (birkhoffAverage ℝ T (fun y => f y) N x)
      (birkhoffAverage ℝ T (fun y => seq k y) N x) (∫ y, f y ∂μ)
    have h2 := abs_sub_le (birkhoffAverage ℝ T (fun y => seq k y) N x)
      (∫ y, seq k y ∂μ) (∫ y, f y ∂μ)
    linarith
  rw [abs_sub_comm (∫ y, seq k y ∂μ)] at htri
  linarith

private theorem bounded_ae_tendsto_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {F : ℕ → X → ℝ} {g : X → ℝ} (B : ℝ) (hB0 : 0 ≤ B)
    (hFm : ∀ n, Measurable (F n)) (hgm : Measurable g)
    (hFb : ∀ n x, |F n x| ≤ B) (hgb : ∀ x, |g x| ≤ B)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hFi : ∀ n, Integrable (F n) μ := fun n =>
    (integrable_const B).mono' (hFm n).aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hFb n x))
  have hgi : Integrable g μ :=
    (integrable_const B).mono' hgm.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hgb x))
  let bad : ℕ → Set X := fun M => {x : X | ∃ n ≥ M, ε / 2 < |F n x - g x|}
  have hbad_meas : ∀ M, MeasurableSet (bad M) := fun M => by
    have heq : bad M = ⋃ n : {n : ℕ // M ≤ n}, {x : X | ε / 2 < |F n.1 x - g x|} := by
      ext x; simp [bad]
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hFm n.1).sub hgm))
  have hbad_anti : Antitone bad := fun a b hab x ⟨n, hn, hx⟩ => ⟨n, le_trans hab hn, hx⟩
  have hbad_inter : μ (⋂ M : ℕ, bad M) = 0 := by
    refine measure_mono_null ?_ hlim
    intro x hx htx
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htx (ε / 2) (half_pos hε)
    obtain ⟨n, hn, hgt⟩ := mem_iInter.mp hx M
    have hlt : |F n x - g x| < ε / 2 := by simpa [Real.dist_eq] using hM n hn
    linarith
  have hbad_tend : Tendsto (fun M => μ (bad M)) atTop (𝓝 0) := by
    rw [← hbad_inter]
    exact tendsto_measure_iInter_atTop (fun M => (hbad_meas M).nullMeasurableSet)
      hbad_anti ⟨0, measure_ne_top μ _⟩
  have hbad_real : Tendsto (fun M => μ.real (bad M)) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hbad_tend
  have hδ : 0 < ε / (4 * (B + 1)) := div_pos hε (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hbad_real _ hδ
  refine ⟨M, fun n hn => ?_⟩
  have hMlt : μ.real (bad M) < ε / (4 * (B + 1)) := by
    have h0 := hM M le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
  rw [Real.dist_eq, ← integral_sub (hFi n) hgi, ← Real.norm_eq_abs]
  have hpt : ∀ x : X, ‖F n x - g x‖ ≤
      ε / 2 + (2 * (B + 1)) * (bad M).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ bad M
    · rw [indicator_of_mem hx, mul_one]
      have h1 := hFb n x
      have h2 := hgb x
      have h3 := abs_sub (F n x) (g x)
      linarith
    · rw [indicator_of_notMem hx, mul_zero, add_zero]
      exact le_of_not_gt fun hgt => hx ⟨n, hn, hgt⟩
  have hrhs_int : Integrable
      (fun x => ε / 2 + (2 * (B + 1)) * (bad M).indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator (hbad_meas M)).const_mul _)
  have hint_le : ∫ x, ‖F n x - g x‖ ∂μ ≤
      ∫ x, (ε / 2 + (2 * (B + 1)) * (bad M).indicator (fun _ => (1 : ℝ)) x) ∂μ :=
    integral_mono ((hFi n).sub hgi).norm hrhs_int hpt
  have hrhs_eq : ∫ x, (ε / 2 + (2 * (B + 1)) * (bad M).indicator (fun _ => (1 : ℝ)) x) ∂μ =
      ε / 2 + (2 * (B + 1)) * μ.real (bad M) := by
    rw [integral_add (integrable_const _)
      (((integrable_const (1 : ℝ)).indicator (hbad_meas M)).const_mul _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
      integral_indicator_const _ (hbad_meas M), smul_eq_mul, mul_one]
  have hprod : (2 * (B + 1)) * μ.real (bad M) < ε / 2 := by
    have hmul := mul_lt_mul_of_pos_left hMlt (show (0 : ℝ) < 2 * (B + 1) by positivity)
    have hsimp : (2 * (B + 1)) * (ε / (4 * (B + 1))) = ε / 2 := by
      have hne : B + 1 ≠ 0 := by positivity
      field_simp
      ring
    linarith
  exact lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans (hrhs_eq ▸ hint_le)) (by linarith)

private theorem probMeasure_eq_of_integral_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : C(X, ℝ), ∫ y, f y ∂μ = ∫ y, f y ∂ν) : μ = ν := by
  let fμ : FiniteMeasure X := ⟨μ, inferInstance⟩
  let fν : FiniteMeasure X := ⟨ν, inferInstance⟩
  have heq : fμ = fν := FiniteMeasure.ext_of_forall_integral_eq fun g => h g.toContinuousMap
  exact congrArg Subtype.val heq

private theorem continuous_birkhoffAverage {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) (g : C(X, ℝ)) (N : ℕ) :
    Continuous (fun x : X => birkhoffAverage ℝ T (fun y => g y) N x) := by
  have h : Continuous (fun x : X => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, g (T^[i] x)) :=
    continuous_const.mul
      (continuous_finsetSum (Finset.range N) fun i _ => g.continuous.comp (hT.iterate i))
  simpa only [birkhoffAverage, birkhoffSum, smul_eq_mul] using h

private theorem compact_baire_iInter_nonempty {X : Type*} [MetricSpace X] [CompactSpace X]
    {V : ℕ → Set X} (hopen : ∀ n, IsOpen (V n)) (hdense : ∀ n, Dense (V n))
    {W : Set X} (hWopen : IsOpen W) (hWne : W.Nonempty) :
    (W ∩ ⋂ n : ℕ, V n).Nonempty := by
  have step : ∀ (c : X) (r : ℝ), 0 < r → ∀ n : ℕ,
      ∃ c' : X, ∃ r' : ℝ, 0 < r' ∧ r' ≤ r / 2 ∧
        Metric.closedBall c' r' ⊆ Metric.ball c r ∩ V n := by
    intro c r hr n
    obtain ⟨c', hc'B, hc'V⟩ := (hdense n).inter_open_nonempty (Metric.ball c r)
      Metric.isOpen_ball ⟨c, Metric.mem_ball_self hr⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.inter (hopen n)) c' ⟨hc'B, hc'V⟩
    refine ⟨c', min (r / 2) (δ / 2), lt_min (half_pos hr) (half_pos hδ), min_le_left _ _, ?_⟩
    intro z hz
    exact hsub (lt_of_le_of_lt hz (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)))
  choose nextC nextR hnextPos _ hnextSub using step
  obtain ⟨c₀, hc₀⟩ := hWne
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := Metric.isOpen_iff.mp hWopen c₀ hc₀
  let seq : ℕ → {p : X × ℝ // 0 < p.2} :=
    Nat.rec ⟨(c₀, δ₀ / 2), half_pos hδ₀⟩ fun n cur =>
      ⟨(nextC cur.1.1 cur.1.2 cur.2 n, nextR cur.1.1 cur.1.2 cur.2 n),
       hnextPos cur.1.1 cur.1.2 cur.2 n⟩
  have hnest : ∀ n : ℕ,
      Metric.closedBall (seq (n + 1)).1.1 (seq (n + 1)).1.2 ⊆
        Metric.ball (seq n).1.1 (seq n).1.2 ∩ V n := fun n =>
    hnextSub (seq n).1.1 (seq n).1.2 (seq n).2 n
  have hmono : ∀ a b : ℕ, a ≤ b →
      Metric.closedBall (seq b).1.1 (seq b).1.2 ⊆ Metric.closedBall (seq a).1.1 (seq a).1.2 := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih =>
      exact ((hnest m).trans (inter_subset_left.trans Metric.ball_subset_closedBall)).trans ih
  obtain ⟨z, _, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq fun n => mem_univ (seq n).1.1
  have hz_in : ∀ m : ℕ, z ∈ Metric.closedBall (seq m).1.1 (seq m).1.2 := fun m =>
    Metric.isClosed_closedBall.mem_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop m] with k hk
      exact hmono m (φ k) (le_trans hk (hφ.id_le k))
        (Metric.mem_closedBall_self (seq (φ k)).2.le))
  have hz0 : dist z c₀ ≤ δ₀ / 2 := hz_in 0
  refine ⟨z, hsub₀ (lt_of_le_of_lt hz0 (half_lt_self hδ₀)),
    mem_iInter.mpr fun n => ((hnest n).trans inter_subset_right) (hz_in (n + 1))⟩

/-- In every compact metric dynamical system with continuous map `T` and Borel probability measure
`mu`, the set `genericPoints T mu` is `F_{sigma delta}` (`Pi^0_3`). -/
theorem genericPoints_isFSigmaDelta {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    IsFSigmaDelta (genericPoints T μ) := by
  obtain ⟨seq, hdense⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let closedSet : ℕ → ℕ → ℕ → Set X := fun k m M =>
    ⋂ N : {N : ℕ // M ≤ N},
      {x : X | |birkhoffAverage ℝ T (fun y => seq k y) N.1 x - ∫ y, seq k y ∂μ| ≤
        1 / ((m : ℝ) + 1)}
  have hcl : ∀ k m M, IsClosed (closedSet k m M) := fun k m M =>
    isClosed_iInter fun N => isClosed_le
      (continuous_abs.comp ((continuous_birkhoffAverage hT (seq k) N.1).sub continuous_const))
      continuous_const
  refine ⟨fun p => ⋃ M : ℕ, closedSet (e p).1 (e p).2 M,
    fun p => ⟨fun M => closedSet (e p).1 (e p).2 M, hcl _ _, rfl⟩, ?_⟩
  ext x
  simp only [mem_iInter, mem_iUnion]
  constructor
  · intro hx p
    have hm : (0 : ℝ) < 1 / (((e p).2 : ℝ) + 1) := one_div_pos.mpr (by positivity)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hx (seq (e p).1)) _ hm
    refine ⟨M, mem_iInter.mpr fun N => ?_⟩
    simpa [Real.dist_eq] using (hM N.1 N.2).le
  · intro hx
    refine genericPoints_mem_of_dense_seq T μ hdense fun k => ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨M, hM⟩ := hx (e.symm (k, m))
    have he : e (e.symm (k, m)) = (k, m) := e.apply_symm_apply (k, m)
    refine ⟨M, fun N hN => ?_⟩
    have hle : |birkhoffAverage ℝ T (fun y => seq k y) N x - ∫ y, seq k y ∂μ| ≤
        1 / ((m : ℝ) + 1) := by
      have h0 : x ∈ closedSet (e (e.symm (k, m))).1 (e (e.symm (k, m))).2 M := hM
      rw [he] at h0
      exact mem_iInter.mp h0 ⟨N, hN⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hle hm

private theorem isGδ_eq_iInter_nat {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsGδ s) :
    ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ s = ⋂ n, V n := by
  obtain ⟨S, hSopen, hScount, rfl⟩ := hs
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨fun _ => univ, fun _ => isOpen_univ, by simp⟩
  · obtain ⟨g, rfl⟩ := hScount.exists_eq_range hSne
    exact ⟨g, fun n => hSopen (g n) ⟨n, rfl⟩, sInter_range g⟩

/-- In every minimal compact metric dynamical system, `genericPoints T mu` is `G_delta` if and only
if it is either empty or the whole space `Set.univ` (and the same holds for closed and open). -/
theorem genericPoints_isGDelta_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {T : X → X} (hT : Continuous T) (hmin : IsMinimalSystem T)
    (μ : Measure X) :
    IsGδ (genericPoints T μ) ↔ genericPoints T μ = ∅ ∨ genericPoints T μ = univ := by
  constructor
  · intro hG
    by_cases hne : (genericPoints T μ).Nonempty
    · right
      have hdense : Dense (genericPoints T μ) := genericPoints_dense_of_nonempty hT hmin hne
      obtain ⟨V, hVopen, hVeq⟩ := isGδ_eq_iInter_nat hG
      have hVdense : ∀ n, Dense (V n) := fun n =>
        hdense.mono (hVeq ▸ iInter_subset V n)
      ext y
      simp only [mem_univ, iff_true]
      intro f
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      let E : ℕ → Set X := fun M =>
        ⋂ N : {N : ℕ // M ≤ N},
          {x : X | |birkhoffAverage ℝ T (fun z => f z) N.1 x - ∫ z, f z ∂μ| ≤ ε / 2}
      have hEcl : ∀ M, IsClosed (E M) := fun M =>
        isClosed_iInter fun N => isClosed_le
          (continuous_abs.comp ((continuous_birkhoffAverage hT f N.1).sub continuous_const))
          continuous_const
      have hcov : genericPoints T μ ⊆ ⋃ M : ℕ, E M := by
        intro x hx
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hx f) (ε / 2) hε2
        exact mem_iUnion.mpr ⟨M, mem_iInter.mpr fun N =>
          (by simpa [Real.dist_eq] using (hM N.1 N.2).le)⟩
      have hM : ∃ M : ℕ, (interior (E M)).Nonempty := by
        by_contra hall
        let W : ℕ → Set X := fun n => if n % 2 = 0 then V (n / 2) else (E (n / 2))ᶜ
        have hWopen : ∀ n, IsOpen (W n) := fun n => by
          dsimp only [W]
          split_ifs
          · exact hVopen _
          · exact (hEcl _).isOpen_compl
        have hWdense : ∀ n, Dense (W n) := fun n => by
          dsimp only [W]
          split_ifs
          · exact hVdense _
          · rw [dense_iff_closure_eq, closure_compl, compl_univ_iff]
            exact not_nonempty_iff_eq_empty.mp fun h => hall ⟨n / 2, h⟩
        obtain ⟨x0, _⟩ := hne
        obtain ⟨w, _, hw⟩ := compact_baire_iInter_nonempty hWopen hWdense isOpen_univ
          ⟨x0, mem_univ _⟩
        have hwG : w ∈ genericPoints T μ := by
          rw [hVeq]
          refine mem_iInter.mpr fun m => ?_
          have h0 := mem_iInter.mp hw (2 * m)
          simpa [W, show (2 * m) / 2 = m by omega] using h0
        obtain ⟨M, hwM⟩ := mem_iUnion.mp (hcov hwG)
        have h1 := mem_iInter.mp hw (2 * M + 1)
        have hnot : w ∉ E M := by
          simpa [W, show (2 * M + 1) % 2 = 1 by omega, show (2 * M + 1) / 2 = M by omega] using h1
        exact hnot hwM
      obtain ⟨M₀, hM₀⟩ := hM
      obtain ⟨_, hzU, ⟨k, rfl⟩⟩ :=
        (isMinimal_orbit_dense hT hmin y).inter_open_nonempty _ isOpen_interior hM₀
      have hzk : T^[k] y ∈ E M₀ := interior_subset hzU
      obtain ⟨B, hB0, hB⟩ := continuousMap_abs_bound f
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (k : ℝ) * B / (ε / 2))
      refine ⟨max M₀ (max N₁ 1), fun N hN => ?_⟩
      have hNM : M₀ ≤ N := le_trans (le_max_left _ _) hN
      have hNN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have hNpos : 0 < N :=
        lt_of_lt_of_le Nat.one_pos (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
      have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      have hk_le : |birkhoffAverage ℝ T (fun z => f z) N (T^[k] y) - ∫ z, f z ∂μ| ≤ ε / 2 :=
        mem_iInter.mp hzk ⟨N, hNM⟩
      have hsh : |birkhoffAverage ℝ T (fun z => f z) N (T^[k] y) -
          birkhoffAverage ℝ T (fun z => f z) N y| ≤ 2 * (k : ℝ) * B / (N : ℝ) :=
        birkhoffAverage_iterate_bound T (fun z => f z) hB k hNpos y
      have hsmall : 2 * (k : ℝ) * B / (N : ℝ) < ε / 2 := by
        rw [div_lt_iff₀ hNr]
        have hlt : 2 * (k : ℝ) * B / (ε / 2) < (N : ℝ) :=
          lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hNN1)
        calc 2 * (k : ℝ) * B = (2 * (k : ℝ) * B / (ε / 2)) * (ε / 2) := by
              field_simp
          _ < (N : ℝ) * (ε / 2) := mul_lt_mul_of_pos_right hlt hε2
          _ = (ε / 2) * (N : ℝ) := mul_comm _ _
      rw [Real.dist_eq]
      have htri := abs_sub_le (birkhoffAverage ℝ T (fun z => f z) N y)
        (birkhoffAverage ℝ T (fun z => f z) N (T^[k] y)) (∫ z, f z ∂μ)
      have hsh' : |birkhoffAverage ℝ T (fun z => f z) N y -
          birkhoffAverage ℝ T (fun z => f z) N (T^[k] y)| ≤ 2 * (k : ℝ) * B / (N : ℝ) := by
        rwa [abs_sub_comm]
      linarith
    · left
      exact not_nonempty_iff_eq_empty.mp hne
  · rintro (h | h)
    · rw [h]; exact IsGδ.empty
    · rw [h]; exact IsGδ.univ

/-- Complete level-one and unique-ergodicity dichotomy for minimal compact metric systems: closed,
open, and `G_delta` coincide on `Gen(mu)`, and `Gen(mu) = Set.univ` characterizes unique
ergodicity with sole invariant probability measure `mu`. -/
theorem genericPoints_low_borel_and_uniqueErgodicity {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (hmin : IsMinimalSystem T) {μ : Measure X} (hμ : IsInvariantProb T μ) :
    (IsClosed (genericPoints T μ) ↔ genericPoints T μ = ∅ ∨ genericPoints T μ = univ) ∧
    (IsOpen (genericPoints T μ) ↔ genericPoints T μ = ∅ ∨ genericPoints T μ = univ) ∧
    (genericPoints T μ = univ ↔
      (Nonempty X → ∀ ν : Measure X, IsInvariantProb T ν → ν = μ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun h => (genericPoints_isGDelta_iff hT hmin μ).mp h.isGδ, ?_⟩
    rintro (h | h) <;> rw [h]
    · exact isClosed_empty
    · exact isClosed_univ
  · refine ⟨fun h => (genericPoints_isGDelta_iff hT hmin μ).mp h.isGδ, ?_⟩
    rintro (h | h) <;> rw [h]
    · exact isOpen_empty
    · exact isOpen_univ
  · have _ : IsProbabilityMeasure μ := hμ.1
    constructor
    · intro huniv _ ν hν
      have _ : IsProbabilityMeasure ν := hν.1
      refine probMeasure_eq_of_integral_eq fun f => ?_
      obtain ⟨B, hB0, hB⟩ := continuousMap_abs_bound f
      have hmeasT : Measurable T := hT.measurable
      have hba_int : ∀ N : ℕ, 0 < N →
          ∫ y, birkhoffAverage ℝ T (fun z => f z) N y ∂ν = ∫ y, f y ∂ν := by
        intro N hN
        have hiter : ∀ i : ℕ, ∫ y, f (T^[i] y) ∂ν = ∫ y, f y ∂ν := by
          intro i
          induction i with
          | zero => simp
          | succ j ih =>
            have hcomp : ∫ y, f (T^[j] (T y)) ∂ν = ∫ y, f (T^[j] y) ∂(ν.map T) :=
              (integral_map hmeasT.aemeasurable
                (f.continuous.comp (hT.iterate j)).aestronglyMeasurable).symm
            simp_rw [Function.iterate_succ_apply]
            rw [hcomp, hν.2, ih]
        have hsum : ∫ y, (∑ i ∈ Finset.range N, f (T^[i] y)) ∂ν = (N : ℝ) * ∫ y, f y ∂ν := by
          have hi : ∀ i ∈ Finset.range N, Integrable (fun y => f (T^[i] y)) ν := fun i _ =>
            (f.continuous.comp (hT.iterate i)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have h1 := integral_finsetSum (μ := ν) (Finset.range N) hi
          simpa [hiter] using h1
        change ∫ y, ((N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f (T^[i] y)) ∂ν = ∫ y, f y ∂ν
        rw [integral_const_mul, hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]
      have hba_bound : ∀ N y, |birkhoffAverage ℝ T (fun z => f z) N y| ≤ B := by
        intro N y
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simpa using hB0
        · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hNr),
            inv_mul_eq_div, div_le_iff₀ hNr, birkhoffSum]
          calc |∑ i ∈ Finset.range N, f (T^[i] y)|
              ≤ ∑ i ∈ Finset.range N, |f (T^[i] y)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Finset.range N, B := Finset.sum_le_sum fun i _ => hB (T^[i] y)
            _ = B * (N : ℝ) := by simp [mul_comm]
      have hcbound : |∫ z, f z ∂μ| ≤ B := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle : ∫ z, ‖f z‖ ∂μ ≤ ∫ _ : X, B ∂μ :=
          integral_mono (f.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).norm (integrable_const B)
            (fun z => (Real.norm_eq_abs _).trans_le (hB z))
        simpa [probReal_univ] using hle
      have htend : Tendsto (fun N : ℕ => ∫ y, birkhoffAverage ℝ T (fun z => f z) N y ∂ν)
          atTop (𝓝 (∫ _y : X, (∫ z, f z ∂μ) ∂ν)) :=
        bounded_ae_tendsto_integral ν B hB0
          (fun N => (continuous_birkhoffAverage hT f N).measurable)
          measurable_const hba_bound (fun _ => hcbound)
          (Eventually.of_forall fun y => (show y ∈ genericPoints T μ from huniv ▸ mem_univ y) f)
      have htend2 : Tendsto (fun N : ℕ => ∫ y, birkhoffAverage ℝ T (fun z => f z) N y ∂ν)
          atTop (𝓝 (∫ y, f y ∂ν)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop 0] with N hN
          exact (hba_int N hN).symm)
      have hconst : ∫ _y : X, (∫ z, f z ∂μ) ∂ν = ∫ z, f z ∂μ := by simp [probReal_univ]
      exact tendsto_nhds_unique htend2 (hconst ▸ htend)
    · intro huniq
      by_cases hneX : Nonempty X
      · ext x
        simp only [mem_univ, iff_true]
        intro f
        by_contra hnot
        rw [Metric.tendsto_atTop] at hnot
        have hex : ∃ ε > 0, ∀ M : ℕ, ∃ N ≥ M,
            ε ≤ |birkhoffAverage ℝ T (fun y => f y) N x - ∫ y, f y ∂μ| := by
          by_contra hall
          apply hnot
          intro ε hε
          by_contra hnoM
          apply hall
          refine ⟨ε, hε, fun M => ?_⟩
          by_contra hnoN
          apply hnoM
          refine ⟨M, fun N hNM => ?_⟩
          rw [Real.dist_eq]
          exact lt_of_not_ge fun hge => hnoN ⟨N, hNM, hge⟩
        obtain ⟨ε, hεpos, hbad⟩ := hex
        choose Nseq hNge hNbad using fun k : ℕ => hbad (k + 1)
        let empMeas : ℕ → Measure X := fun k =>
          ((Nseq k : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range (Nseq k), Measure.dirac (T^[i] x)
        have hempProb : ∀ k : ℕ, IsProbabilityMeasure (empMeas k) := by
          intro k
          refine ⟨?_⟩
          have hpos : 0 < Nseq k := lt_of_lt_of_le (Nat.succ_pos k) (hNge k)
          have hne0 : (Nseq k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
          simp [empMeas, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)]
        let empP : ℕ → ProbabilityMeasure X := fun k => ⟨empMeas k, hempProb k⟩
        let u : Ultrafilter ℕ := Ultrafilter.of atTop
        have hu_le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
        obtain ⟨pν, _, hpνlim⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map empP)
          Filter.univ_mem
        have hempInt : ∀ (k : ℕ) (g : C(X, ℝ)),
            ∫ y, g y ∂(empP k : Measure X) = birkhoffAverage ℝ T (fun y => g y) (Nseq k) x := by
          intro k g
          simp only [empP, empMeas, ProbabilityMeasure.coe_mk, integral_smul_measure,
            integral_finsetSum_measure (fun _ _ =>
              g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)),
            integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, birkhoffAverage,
            birkhoffSum, smul_eq_mul]
        have hintTend : ∀ g : C(X, ℝ),
            Tendsto (fun k => ∫ y, g y ∂(empP k : Measure X)) (u : Filter ℕ)
              (𝓝 (∫ y, g y ∂(pν : Measure X))) := fun g =>
          let ⟨B, _, hB⟩ := continuousMap_abs_bound g
          ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpνlim
            ⟨g, 2 * B, fun x y => by
              rw [Real.dist_eq]; change |g x - g y| ≤ 2 * B
              linarith [abs_sub (g x) (g y), hB x, hB y]⟩
        have hinv : (pν : Measure X).map T = (pν : Measure X) := by
          have _ : IsProbabilityMeasure ((pν : Measure X).map T) :=
            (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).2 inferInstance
          refine probMeasure_eq_of_integral_eq fun g => ?_
          let gT : C(X, ℝ) := g.comp ⟨T, hT⟩
          rw [integral_map hT.measurable.aemeasurable g.continuous.aestronglyMeasurable]
          obtain ⟨B, hB0, hB⟩ := continuousMap_abs_bound g
          have hdiff0 : Tendsto (fun k => ∫ y, gT y ∂(empP k : Measure X) -
              ∫ y, g y ∂(empP k : Measure X)) atTop (𝓝 0) := by
            refine squeeze_zero_norm (fun k => ?_)
              ((tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) :
                Tendsto (fun k : ℕ => 2 * B / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0)))
            rw [Real.norm_eq_abs, hempInt, hempInt]
            have hpos : 0 < Nseq k := lt_of_lt_of_le (Nat.succ_pos k) (hNge k)
            have hconv : birkhoffAverage ℝ T (fun y => gT y) (Nseq k) x =
                birkhoffAverage ℝ T (fun y => g y) (Nseq k) (T x) := by
              unfold birkhoffAverage birkhoffSum
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              change g (T (T^[i] x)) = g (T^[i] (T x))
              rw [← Function.iterate_succ_apply' T i x, Function.iterate_succ_apply T i x]
            rw [hconv]
            exact (birkhoffAverage_shift_bound T (fun y => g y) hB hpos x).trans
              (div_le_div_of_nonneg_left (by linarith) (by positivity) (Nat.cast_le.mpr (hNge k)))
          have h1' : Tendsto (fun k => ∫ y, gT y ∂(empP k : Measure X)) (u : Filter ℕ)
              (𝓝 (∫ y, g y ∂(pν : Measure X))) := by
            simpa using (hintTend g).add (hdiff0.mono_left hu_le)
          exact tendsto_nhds_unique (hintTend gT) h1'
        have heq : (pν : Measure X) = μ := huniq hneX (pν : Measure X) ⟨pν.prop, hinv⟩
        have hflim : Tendsto (fun k => birkhoffAverage ℝ T (fun y => f y) (Nseq k) x)
            (u : Filter ℕ) (𝓝 (∫ y, f y ∂μ)) := by
          simpa [hempInt, heq] using hintTend f
        have hev : ∀ᶠ k in (u : Filter ℕ),
            dist (birkhoffAverage ℝ T (fun y => f y) (Nseq k) x) (∫ y, f y ∂μ) < ε :=
          hflim.eventually (Metric.ball_mem_nhds _ hεpos)
        obtain ⟨K, hK⟩ := hev.exists
        rw [Real.dist_eq] at hK
        linarith [hNbad K]
      · ext x
        exact False.elim (hneX ⟨x⟩)

/-- Structural consequences whenever `Gen(mu)` is `F_sigma` and not `G_delta` in a minimal
compact metric system: `Gen(mu)` is a proper nonempty dense subset with empty interior, its
complement contains a dense `G_delta` set, and `Gen(mu)` is nowhere locally `G_delta`. -/
theorem genericPoints_isFSigma_not_isGDelta_structure {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {T : X → X} (hT : Continuous T) (hmin : IsMinimalSystem T)
    {μ : Measure X} (hF : IsFSigma (genericPoints T μ)) (hnotG : ¬ IsGδ (genericPoints T μ)) :
    (genericPoints T μ).Nonempty ∧ genericPoints T μ ≠ univ ∧
    Dense (genericPoints T μ) ∧ interior (genericPoints T μ) = ∅ ∧
    (IsGδ (genericPoints T μ)ᶜ ∧ Dense (genericPoints T μ)ᶜ) ∧
    ∀ U : Set X, IsOpen U → U.Nonempty → ¬ IsGδ (U ∩ genericPoints T μ) := by
  have hne_empty : genericPoints T μ ≠ ∅ := fun h =>
    hnotG ((genericPoints_isGDelta_iff hT hmin μ).mpr (Or.inl h))
  have hne_univ : genericPoints T μ ≠ univ := fun h =>
    hnotG ((genericPoints_isGDelta_iff hT hmin μ).mpr (Or.inr h))
  have hne : (genericPoints T μ).Nonempty := nonempty_iff_ne_empty.mpr hne_empty
  have hdense : Dense (genericPoints T μ) := genericPoints_dense_of_nonempty hT hmin hne
  have hint : interior (genericPoints T μ) = ∅ :=
    not_nonempty_iff_eq_empty.mp fun h =>
      hne_univ (genericPoints_eq_univ_of_interior_nonempty hT hmin h)
  obtain ⟨F, hFcl, hFeq⟩ := hF
  have hFc_open : ∀ n, IsOpen (F n)ᶜ := fun n => (hFcl n).isOpen_compl
  have hFc_dense : ∀ n, Dense (F n)ᶜ := fun n => by
    rw [dense_iff_closure_eq, closure_compl, compl_univ_iff]
    exact subset_eq_empty (interior_mono (hFeq ▸ subset_iUnion F n)) hint
  have hGcompl : IsGδ (genericPoints T μ)ᶜ := by
    rw [hFeq, compl_iUnion]
    exact IsGδ.iInter_of_isOpen hFc_open
  have hDcompl : Dense (genericPoints T μ)ᶜ := by
    rw [dense_iff_inter_open]
    intro W hWopen hWne
    obtain ⟨z, hzW, hzC⟩ := compact_baire_iInter_nonempty hFc_open hFc_dense hWopen hWne
    exact ⟨z, hzW, by rwa [hFeq, compl_iUnion]⟩
  refine ⟨hne, hne_univ, hdense, hint, ⟨hGcompl, hDcompl⟩, ?_⟩
  intro U hUopen hUne hUG
  obtain ⟨V, hVopen, hVeq⟩ := isGδ_eq_iInter_nat (hUG.union hUopen.isClosed_compl.isGδ)
  have hVdense : ∀ n, Dense (V n) := fun n => by
    refine hdense.mono (Subset.trans ?_ (hVeq ▸ iInter_subset V n))
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl ⟨hxU, hx⟩
    · exact Or.inr hxU
  let W : ℕ → Set X := fun n => if n % 2 = 0 then V (n / 2) else (F (n / 2))ᶜ
  have hWopen : ∀ n, IsOpen (W n) := fun n => by
    change IsOpen (if n % 2 = 0 then V (n / 2) else (F (n / 2))ᶜ)
    split_ifs
    · exact hVopen _
    · exact hFc_open _
  have hWdense : ∀ n, Dense (W n) := fun n => by
    change Dense (if n % 2 = 0 then V (n / 2) else (F (n / 2))ᶜ)
    split_ifs
    · exact hVdense _
    · exact hFc_dense _
  obtain ⟨z, hzU, hz⟩ := compact_baire_iInter_nonempty hWopen hWdense hUopen hUne
  have hzH : z ∈ (U ∩ genericPoints T μ) ∪ Uᶜ := by
    rw [hVeq]
    refine mem_iInter.mpr fun m => ?_
    have h0 : z ∈ W (2 * m) := mem_iInter.mp hz (2 * m)
    have he : (2 * m) % 2 = 0 := by omega
    have hd : (2 * m) / 2 = m := by omega
    change z ∈ if (2 * m) % 2 = 0 then V ((2 * m) / 2) else (F ((2 * m) / 2))ᶜ at h0
    rwa [if_pos he, hd] at h0
  have hznG : z ∉ genericPoints T μ := by
    rw [hFeq, mem_iUnion]
    rintro ⟨m, hzm⟩
    have h1 : z ∈ W (2 * m + 1) := mem_iInter.mp hz (2 * m + 1)
    have ho : (2 * m + 1) % 2 ≠ 0 := by omega
    have hd : (2 * m + 1) / 2 = m := by omega
    change z ∈ if (2 * m + 1) % 2 = 0 then V ((2 * m + 1) / 2) else (F ((2 * m + 1) / 2))ᶜ at h1
    rw [if_neg ho, hd] at h1
    exact h1 hzm
  rcases hzH with ⟨_, hzG⟩ | hzUc
  · exact hznG hzG
  · exact hzUc hzU

private theorem garsia_maximal_ergodic {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} (hT : Measurable T) (hprob : IsProbabilityMeasure μ) (hinv : μ.map T = μ)
    {g : X → ℝ} (hg_meas : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hg_bd : ∀ x, |g x| ≤ B)
    (M : ℕ) :
    0 ≤ ∫ x, ({y : X | 0 < (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
      (fun n => birkhoffSum T g n y)}).indicator g x ∂μ := by
  have _ : IsProbabilityMeasure μ := hprob
  let P : X → ℝ := fun x =>
    (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one (fun n => birkhoffSum T g n x)
  let E : Set X := {x : X | 0 < P x}
  have hbs_meas : ∀ n : ℕ, Measurable (fun x => birkhoffSum T g n x) := fun n =>
    Finset.measurable_sum _ fun k _ => hg_meas.comp (hT.iterate k)
  have hP_meas : Measurable P := by
    have haux : ∀ k : ℕ, Measurable (fun x =>
        (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
          (fun n => birkhoffSum T g n x)) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have heq : (fun x => (Finset.range (m + 2)).sup' Finset.nonempty_range_add_one
            (fun n => birkhoffSum T g n x)) =
            fun x => max ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
              (fun n => birkhoffSum T g n x)) (birkhoffSum T g (m + 1) x) := by
          ext x
          apply le_antisymm
          · refine Finset.sup'_le Finset.nonempty_range_add_one _ fun n hn => ?_
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) with h | rfl
            · exact le_max_of_le_left (Finset.le_sup' (fun k => birkhoffSum T g k x)
                (Finset.mem_range.mpr h))
            · exact le_max_right _ _
          · exact max_le
              (Finset.sup'_le Finset.nonempty_range_add_one _ fun n hn =>
                Finset.le_sup' (fun k => birkhoffSum T g k x)
                  (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hn)
                    (Nat.lt_succ_self (m + 1)))))
              (Finset.le_sup' (fun k => birkhoffSum T g k x)
                (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1))))
        rw [heq]
        exact ih.max (hbs_meas (m + 1))
    exact haux M
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hP_meas
  have hP_nonneg : ∀ x, 0 ≤ P x := fun x => by
    have h0 :=
      Finset.le_sup' (fun n => birkhoffSum T g n x) (Finset.mem_range.mpr (Nat.zero_lt_succ M))
    simpa [birkhoffSum_zero] using h0
  have hP_bd : ∀ x, |P x| ≤ ((M + 1 : ℕ) : ℝ) * B := fun x => by
    rw [abs_of_nonneg (hP_nonneg x)]
    refine Finset.sup'_le Finset.nonempty_range_add_one _ fun n hn => ?_
    have hn' : n ≤ M + 1 := (Finset.mem_range.mp hn).le
    calc birkhoffSum T g n x
        ≤ ∑ k ∈ Finset.range n, |g (T^[k] x)| :=
          Finset.sum_le_sum fun k _ => le_abs_self _
      _ ≤ ∑ _k ∈ Finset.range n, B := Finset.sum_le_sum fun k _ => hg_bd _
      _ = (n : ℝ) * B := by simp
      _ ≤ ((M + 1 : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hB
  have hpt : ∀ x, P x - P (T x) ≤ E.indicator g x := fun x => by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have hpos : 0 < P x := hx
      have hmax : P x ≤ max 0 (g x + P (T x)) := by
        refine Finset.sup'_le Finset.nonempty_range_add_one _ fun n hn => ?_
        rcases n with _ | m
        · rw [birkhoffSum_zero]; exact le_max_left _ _
        · have hm : m < M + 1 := by have := Finset.mem_range.mp hn; omega
          have hstep : birkhoffSum T g (m + 1) x = g x + birkhoffSum T g m (T x) := by
            simp only [birkhoffSum, Finset.sum_range_succ', Function.iterate_zero_apply,
              Function.iterate_succ_apply, add_comm]
          have hsup : birkhoffSum T g m (T x) ≤ P (T x) :=
            Finset.le_sup' (fun k => birkhoffSum T g k (T x)) (Finset.mem_range.mpr hm)
          exact le_max_of_le_right (by linarith)
      have hle : P x ≤ g x + P (T x) := by
        rcases le_total 0 (g x + P (T x)) with h | h
        · rwa [max_eq_right h] at hmax
        · rw [max_eq_left h] at hmax; linarith
      linarith
    · rw [Set.indicator_of_notMem hx]
      have h0 : P x = 0 := le_antisymm (le_of_not_gt hx) (hP_nonneg x)
      linarith [hP_nonneg (T x)]
  have hP_int : Integrable P μ :=
    Integrable.mono' (integrable_const (((M + 1 : ℕ) : ℝ) * B)) hP_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hP_bd x))
  have hPT_int : Integrable (fun x => P (T x)) μ :=
    Integrable.mono' (integrable_const (((M + 1 : ℕ) : ℝ) * B))
      (hP_meas.comp hT).aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hP_bd (T x)))
  have hg_int : Integrable g μ :=
    Integrable.mono' (integrable_const B) hg_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hg_bd x))
  have hPT_eq : ∫ x, P (T x) ∂μ = ∫ x, P x ∂μ := by
    have hm := integral_map (μ := μ) hT.aemeasurable hP_meas.aestronglyMeasurable
    rw [hinv] at hm
    exact hm.symm
  have hmono : ∫ x, (P x - P (T x)) ∂μ ≤ ∫ x, E.indicator g x ∂μ :=
    integral_mono (hP_int.sub hPT_int) (hg_int.indicator hE_meas) hpt
  rwa [integral_sub hP_int hPT_int, hPT_eq, sub_self] at hmono

private theorem birkhoff_osc_bound {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} (hT : Measurable T) (hprob : IsProbabilityMeasure μ) (hinv : μ.map T = μ)
    {h : X → ℝ} (hh_meas : Measurable h) {B : ℝ} (hB : 0 ≤ B) (hh_bd : ∀ x, |h x| ≤ B)
    {S : Set X} (hS_meas : MeasurableSet S) (hS_inv : T ⁻¹' S = S)
    (hS_pos : ∀ x ∈ S, ∃ n : ℕ, 0 < birkhoffSum T h (n + 1) x) :
    0 ≤ ∫ x, S.indicator h x ∂μ := by
  have _ : IsProbabilityMeasure μ := hprob
  let g : X → ℝ := S.indicator h
  have hg_meas : Measurable g := hh_meas.indicator hS_meas
  have hg_bd : ∀ x, |g x| ≤ B := fun x => by
    by_cases hx : x ∈ S
    · simp only [g, Set.indicator_of_mem hx]; exact hh_bd x
    · simp only [g, Set.indicator_of_notMem hx, abs_zero]; exact hB
  have hiter_mem : ∀ k x, T^[k] x ∈ S ↔ x ∈ S := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', ← mem_preimage, hS_inv, ih]
  have hbs_mem : ∀ n x, x ∈ S → birkhoffSum T g n x = birkhoffSum T h n x := fun n x hx =>
    Finset.sum_congr rfl fun k _ => Set.indicator_of_mem ((hiter_mem k x).mpr hx) h
  have hbs_nmem : ∀ n x, x ∉ S → birkhoffSum T g n x = 0 := fun n x hx =>
    Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun hk => hx ((hiter_mem k x).mp hk)) h
  let E : ℕ → Set X := fun M =>
    {y : X | 0 < (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
      (fun n => birkhoffSum T g n y)}
  have hE_meas : ∀ M, MeasurableSet (E M) := fun M => by
    have hgm : ∀ n, Measurable (fun y => birkhoffSum T g n y) := fun n =>
      Finset.measurable_sum _ fun k _ => hg_meas.comp (hT.iterate k)
    have hsup : ∀ k, Measurable (fun y =>
        (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
          (fun n => birkhoffSum T g n y)) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have heq : (fun y => (Finset.range (m + 2)).sup' Finset.nonempty_range_add_one
            (fun n => birkhoffSum T g n y)) =
            fun y => max ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
              (fun n => birkhoffSum T g n y)) (birkhoffSum T g (m + 1) y) := by
          ext y
          apply le_antisymm
          · refine Finset.sup'_le Finset.nonempty_range_add_one _ fun n hn => ?_
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) with h | rfl
            · exact le_max_of_le_left (Finset.le_sup' (fun k => birkhoffSum T g k y)
                (Finset.mem_range.mpr h))
            · exact le_max_right _ _
          · exact max_le
              (Finset.sup'_le Finset.nonempty_range_add_one _ fun n hn =>
                Finset.le_sup' (fun k => birkhoffSum T g k y)
                  (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hn)
                    (Nat.lt_succ_self (m + 1)))))
              (Finset.le_sup' (fun k => birkhoffSum T g k y)
                (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1))))
        rw [heq]; exact ih.max (hgm (m + 1))
    exact measurableSet_lt measurable_const (hsup M)
  have hpt_tend : ∀ x, Tendsto (fun M => (E M).indicator g x) atTop (𝓝 (g x)) := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨n, hn⟩ := hS_pos x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (n + 1)] with M hM
      have hxE : x ∈ E M :=
        lt_of_lt_of_le (by rwa [hbs_mem _ _ hx])
          (Finset.le_sup' (fun k => birkhoffSum T g k x)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hM)))
      rw [Set.indicator_of_mem hxE]
    · refine tendsto_const_nhds.congr fun M => ?_
      have hxn : x ∉ E M := fun hpos =>
        not_lt_of_ge (Finset.sup'_le Finset.nonempty_range_add_one _
          fun k _ => (hbs_nmem k x hx).le) hpos
      simp only [g, Set.indicator_of_notMem hxn, Set.indicator_of_notMem hx]
  have hlim := bounded_ae_tendsto_integral μ B hB
    (fun M => hg_meas.indicator (hE_meas M))
    hg_meas
    (fun M x => by
      by_cases hx : x ∈ E M
      · rw [Set.indicator_of_mem hx]; exact hg_bd x
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact hB)
    (fun x => hg_bd x)
    (Eventually.of_forall hpt_tend)
  exact ge_of_tendsto hlim
    (Eventually.of_forall fun M => garsia_maximal_ergodic hT hprob hinv hg_meas hB hg_bd M)

private theorem birkhoff_pointwise_bounded {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} (hT : Measurable T) (hprob : IsProbabilityMeasure μ) (hinv : μ.map T = μ)
    {g : X → ℝ} (hg_meas : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hg_bd : ∀ x, |g x| ≤ B) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, Tendsto (fun n : ℕ => birkhoffAverage ℝ T g n x) atTop (𝓝 c) := by
  have _ : IsProbabilityMeasure μ := hprob
  have hba_meas : ∀ n : ℕ, Measurable (fun x => birkhoffAverage ℝ T g n x) := fun n => by
    simp only [birkhoffAverage, smul_eq_mul]
    exact (Finset.measurable_sum _ fun k _ => hg_meas.comp (hT.iterate k)).const_mul _
  have hba_bd : ∀ n x, |birkhoffAverage ℝ T g n x| ≤ B := fun n x => by
    rcases n with _ | m
    · simpa [birkhoffAverage_zero] using hB
    · have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hm, inv_mul_le_iff₀ hm]
      calc |birkhoffSum T g (m + 1) x|
          ≤ ∑ k ∈ Finset.range (m + 1), |g (T^[k] x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (m + 1), B := Finset.sum_le_sum fun k _ => hg_bd _
        _ = ((m + 1 : ℕ) : ℝ) * B := by simp
  have hba_shift : ∀ n x,
      |birkhoffAverage ℝ T g (n + 1) (T x) - birkhoffAverage ℝ T g (n + 1) x| ≤
        2 * B / ((n + 1 : ℕ) : ℝ) := fun n x => by
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub,
      abs_mul, abs_inv, abs_of_pos hn, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn.le)
    have hdiff : birkhoffSum T g (n + 1) (T x) - birkhoffSum T g (n + 1) x =
        g (T^[n + 1] x) - g x := by
      have hs1 : birkhoffSum T g (n + 2) x =
          birkhoffSum T g (n + 1) x + g (T^[n + 1] x) := by
        simp [birkhoffSum, Finset.sum_range_succ]
      have hs2 : birkhoffSum T g (n + 2) x = g x + birkhoffSum T g (n + 1) (T x) := by
        simp only [birkhoffSum, Finset.sum_range_succ', Function.iterate_zero_apply,
          Function.iterate_succ_apply, add_comm]
      linarith
    rw [hdiff]
    have h1 := hg_bd (T^[n + 1] x)
    have h2 := hg_bd x
    have h3 := abs_sub (g (T^[n + 1] x)) (g x)
    linarith
  let oscSet : ℚ × ℚ → Set X := fun p =>
    {x : X |
      (∃ k : ℕ, ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
        birkhoffAverage ℝ T g (n + 1) x < (p.1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ∧
      (∃ k : ℕ, ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
        (p.2 : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) < birkhoffAverage ℝ T g (n + 1) x)}
  have hosc_meas : ∀ p : ℚ × ℚ, MeasurableSet (oscSet p) := fun p => by
    have h1 : MeasurableSet {x : X | ∃ k : ℕ, ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
        birkhoffAverage ℝ T g (n + 1) x < (p.1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)} := by
      have heq : {x : X | ∃ k : ℕ, ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
          birkhoffAverage ℝ T g (n + 1) x < (p.1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)} =
          ⋃ k : ℕ, ⋂ K : ℕ, ⋃ n : ℕ,
            if K ≤ n then {x | birkhoffAverage ℝ T g (n + 1) x < (p.1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)}
            else ∅ := by
        ext x; simp only [mem_iUnion, mem_iInter]
        exact ⟨fun ⟨k, hk⟩ => ⟨k, fun K => by
          obtain ⟨n, hn, hlt⟩ := hk K; exact ⟨n, by rw [if_pos hn]; exact hlt⟩⟩,
          fun ⟨k, hk⟩ => ⟨k, fun K => by
            obtain ⟨n, hmem⟩ := hk K
            by_cases hn : K ≤ n
            · rw [if_pos hn] at hmem; exact ⟨n, hn, hmem⟩
            · rw [if_neg hn] at hmem; exact False.elim hmem⟩⟩
      rw [heq]
      refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun K =>
        MeasurableSet.iUnion fun n => ?_
      split_ifs
      · exact measurableSet_lt (hba_meas (n + 1)) measurable_const
      · exact MeasurableSet.empty
    have h2 : MeasurableSet {x : X | ∃ k : ℕ, ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
        (p.2 : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) < birkhoffAverage ℝ T g (n + 1) x} := by
      have heq : {x : X | ∃ k : ℕ, ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧
          (p.2 : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) < birkhoffAverage ℝ T g (n + 1) x} =
          ⋃ k : ℕ, ⋂ K : ℕ, ⋃ n : ℕ,
            if K ≤ n then {x | (p.2 : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) < birkhoffAverage ℝ T g (n + 1) x}
            else ∅ := by
        ext x; simp only [mem_iUnion, mem_iInter]
        exact ⟨fun ⟨k, hk⟩ => ⟨k, fun K => by
          obtain ⟨n, hn, hlt⟩ := hk K; exact ⟨n, by rw [if_pos hn]; exact hlt⟩⟩,
          fun ⟨k, hk⟩ => ⟨k, fun K => by
            obtain ⟨n, hmem⟩ := hk K
            by_cases hn : K ≤ n
            · rw [if_pos hn] at hmem; exact ⟨n, hn, hmem⟩
            · rw [if_neg hn] at hmem; exact False.elim hmem⟩⟩
      rw [heq]
      refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun K =>
        MeasurableSet.iUnion fun n => ?_
      split_ifs
      · exact measurableSet_lt measurable_const (hba_meas (n + 1))
      · exact MeasurableSet.empty
    exact h1.inter h2
  have hosc_inv : ∀ p : ℚ × ℚ, T ⁻¹' oscSet p = oscSet p := fun p => by
    have hlow : ∀ x k,
        (∀ K : ℕ, ∃ n ≥ K,
          birkhoffAverage ℝ T g (n + 1) x < (p.1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) →
        (∀ K : ℕ, ∃ n ≥ K,
          birkhoffAverage ℝ T g (n + 1) (T x) <
            (p.1 : ℝ) - 1 / ((2 * k + 1 + 1 : ℕ) : ℝ)) := by
      intro x k hk K
      have hgap : (0 : ℝ) < 1 / ((2 * (k + 1) : ℕ) : ℝ) := by positivity
      obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * B * ((2 * (k + 1) : ℕ) : ℝ))
      obtain ⟨n, hn, hlt⟩ := hk (max K N0)
      refine ⟨n, (le_max_left K N0).trans hn, ?_⟩
      have hsh := (abs_sub_le_iff.mp (hba_shift n x)).1
      have hsmall : 2 * B / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((2 * (k + 1) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h1 : (N0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast ((le_max_right K N0).trans hn).trans (Nat.le_succ n)
        exact hN0.le.trans h1
      have hhalf : 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) + 1 / ((2 * (k + 1) : ℕ) : ℝ) =
          1 / ((k + 1 : ℕ) : ℝ) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show (2 * k + 1 + 1 : ℕ) = 2 * (k + 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
        field_simp; ring
      linarith
    have hlow' : ∀ x k,
        (∀ K : ℕ, ∃ n ≥ K,
          birkhoffAverage ℝ T g (n + 1) (T x) < (p.1 : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) →
        (∀ K : ℕ, ∃ n ≥ K,
          birkhoffAverage ℝ T g (n + 1) x <
            (p.1 : ℝ) - 1 / ((2 * k + 1 + 1 : ℕ) : ℝ)) := by
      intro x k hk K
      obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * B * ((2 * (k + 1) : ℕ) : ℝ))
      obtain ⟨n, hn, hlt⟩ := hk (max K N0)
      refine ⟨n, (le_max_left K N0).trans hn, ?_⟩
      have hsh := (abs_sub_le_iff.mp (hba_shift n x)).2
      have hsmall : 2 * B / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((2 * (k + 1) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h1 : (N0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast ((le_max_right K N0).trans hn).trans (Nat.le_succ n)
        exact hN0.le.trans h1
      have hhalf : 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) + 1 / ((2 * (k + 1) : ℕ) : ℝ) =
          1 / ((k + 1 : ℕ) : ℝ) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show (2 * k + 1 + 1 : ℕ) = 2 * (k + 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
        field_simp; ring
      linarith
    have hhi : ∀ x k,
        (∀ K : ℕ, ∃ n ≥ K,
          (p.2 : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) < birkhoffAverage ℝ T g (n + 1) x) →
        (∀ K : ℕ, ∃ n ≥ K,
          (p.2 : ℝ) + 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) <
            birkhoffAverage ℝ T g (n + 1) (T x)) := by
      intro x k hk K
      obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * B * ((2 * (k + 1) : ℕ) : ℝ))
      obtain ⟨n, hn, hlt⟩ := hk (max K N0)
      refine ⟨n, (le_max_left K N0).trans hn, ?_⟩
      have hsh := (abs_sub_le_iff.mp (hba_shift n x)).2
      have hsmall : 2 * B / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((2 * (k + 1) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h1 : (N0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast ((le_max_right K N0).trans hn).trans (Nat.le_succ n)
        exact hN0.le.trans h1
      have hhalf : 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) + 1 / ((2 * (k + 1) : ℕ) : ℝ) =
          1 / ((k + 1 : ℕ) : ℝ) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show (2 * k + 1 + 1 : ℕ) = 2 * (k + 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
        field_simp; ring
      linarith
    have hhi' : ∀ x k,
        (∀ K : ℕ, ∃ n ≥ K,
          (p.2 : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) < birkhoffAverage ℝ T g (n + 1) (T x)) →
        (∀ K : ℕ, ∃ n ≥ K,
          (p.2 : ℝ) + 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) <
            birkhoffAverage ℝ T g (n + 1) x) := by
      intro x k hk K
      obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * B * ((2 * (k + 1) : ℕ) : ℝ))
      obtain ⟨n, hn, hlt⟩ := hk (max K N0)
      refine ⟨n, (le_max_left K N0).trans hn, ?_⟩
      have hsh := (abs_sub_le_iff.mp (hba_shift n x)).1
      have hsmall : 2 * B / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((2 * (k + 1) : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h1 : (N0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast ((le_max_right K N0).trans hn).trans (Nat.le_succ n)
        exact hN0.le.trans h1
      have hhalf : 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) + 1 / ((2 * (k + 1) : ℕ) : ℝ) =
          1 / ((k + 1 : ℕ) : ℝ) := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show (2 * k + 1 + 1 : ℕ) = 2 * (k + 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
        field_simp; ring
      linarith
    ext x
    exact ⟨fun ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ => ⟨⟨_, hlow' x k1 hk1⟩, ⟨_, hhi' x k2 hk2⟩⟩,
      fun ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ => ⟨⟨_, hlow x k1 hk1⟩, ⟨_, hhi x k2 hk2⟩⟩⟩
  have hosc_null : ∀ p : ℚ × ℚ, p.1 < p.2 → μ (oscSet p) = 0 := fun p hp => by
    have hp' : (p.1 : ℝ) < (p.2 : ℝ) := Rat.cast_lt.mpr hp
    let S := oscSet p
    have hSm := hosc_meas p
    have hSi := hosc_inv p
    have hg_int : Integrable g μ :=
      Integrable.mono' (integrable_const B) hg_meas.aestronglyMeasurable
        (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hg_bd x))
    have hupper := birkhoff_osc_bound hT hprob hinv
      (hg_meas.sub measurable_const) (show 0 ≤ B + |(p.2 : ℝ)| by positivity)
      (fun x => (abs_sub _ _).trans (add_le_add (hg_bd x) le_rfl))
      hSm hSi (fun x hx => by
        obtain ⟨k, hk⟩ := hx.2
        obtain ⟨n, _, hlt⟩ := hk 0
        refine ⟨n, ?_⟩
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        have hgt : (p.2 : ℝ) < birkhoffAverage ℝ T g (n + 1) x := by linarith
        rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hn] at hgt
        have hbs : birkhoffSum T (fun y => g y - (p.2 : ℝ)) (n + 1) x =
            birkhoffSum T g (n + 1) x - ((n + 1 : ℕ) : ℝ) * (p.2 : ℝ) := by
          simp [birkhoffSum, Finset.sum_sub_distrib]
        change 0 < birkhoffSum T (fun y => g y - (p.2 : ℝ)) (n + 1) x
        rw [hbs]; linarith)
    have hlower := birkhoff_osc_bound hT hprob hinv
      (measurable_const.sub hg_meas) (show 0 ≤ |(p.1 : ℝ)| + B by positivity)
      (fun x => (abs_sub _ _).trans (add_le_add le_rfl (hg_bd x)))
      hSm hSi (fun x hx => by
        obtain ⟨k, hk⟩ := hx.1
        obtain ⟨n, _, hlt⟩ := hk 0
        refine ⟨n, ?_⟩
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        have hlt' : birkhoffAverage ℝ T g (n + 1) x < (p.1 : ℝ) := by linarith
        rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, div_lt_iff₀ hn] at hlt'
        have hbs : birkhoffSum T (fun y => (p.1 : ℝ) - g y) (n + 1) x =
            ((n + 1 : ℕ) : ℝ) * (p.1 : ℝ) - birkhoffSum T g (n + 1) x := by
          simp [birkhoffSum, Finset.sum_sub_distrib]
        change 0 < birkhoffSum T (fun y => (p.1 : ℝ) - g y) (n + 1) x
        rw [hbs]; linarith)
    change 0 ≤ ∫ x, S.indicator (fun y => g y - (p.2 : ℝ)) x ∂μ at hupper
    change 0 ≤ ∫ x, S.indicator (fun y => (p.1 : ℝ) - g y) x ∂μ at hlower
    have hind1 : (fun x => S.indicator (fun y => g y - (p.2 : ℝ)) x) =
        fun y => S.indicator g y - S.indicator (fun _ => (p.2 : ℝ)) y := by
      ext y; by_cases hy : y ∈ S
      · simp only [Set.indicator_of_mem hy]
      · simp only [Set.indicator_of_notMem hy, sub_zero]
    have hind2 : (fun x => S.indicator (fun y => (p.1 : ℝ) - g y) x) =
        fun y => S.indicator (fun _ => (p.1 : ℝ)) y - S.indicator g y := by
      ext y; by_cases hy : y ∈ S
      · simp only [Set.indicator_of_mem hy]
      · simp only [Set.indicator_of_notMem hy, sub_zero]
    rw [hind1, integral_sub (hg_int.indicator hSm) ((integrable_const _).indicator hSm),
      integral_indicator_const _ hSm, smul_eq_mul] at hupper
    rw [hind2, integral_sub ((integrable_const _).indicator hSm) (hg_int.indicator hSm),
      integral_indicator_const _ hSm, smul_eq_mul] at hlower
    have h0 : μ.real S ≤ 0 := by nlinarith
    have hreal0 : μ.real S = 0 := le_antisymm h0 ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff (μ S)).mp hreal0).resolve_right (measure_ne_top μ S)
  let bad : Set X := ⋃ p : ℚ × ℚ, if p.1 < p.2 then oscSet p else ∅
  have hbad0 : μ bad = 0 := measure_iUnion_null fun p => by
    split_ifs with hp
    · exact hosc_null p hp
    · exact measure_empty
  filter_upwards [compl_mem_ae_iff.mpr hbad0] with x hx
  let Lset : Set ℝ := {l : ℝ | ∃ K : ℕ, ∀ n ≥ K, l ≤ birkhoffAverage ℝ T g (n + 1) x}
  let Uset : Set ℝ := {u : ℝ | ∃ K : ℕ, ∀ n ≥ K, birkhoffAverage ℝ T g (n + 1) x ≤ u}
  have hLne : Lset.Nonempty := ⟨-B, 0, fun n _ => (abs_le.mp (hba_bd (n + 1) x)).1⟩
  have hLbdd : BddAbove Lset := ⟨B, fun l ⟨K, hK⟩ =>
    (hK K le_rfl).trans (abs_le.mp (hba_bd (K + 1) x)).2⟩
  have hUne : Uset.Nonempty := ⟨B, 0, fun n _ => (abs_le.mp (hba_bd (n + 1) x)).2⟩
  have hUbdd : BddBelow Uset := ⟨-B, fun u ⟨K, hK⟩ =>
    (abs_le.mp (hba_bd (K + 1) x)).1.trans (hK K le_rfl)⟩
  have hUL : sInf Uset ≤ sSup Lset := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a, hLa, haU⟩ := exists_rat_btwn hlt
    obtain ⟨b, hab, hbU⟩ := exists_rat_btwn haU
    obtain ⟨k1, hk1⟩ := exists_nat_gt (1 / ((a : ℝ) - sSup Lset))
    obtain ⟨k2, hk2⟩ := exists_nat_gt (1 / (sInf Uset - (b : ℝ)))
    have hlow : ∀ K : ℕ, ∃ n ≥ K,
        birkhoffAverage ℝ T g (n + 1) x < (a : ℝ) - 1 / ((k1 + 1 : ℕ) : ℝ) := by
      by_contra hnot
      have ⟨K, hK⟩ : ∃ K : ℕ, ∀ n ≥ K,
          (a : ℝ) - 1 / ((k1 + 1 : ℕ) : ℝ) ≤ birkhoffAverage ℝ T g (n + 1) x := by
        by_contra hall
        exact hnot fun K => by
          by_contra hne
          exact hall ⟨K, fun n hn => le_of_not_gt fun h => hne ⟨n, hn, h⟩⟩
      have hle : (a : ℝ) - 1 / ((k1 + 1 : ℕ) : ℝ) ≤ sSup Lset := le_csSup hLbdd ⟨K, hK⟩
      have hsmall : 1 / ((k1 + 1 : ℕ) : ℝ) < (a : ℝ) - sSup Lset := by
        rw [div_lt_iff₀ (by positivity)]
        have hpos : 0 < (a : ℝ) - sSup Lset := by linarith
        have h1 : 1 < (k1 : ℝ) * ((a : ℝ) - sSup Lset) := (div_lt_iff₀ hpos).mp hk1
        have h2 : (k1 : ℝ) < ((k1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k1
        nlinarith
      linarith
    have hhi : ∀ K : ℕ, ∃ n ≥ K,
        (b : ℝ) + 1 / ((k2 + 1 : ℕ) : ℝ) < birkhoffAverage ℝ T g (n + 1) x := by
      by_contra hnot
      have ⟨K, hK⟩ : ∃ K : ℕ, ∀ n ≥ K,
          birkhoffAverage ℝ T g (n + 1) x ≤ (b : ℝ) + 1 / ((k2 + 1 : ℕ) : ℝ) := by
        by_contra hall
        exact hnot fun K => by
          by_contra hne
          exact hall ⟨K, fun n hn => le_of_not_gt fun h => hne ⟨n, hn, h⟩⟩
      have hge : sInf Uset ≤ (b : ℝ) + 1 / ((k2 + 1 : ℕ) : ℝ) := csInf_le hUbdd ⟨K, hK⟩
      have hsmall : 1 / ((k2 + 1 : ℕ) : ℝ) < sInf Uset - (b : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        have hpos : 0 < sInf Uset - (b : ℝ) := by linarith
        have h1 : 1 < (k2 : ℝ) * (sInf Uset - (b : ℝ)) := (div_lt_iff₀ hpos).mp hk2
        have h2 : (k2 : ℝ) < ((k2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k2
        nlinarith
      linarith
    have hab' : a < b := Rat.cast_lt.mp hab
    exact hx (mem_iUnion.mpr ⟨(a, b), by rw [if_pos hab']; exact ⟨⟨k1, hlow⟩, ⟨k2, hhi⟩⟩⟩)
  refine ⟨sSup Lset, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ⟨l, hlL, hlt⟩ : ∃ l ∈ Lset, sSup Lset - ε < l := by
    by_contra hnot
    have hle : sSup Lset ≤ sSup Lset - ε :=
      csSup_le hLne fun l hl => le_of_not_gt fun h => hnot ⟨l, hl, h⟩
    linarith
  have ⟨u, huU, hgt⟩ : ∃ u ∈ Uset, u < sSup Lset + ε := by
    by_contra hnot
    have hge : sSup Lset + ε ≤ sInf Uset :=
      le_csInf hUne fun u hu => le_of_not_gt fun h => hnot ⟨u, hu, h⟩
    linarith
  obtain ⟨K1, hK1⟩ := hlL
  obtain ⟨K2, hK2⟩ := huU
  refine ⟨max K1 K2 + 1, fun N hN => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h1 := hK1 n (by omega)
  have h2 := hK2 n (by omega)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- By the Birkhoff pointwise ergodic theorem, for every ergodic Borel probability measure `mu` on
a compact metric dynamical system `(X, T)`, `mu`-almost every point lies in `genericPoints T mu`,
and `mu (genericPoints T mu) = 1`. -/
theorem ergodic_ae_mem_genericPoints {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) (μ : Measure X)
    [IsProbabilityMeasure μ] (herg : Ergodic T μ) :
    (∀ᵐ x ∂μ, x ∈ genericPoints T μ) ∧ μ (genericPoints T μ) = 1 := by
  have hinv : μ.map T = μ := herg.map_eq
  have hsingle : ∀ f : C(X, ℝ),
      ∀ᵐ x ∂μ,
        Tendsto (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) n x)
          atTop (𝓝 (∫ y, f y ∂μ)) := fun f => by
    obtain ⟨B, hB, hfB⟩ := continuousMap_abs_bound f
    have hae := birkhoff_pointwise_bounded hT.measurable inferInstance hinv
      f.continuous.measurable hB hfB
    let convSet : Set X :=
      {x : X | ∃ c : ℝ, Tendsto (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) n x) atTop (𝓝 c)}
    let gstar : X → ℝ := fun x =>
      limUnder atTop (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) n x)
    have hshift_lim : ∀ x c,
        Tendsto (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) n x) atTop (𝓝 c) →
        Tendsto (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) n (T x)) atTop (𝓝 c) := by
      intro x c hc
      have hc1 : Tendsto (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) (n + 1) x)
          atTop (𝓝 c) := hc.comp (tendsto_add_atTop_nat 1)
      have hdiff : Tendsto (fun n : ℕ =>
          birkhoffAverage ℝ T (fun y => f y) (n + 1) (T x) -
          birkhoffAverage ℝ T (fun y => f y) (n + 1) x) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => ?_)
          ((tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) :
            Tendsto (fun n : ℕ => 2 * B / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)))
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [Real.norm_eq_abs, birkhoffAverage, birkhoffAverage, smul_eq_mul,
          smul_eq_mul, ← mul_sub, abs_mul, abs_inv, abs_of_pos hn, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn.le)
        have htel : birkhoffSum T (fun y => f y) (n + 1) (T x) -
            birkhoffSum T (fun y => f y) (n + 1) x = f (T^[n + 1] x) - f x := by
          have hs1 : birkhoffSum T (fun y => f y) (n + 2) x =
              birkhoffSum T (fun y => f y) (n + 1) x + f (T^[n + 1] x) := by
            simp [birkhoffSum, Finset.sum_range_succ]
          have hs2 : birkhoffSum T (fun y => f y) (n + 2) x =
              f x + birkhoffSum T (fun y => f y) (n + 1) (T x) := by
            simp only [birkhoffSum, Finset.sum_range_succ', Function.iterate_zero_apply,
              Function.iterate_succ_apply, add_comm]
          linarith
        rw [htel]
        have h1 := hfB (T^[n + 1] x)
        have h2 := hfB x
        have h3 := abs_sub (f (T^[n + 1] x)) (f x)
        linarith
      have hT1 : Tendsto (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) (n + 1) (T x))
          atTop (𝓝 c) := by simpa using hc1.add hdiff
      exact (tendsto_add_atTop_iff_nat 1).mp hT1
    let subSet : ℚ → Set X := fun q =>
      {x : X | ∀ k : ℕ, ∃ K : ℕ, ∀ n ≥ K,
        birkhoffAverage ℝ T (fun y => f y) (n + 1) x ≤ (q : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)}
    have hsub_meas : ∀ q : ℚ, MeasurableSet (subSet q) := fun q => by
      have heq : subSet q = ⋂ k : ℕ, ⋃ K : ℕ, ⋂ n : ℕ,
          if K ≤ n then
            {x | birkhoffAverage ℝ T (fun y => f y) (n + 1) x ≤ (q : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)}
          else univ := by
        ext x; simp only [subSet, mem_iInter, mem_iUnion]
        exact ⟨fun h k => by
          obtain ⟨K, hK⟩ := h k
          exact ⟨K, fun n => by split_ifs with hn; exacts [hK n hn, mem_univ x]⟩,
          fun h k => by
            obtain ⟨K, hK⟩ := h k
            exact ⟨K, fun n hn => by have := hK n; rwa [if_pos hn] at this⟩⟩
      rw [heq]
      refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun K =>
        MeasurableSet.iInter fun n => ?_
      split_ifs
      · exact (isClosed_le (continuous_birkhoffAverage hT f (n + 1))
          continuous_const).measurableSet
      · exact MeasurableSet.univ
    have hsub_inv : ∀ q : ℚ, T ⁻¹' subSet q = subSet q := fun q => by
      have hdir : ∀ x,
          (∀ k : ℕ, ∃ K : ℕ, ∀ n ≥ K,
            birkhoffAverage ℝ T (fun y => f y) (n + 1) x ≤ (q : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) ↔
          (∀ k : ℕ, ∃ K : ℕ, ∀ n ≥ K,
            birkhoffAverage ℝ T (fun y => f y) (n + 1) (T x) ≤
              (q : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) := fun x => by
        have hstep : ∀ (a b : ℕ → ℝ),
            (∀ n, |a n - b n| ≤ 2 * B / ((n + 1 : ℕ) : ℝ)) →
            (∀ k : ℕ, ∃ K : ℕ, ∀ n ≥ K, a n ≤ (q : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) →
            (∀ k : ℕ, ∃ K : ℕ, ∀ n ≥ K, b n ≤ (q : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)) := by
          intro a b hab ha k
          obtain ⟨K1, hK1⟩ := ha (2 * k + 1)
          obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * B * ((2 * (k + 1) : ℕ) : ℝ))
          refine ⟨max K1 N0, fun n hn => ?_⟩
          have h1 := hK1 n ((le_max_left K1 N0).trans hn)
          have h2 := (abs_sub_le_iff.mp (hab n)).2
          have hsmall : 2 * B / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((2 * (k + 1) : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            have hle : (N0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
              exact_mod_cast ((le_max_right K1 N0).trans hn).trans (Nat.le_succ n)
            exact hN0.le.trans hle
          have hhalf : 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) + 1 / ((2 * (k + 1) : ℕ) : ℝ) =
              1 / ((k + 1 : ℕ) : ℝ) := by
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [show (2 * k + 1 + 1 : ℕ) = 2 * (k + 1) by omega, Nat.cast_mul, Nat.cast_ofNat]
            field_simp; ring
          linarith
        have hbd : ∀ n,
            |birkhoffAverage ℝ T (fun y => f y) (n + 1) x -
              birkhoffAverage ℝ T (fun y => f y) (n + 1) (T x)| ≤
              2 * B / ((n + 1 : ℕ) : ℝ) := fun n => by
          have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub,
            abs_mul, abs_inv, abs_of_pos hn, div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn.le)
          have hs1 : birkhoffSum T (fun y => f y) (n + 2) x =
              birkhoffSum T (fun y => f y) (n + 1) x + f (T^[n + 1] x) := by
            simp [birkhoffSum, Finset.sum_range_succ]
          have hs2 : birkhoffSum T (fun y => f y) (n + 2) x =
              f x + birkhoffSum T (fun y => f y) (n + 1) (T x) := by
            simp only [birkhoffSum, Finset.sum_range_succ', Function.iterate_zero_apply,
              Function.iterate_succ_apply, add_comm]
          have heq : birkhoffSum T (fun y => f y) (n + 1) x -
              birkhoffSum T (fun y => f y) (n + 1) (T x) = f x - f (T^[n + 1] x) := by linarith
          rw [heq]
          have h1 := hfB x
          have h2 := hfB (T^[n + 1] x)
          have h3 := abs_sub (f x) (f (T^[n + 1] x))
          linarith
        exact ⟨hstep _ _ hbd, hstep _ _ (fun n => by rw [abs_sub_comm]; exact hbd n)⟩
      ext x; exact (hdir x).symm
    have h01 : ∀ q : ℚ, μ (subSet q) = 0 ∨ μ (subSet q)ᶜ = 0 := fun q => by
      rcases herg.ae_empty_or_univ (hsub_meas q) (hsub_inv q) with h0 | h1
      · left; exact ae_eq_empty.mp h0
      · right; simpa [ae_eq_univ, compl_mem_ae_iff] using h1
    let Q1 : Set ℝ := {r : ℝ | ∃ q : ℚ, r = (q : ℝ) ∧ μ (subSet q)ᶜ = 0}
    obtain ⟨qhi, hqhi⟩ := exists_nat_gt B
    have hQ1ne : Q1.Nonempty := ⟨(qhi : ℚ), (qhi : ℚ), rfl, by
      rcases h01 (qhi : ℚ) with h0 | h1
      · exfalso
        have huniv : subSet (qhi : ℚ) = univ := eq_univ_of_forall fun x k =>
          ⟨0, fun n _ => by
            have hle : birkhoffAverage ℝ T (fun y => f y) (n + 1) x ≤ B := by
              have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
              rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hn]
              calc birkhoffSum T (fun y => f y) (n + 1) x
                  ≤ ∑ _j ∈ Finset.range (n + 1), B :=
                    Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hfB _)
                _ = B * ((n + 1 : ℕ) : ℝ) := by simp [mul_comm]
            have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
            have hq : B < ((qhi : ℚ) : ℝ) := by exact_mod_cast hqhi
            linarith⟩
        rw [huniv, measure_univ] at h0
        exact one_ne_zero h0
      · exact h1⟩
    have hQ1bdd : BddBelow Q1 := ⟨-B - 1, by
      rintro _ ⟨q, rfl, hq1⟩
      by_contra hlt
      have hempty : subSet q = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        obtain ⟨K, hK⟩ := hx 0
        have h1 := hK K le_rfl
        have hge : -B ≤ birkhoffAverage ℝ T (fun y => f y) (K + 1) x := by
          have hn : (0 : ℝ) < (K + 1 : ℕ) := by positivity
          rw [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hn]
          calc (-B) * ((K + 1 : ℕ) : ℝ)
              = ∑ _j ∈ Finset.range (K + 1), (-B) := by simp [mul_comm]
            _ ≤ birkhoffSum T (fun y => f y) (K + 1) x :=
                Finset.sum_le_sum fun j _ => (abs_le.mp (hfB _)).1
        simp only [Nat.zero_add, Nat.cast_one, div_one] at h1
        linarith
      rw [hempty, compl_empty, measure_univ] at hq1
      exact one_ne_zero hq1⟩
    let c0 : ℝ := sInf Q1
    have hlim_c0 : ∀ᵐ x ∂μ,
        Tendsto (fun n : ℕ => birkhoffAverage ℝ T (fun y => f y) n x) atTop (𝓝 c0) := by
      let exSet : Set X := ⋃ q : ℚ, if μ (subSet q) = 0 then subSet q else (subSet q)ᶜ
      have hex0 : μ exSet = 0 := measure_iUnion_null fun q => by
        split_ifs with h0
        · exact h0
        · exact (h01 q).resolve_left h0
      filter_upwards [hae, compl_mem_ae_iff.mpr hex0] with x ⟨c, hc⟩ hnx
      have hce : c = c0 := by
        refine le_antisymm ?_ ?_
        · by_contra hgt
          rw [not_le] at hgt
          have ⟨r, hrQ, hrc⟩ : ∃ r ∈ Q1, r < c := by
            by_contra hnot
            have hge : c ≤ sInf Q1 :=
              le_csInf hQ1ne fun r hr => le_of_not_gt fun h => hnot ⟨r, hr, h⟩
            linarith
          obtain ⟨q, rfl, hq1⟩ := hrQ
          have hq_ne0 : μ (subSet q) ≠ 0 := fun h0 => by
            have : (1 : ℝ≥0∞) ≤ 0 := by
              calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
                _ = μ (subSet q ∪ (subSet q)ᶜ) := by rw [union_compl_self]
                _ ≤ μ (subSet q) + μ (subSet q)ᶜ := measure_union_le _ _
                _ = 0 := by rw [h0, hq1, add_zero]
            exact not_lt_of_ge this zero_lt_one
          have hxq : x ∈ subSet q := by
            by_contra hnot
            exact hnx (mem_iUnion.mpr ⟨q, by rw [if_neg hq_ne0]; exact hnot⟩)
          have hcle : c ≤ (q : ℝ) := by
            by_contra hlt
            obtain ⟨k, hk⟩ := exists_nat_gt (1 / (c - (q : ℝ)))
            obtain ⟨K, hK⟩ := hxq k
            have hle : c ≤ (q : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) :=
              le_of_tendsto (hc.comp (tendsto_add_atTop_nat 1))
                (by filter_upwards [eventually_ge_atTop K] with n hn; exact hK n hn)
            have hsmall : 1 / ((k + 1 : ℕ) : ℝ) < c - (q : ℝ) := by
              rw [div_lt_iff₀ (by positivity)]
              have hpos : 0 < c - (q : ℝ) := by linarith
              have h1 : 1 < (k : ℝ) * (c - (q : ℝ)) := (div_lt_iff₀ hpos).mp hk
              have h2 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
              nlinarith
            linarith
          linarith
        · by_contra hlt
          rw [not_le] at hlt
          obtain ⟨q, hcq, hqc0⟩ := exists_rat_btwn hlt
          have hxq : x ∈ subSet q := fun k => by
            have hpos : (0 : ℝ) < (q : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) - c := by
              have : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
              linarith
            obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hc.comp (tendsto_add_atTop_nat 1)) _ hpos
            exact ⟨K, fun n hn => by
              have hKn := hK n hn; rw [Real.dist_eq, abs_lt] at hKn
              have hlt1 : birkhoffAverage ℝ T (fun y => f y) (n + 1) x - c <
                  (q : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) - c := hKn.2
              linarith⟩
          have hq_ne0 : μ (subSet q) ≠ 0 := fun h0 =>
            hnx (mem_iUnion.mpr ⟨q, by rw [if_pos h0]; exact hxq⟩)
          have hq1 : μ (subSet q)ᶜ = 0 := (h01 q).resolve_left hq_ne0
          have hc0_le : c0 ≤ (q : ℝ) := csInf_le hQ1bdd ⟨q, rfl, hq1⟩
          linarith
      rwa [hce] at hc
    have hc0_bd : |c0| ≤ B := by
      obtain ⟨x, hx⟩ := hlim_c0.exists
      exact le_of_tendsto (hx.comp (tendsto_add_atTop_nat 1)).abs
        (Eventually.of_forall fun n => by
          have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          change |((n + 1 : ℕ) : ℝ)⁻¹ • birkhoffSum T (fun y => f y) (n + 1) x| ≤ B
          rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn, inv_mul_le_iff₀ hn]
          calc |birkhoffSum T (fun y => f y) (n + 1) x|
              ≤ ∑ j ∈ Finset.range (n + 1), |f (T^[j] x)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range (n + 1), B := Finset.sum_le_sum fun j _ => hfB _
            _ = ((n + 1 : ℕ) : ℝ) * B := by simp)
    have hint_lim := bounded_ae_tendsto_integral μ B hB
      (fun n => (continuous_birkhoffAverage hT f (n + 1)).measurable)
      measurable_const
      (fun n x => by
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        change |((n + 1 : ℕ) : ℝ)⁻¹ • birkhoffSum T (fun y => f y) (n + 1) x| ≤ B
        rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn, inv_mul_le_iff₀ hn]
        calc |birkhoffSum T (fun y => f y) (n + 1) x|
            ≤ ∑ j ∈ Finset.range (n + 1), |f (T^[j] x)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (n + 1), B := Finset.sum_le_sum fun j _ => hfB _
          _ = ((n + 1 : ℕ) : ℝ) * B := by simp)
      (fun _ => hc0_bd)
      (hlim_c0.mono fun x hx => hx.comp (tendsto_add_atTop_nat 1))
    have hint_eq : ∀ n,
        ∫ y, birkhoffAverage ℝ T (fun z => f z) (n + 1) y ∂μ = ∫ y, f y ∂μ := fun n => by
      have hiter : ∀ k, ∫ y, f (T^[k] y) ∂μ = ∫ y, f y ∂μ := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          have hfm : Continuous (fun y => f (T^[m] y)) := f.continuous.comp (hT.iterate m)
          have hm := integral_map (μ := μ) hT.aemeasurable hfm.aestronglyMeasurable
          rw [hinv] at hm
          calc ∫ y, f (T^[m + 1] y) ∂μ
              = ∫ y, f (T^[m] (T y)) ∂μ := by simp only [Function.iterate_succ_apply]
            _ = ∫ y, f (T^[m] y) ∂μ := hm.symm
            _ = ∫ y, f y ∂μ := ih
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      have hsum_int : ∀ k ∈ Finset.range (n + 1), Integrable (fun a => f (T^[k] a)) μ :=
        fun k _ => (f.continuous.comp (hT.iterate k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace (fun a => f (T^[k] a)))
      rw [integral_const_mul, integral_finsetSum _ hsum_int]
      simp_rw [hiter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact inv_mul_cancel_left₀ hn _
    simp_rw [hint_eq] at hint_lim
    have hc0_eq : c0 = ∫ y, f y ∂μ := by
      have h1 : ∫ _ : X, c0 ∂μ = c0 := by simp [probReal_univ]
      rw [h1] at hint_lim
      exact (tendsto_nhds_unique tendsto_const_nhds hint_lim).symm
    rwa [hc0_eq] at hlim_c0
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
      Tendsto (fun n : ℕ => birkhoffAverage ℝ T (fun y => D k y) n x)
        atTop (𝓝 (∫ y, D k y ∂μ)) :=
    ae_all_iff.mpr fun k => hsingle (D k)
  have hae_gen : ∀ᵐ x ∂μ, x ∈ genericPoints T μ :=
    hall.mono fun x hx => genericPoints_mem_of_dense_seq T μ hD hx
  have h1 : μ (genericPoints T μ) = 1 := by
    have hc : μ (genericPoints T μ)ᶜ = 0 := ae_iff.mp hae_gen
    have hmeas : MeasurableSet (genericPoints T μ) := by
      obtain ⟨G, hGF, hGeq⟩ := genericPoints_isFSigmaDelta hT μ
      rw [hGeq]
      refine MeasurableSet.iInter fun n => ?_
      obtain ⟨Fn, hFcl, hFneq⟩ := hGF n
      rw [hFneq]
      exact MeasurableSet.iUnion fun m => (hFcl m).measurableSet
    exact (prob_compl_eq_zero_iff hmeas).mp hc
  exact ⟨hae_gen, h1⟩

end GeneralTheory

/-- The four block species used in the multiscale minimal subshift construction. -/
inductive BlockTag : Type
  | A : BlockTag
  | B : BlockTag
  | C : BlockTag
  | D : BlockTag

/-- Multiplicity parameter `m_k = 4 ^ (k + 2)` at scale `k`. -/
def multParam (k : ℕ) : ℕ := 4 ^ (k + 2)

/-- Common block length `p_k` at scale `k`, with `p_0 = 2` and `p_{k + 1} = 2 m_k p_k`. -/
def blockLen : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 * multParam k * blockLen k

/-- Child block species at slot `j in {0, ..., 2 m_k - 1}` of a level-`(k + 1)` block of tag `t`. -/
def childTag (t : BlockTag) (k j : ℕ) : BlockTag :=
  match t with
  | BlockTag.A =>
      if j < multParam k then BlockTag.A
      else if j = multParam k then BlockTag.C
      else if j = multParam k + 1 then BlockTag.B
      else BlockTag.A
  | BlockTag.B =>
      if j < multParam k then BlockTag.B
      else if j = multParam k then BlockTag.C
      else if j = multParam k + 1 then BlockTag.A
      else BlockTag.B
  | BlockTag.C =>
      if j = 0 then BlockTag.C else BlockTag.D
  | BlockTag.D =>
      if j % 2 = 0 then BlockTag.A else BlockTag.B

/-- Boolean symbol at index `i < p_k` of the level-`k` block of species `t`. -/
def blockSym : ℕ → BlockTag → ℕ → Bool
  | 0, BlockTag.A, _ => false
  | 0, BlockTag.B, _ => true
  | 0, BlockTag.C, i => i % 2 == 1
  | 0, BlockTag.D, i => i % 2 == 0
  | k + 1, t, i => blockSym k (childTag t k (i / blockLen k)) (i % blockLen k)

/-- The one-sided shift `sigma(x)(n) = x(n + 1)` on `Nat -> Bool`. -/
def rawShift (x : ℕ → Bool) (n : ℕ) : Bool := x (n + 1)

/-- The chameleon sequence `omegaStar = lim_k C_k` whose `p_k`-prefix is `C_k` for every `k`. -/
def omegaStar (n : ℕ) : Bool := blockSym n BlockTag.C n

/-- The `A`-branch predecessor sequence of depth `s`, agreeing with the `s`-suffix of `A_k`
followed by `omegaStar`. -/
def branchSeqA (s n : ℕ) : Bool :=
  if n < s then blockSym s BlockTag.A (blockLen s - s + n) else omegaStar (n - s)

/-- The `B`-branch predecessor sequence of depth `s`, agreeing with the `s`-suffix of `B_k`
followed by `omegaStar`. -/
def branchSeqB (s n : ℕ) : Bool :=
  if n < s then blockSym s BlockTag.B (blockLen s - s + n) else omegaStar (n - s)

/-- The closed orbit-closure set defining the four-block minimal subshift in `Nat -> Bool`. -/
def subshiftSet : Set (ℕ → Bool) := closure (Set.range (fun n : ℕ => rawShift^[n] omegaStar))

/-- The four-block minimal Cantor subshift, equipped with the subspace topology and Borel
sigma-algebra from `Nat -> Bool`. -/
abbrev Subshift : Type := {x : ℕ → Bool // x ∈ subshiftSet}

/-- Shift invariance of `subshiftSet`. -/
theorem rawShift_mem_subshiftSet {x : ℕ → Bool} (hx : x ∈ subshiftSet) :
    rawShift x ∈ subshiftSet :=
  (image_closure_subset_closure_image (continuous_pi fun n => continuous_apply (n + 1))).trans
    (closure_mono (by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n + 1, Function.iterate_succ_apply' rawShift n omegaStar⟩))
    ⟨x, hx, rfl⟩

/-- The continuous shift map `shiftMap` on the minimal Cantor subshift `Subshift`. -/
def shiftMap (x : Subshift) : Subshift := ⟨rawShift x.1, rawShift_mem_subshiftSet x.2⟩

/-- Continuity of `shiftMap` on `Subshift`. -/
theorem shiftMap_continuous : Continuous shiftMap :=
  ((continuous_pi fun n => continuous_apply (n + 1)).comp continuous_subtype_val).subtype_mk _

/-- The chameleon basepoint `omegaPoint` in `Subshift` with underlying sequence `omegaStar`. -/
def omegaPoint : Subshift := ⟨omegaStar, subset_closure ⟨0, rfl⟩⟩

/-- Compactness of `Subshift` as a closed subspace of `Nat -> Bool`. -/
theorem subshift_compactSpace : CompactSpace Subshift :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

section SubshiftCombinatorics

open Filter Finset Topology

private theorem multParam_ge (k : ℕ) : 16 ≤ multParam k := by
  unfold multParam
  calc 16 = 4 ^ 2 := by norm_num
    _ ≤ 4 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 2 k)

private theorem multParam_pos (k : ℕ) : 0 < multParam k :=
  lt_of_lt_of_le (by norm_num) (multParam_ge k)

private theorem two_multParam_pos (k : ℕ) : 0 < 2 * multParam k :=
  Nat.mul_pos (by norm_num) (multParam_pos k)

private theorem blockLen_pos : ∀ k : ℕ, 0 < blockLen k
  | 0 => by simp [blockLen]
  | k + 1 => Nat.mul_pos (two_multParam_pos k) (blockLen_pos k)

private theorem blockLen_ge_pow (k : ℕ) : 2 * 32 ^ k ≤ blockLen k := by
  induction k with
  | zero => simp [blockLen]
  | succ m ih =>
    have hm : 32 ≤ 2 * multParam m := by
      have := multParam_ge m
      omega
    calc 2 * 32 ^ (m + 1) = 32 * (2 * 32 ^ m) := by ring
      _ ≤ (2 * multParam m) * blockLen m := Nat.mul_le_mul hm ih
      _ = blockLen (m + 1) := rfl

private theorem lt_blockLen (n : ℕ) : n < blockLen n := by
  induction n with
  | zero => simp [blockLen]
  | succ k ih =>
    have h1 : 32 ≤ 2 * multParam k := by
      have := multParam_ge k
      omega
    have h2 : 2 ≤ blockLen k := le_trans (by
      calc 2 = 2 * 1 := by norm_num
        _ ≤ 2 * 32 ^ k := Nat.mul_le_mul_left 2 (Nat.one_le_pow k 32 (by norm_num)))
      (blockLen_ge_pow k)
    have h3 : 32 * blockLen k ≤ blockLen (k + 1) := Nat.mul_le_mul_right (blockLen k) h1
    omega

private theorem blockLen_strictMono : StrictMono blockLen :=
  strictMono_nat_of_lt_succ fun k => by
    have h1 : 32 ≤ 2 * multParam k := by
      have := multParam_ge k
      omega
    have h2 := blockLen_pos k
    calc blockLen k = 1 * blockLen k := (one_mul _).symm
      _ < (2 * multParam k) * blockLen k := Nat.mul_lt_mul_of_pos_right (by omega) h2
      _ = blockLen (k + 1) := rfl

private theorem blockLen_mono {j k : ℕ} (h : j ≤ k) : blockLen j ≤ blockLen k :=
  blockLen_strictMono.monotone h

private theorem blockLen_dvd {j k : ℕ} (h : j ≤ k) : blockLen j ∣ blockLen k := by
  induction h with
  | refl => exact dvd_rfl
  | @step m _ ih => exact dvd_trans ih (dvd_mul_left (blockLen m) (2 * multParam m))

private theorem blockLen_eq_two_pow (k : ℕ) : ∃ e : ℕ, 1 ≤ e ∧ blockLen k = 2 ^ e := by
  induction k with
  | zero => exact ⟨1, le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨e, he, hlen⟩ := ih
    refine ⟨1 + 2 * (m + 2) + e, by omega, ?_⟩
    have hmp : multParam m = 2 ^ (2 * (m + 2)) := by
      unfold multParam
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    calc blockLen (m + 1) = 2 ^ 1 * 2 ^ (2 * (m + 2)) * 2 ^ e := by simp [blockLen, hmp, hlen]
      _ = 2 ^ (1 + 2 * (m + 2) + e) := by rw [← pow_add, ← pow_add]

private theorem blockSym_slot (k : ℕ) (t : BlockTag) (j : ℕ) {r : ℕ} (hr : r < blockLen k) :
    blockSym (k + 1) t (j * blockLen k + r) = blockSym k (childTag t k j) r := by
  have hp : 0 < blockLen k := blockLen_pos k
  have hdiv : (j * blockLen k + r) / blockLen k = j := by
    rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
  have hmod : (j * blockLen k + r) % blockLen k = r := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp [blockSym, hdiv, hmod]

private theorem blockSym_C_prefix {j k : ℕ} (hjk : j ≤ k) {i : ℕ} (hi : i < blockLen j) :
    blockSym k BlockTag.C i = blockSym j BlockTag.C i := by
  induction hjk with
  | refl => rfl
  | @step m hjm ih =>
    have him : i < blockLen m := lt_of_lt_of_le hi (blockLen_mono hjm)
    have h0 := blockSym_slot m BlockTag.C 0 him
    simp only [zero_mul, zero_add, childTag, ↓reduceIte] at h0
    rw [h0, ih]

private theorem omegaStar_eq_blockSym {k i : ℕ} (hi : i < blockLen k) :
    omegaStar i = blockSym k BlockTag.C i := by
  unfold omegaStar
  rcases le_total i k with hik | hki
  · exact (blockSym_C_prefix hik (lt_blockLen i)).symm
  · exact blockSym_C_prefix hki hi

private theorem rawShift_iterate_apply (x : ℕ → Bool) (m n : ℕ) :
    rawShift^[m] x n = x (m + n) := by
  induction m generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rawShift, ih]
    congr 1
    omega

private theorem rawShift_continuous : Continuous rawShift :=
  continuous_pi fun n => continuous_apply (n + 1)

private theorem mem_subshiftSet_iff (x : ℕ → Bool) :
    x ∈ subshiftSet ↔ ∀ L : ℕ, ∃ n : ℕ, ∀ i < L, x i = omegaStar (n + i) := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  rw [subshiftSet, Metric.mem_closure_iff]
  constructor
  · intro hx L
    obtain ⟨_, ⟨n, rfl⟩, hdist⟩ := hx ((1 / 2 : ℝ) ^ L) (by positivity)
    refine ⟨n, fun i hi => ?_⟩
    have hdist' : dist (rawShift^[n] omegaStar) x < (1 / 2 : ℝ) ^ L := by
      rwa [PiNat.dist_comm]
    have heq : rawShift^[n] omegaStar i = x i :=
      PiNat.apply_eq_of_dist_lt hdist' hi.le
    rw [← heq, rawShift_iterate_apply]
  · intro hx ε hε
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨n, hn⟩ := hx (L + 1)
    refine ⟨rawShift^[n] omegaStar, ⟨n, rfl⟩, ?_⟩
    have hcyl : rawShift^[n] omegaStar ∈ PiNat.cylinder x (L + 1) :=
      PiNat.mem_cylinder_iff.mpr fun i hi => by
        rw [rawShift_iterate_apply, hn i hi]
    have hle : dist x (rawShift^[n] omegaStar) ≤ (1 / 2 : ℝ) ^ (L + 1) := by
      rw [PiNat.dist_comm]
      exact PiNat.mem_cylinder_iff_dist_le.mp hcyl
    have hlt : (1 / 2 : ℝ) ^ (L + 1) < (1 / 2 : ℝ) ^ L :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self L)
    exact lt_of_le_of_lt hle (lt_trans hlt hL)

private def subTile : ℕ → BlockTag → ℕ → ℕ → BlockTag
  | 0, t, _, _ => t
  | d + 1, t, k, q =>
      childTag (subTile d t (k + 1) (q / (2 * multParam k))) k (q % (2 * multParam k))

private theorem blockSym_add_subTile_lt : ∀ (d k : ℕ) (t : BlockTag) {q r : ℕ},
    q * blockLen k < blockLen (k + d) → r < blockLen k →
    blockSym (k + d) t (q * blockLen k + r) = blockSym k (subTile d t k q) r
  | 0, k, t, q, r, hq, _ => by
    have hq0 : q = 0 := by
      by_contra hne
      have h1 : blockLen k ≤ q * blockLen k := by
        simpa using Nat.mul_le_mul_right (blockLen k) (Nat.one_le_iff_ne_zero.mpr hne)
      simp only [add_zero] at hq
      omega
    subst hq0
    simp [subTile]
  | d + 1, k, t, q, r, hq, hr => by
    have hm : 0 < 2 * multParam k := two_multParam_pos k
    set Q := q / (2 * multParam k)
    set j := q % (2 * multParam k)
    have hqeq : q = Q * (2 * multParam k) + j := by rw [mul_comm Q, Nat.div_add_mod]
    have hj : j < 2 * multParam k := Nat.mod_lt q hm
    have hrem : j * blockLen k + r < blockLen (k + 1) := by
      calc j * blockLen k + r < j * blockLen k + blockLen k := Nat.add_lt_add_left hr _
        _ = (j + 1) * blockLen k := by ring
        _ ≤ (2 * multParam k) * blockLen k := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
        _ = blockLen (k + 1) := rfl
    have harith : q * blockLen k + r = Q * blockLen (k + 1) + (j * blockLen k + r) := by
      rw [hqeq]; simp only [blockLen]; ring
    have hkd : k + (d + 1) = (k + 1) + d := by omega
    have hQlt : Q * blockLen (k + 1) < blockLen ((k + 1) + d) := by
      rw [← hkd]
      refine lt_of_le_of_lt ?_ hq
      rw [hqeq]
      calc Q * blockLen (k + 1) = (Q * (2 * multParam k)) * blockLen k := by
            simp only [blockLen]; ring
        _ ≤ (Q * (2 * multParam k) + j) * blockLen k :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    rw [hkd, harith, blockSym_add_subTile_lt d (k + 1) t hQlt hrem,
      blockSym_slot k _ j hr, subTile]

private theorem subTile_C_prefix : ∀ (d k q : ℕ),
    (q + 1) * blockLen k ≤ blockLen (k + d) →
    subTile (d + 1) BlockTag.C k q = subTile d BlockTag.C k q
  | 0, k, q, hq => by
    have hq0 : q = 0 := by
      have hp := blockLen_pos k
      by_contra hne
      have h2 : 2 * blockLen k ≤ (q + 1) * blockLen k :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [add_zero] at hq
      omega
    subst hq0
    simp [subTile, childTag]
  | d + 1, k, q, hq => by
    set Q := q / (2 * multParam k)
    set j := q % (2 * multParam k)
    have hQ : (Q + 1) * blockLen (k + 1) ≤ blockLen ((k + 1) + d) := by
      obtain ⟨M, hM⟩ := blockLen_dvd (show k + 1 ≤ (k + 1) + d by omega)
      have hkd : k + (d + 1) = (k + 1) + d := by omega
      rw [hkd, hM] at hq
      rw [hM, mul_comm (Q + 1)]
      refine Nat.mul_le_mul_left _ ?_
      by_contra hgt
      have hQM : M ≤ Q := by omega
      have h1 : blockLen (k + 1) * M ≤ q * blockLen k := by
        calc blockLen (k + 1) * M ≤ blockLen (k + 1) * Q := Nat.mul_le_mul_left _ hQM
          _ = (2 * multParam k * Q) * blockLen k := by simp only [blockLen]; ring
          _ ≤ (2 * multParam k * Q + j) * blockLen k :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          _ = q * blockLen k := by
            have hd : 2 * multParam k * Q + j = q := Nat.div_add_mod q (2 * multParam k)
            rw [hd]
      have hp := blockLen_pos k
      have : (q + 1) * blockLen k = q * blockLen k + blockLen k := by ring
      omega
    exact congrArg (fun t => childTag t k j) (subTile_C_prefix d (k + 1) Q hQ)

private def omegaTile (k q : ℕ) : BlockTag :=
  subTile (q + 1) BlockTag.C k q

private theorem tile_bound (k q : ℕ) : (q + 1) * blockLen k ≤ blockLen (k + (q + 1)) := by
  induction q with
  | zero => simpa using blockLen_mono (Nat.le_succ k)
  | succ m ih =>
    have h1 : 2 ≤ 2 * multParam (k + (m + 1)) := by
      have := multParam_ge (k + (m + 1)); omega
    have h2 : k + (m + 1 + 1) = (k + (m + 1)) + 1 := by omega
    rw [h2, blockLen]
    calc (m + 1 + 1) * blockLen k ≤ 2 * ((m + 1) * blockLen k) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 * blockLen (k + (m + 1)) := Nat.mul_le_mul_left 2 ih
      _ ≤ (2 * multParam (k + (m + 1))) * blockLen (k + (m + 1)) :=
        Nat.mul_le_mul_right _ h1

private theorem subTile_eq_omegaTile {d k q : ℕ} (hq : (q + 1) * blockLen k ≤ blockLen (k + d)) :
    subTile d BlockTag.C k q = omegaTile k q := by
  have step : ∀ a b : ℕ, a ≤ b → (q + 1) * blockLen k ≤ blockLen (k + a) →
      subTile b BlockTag.C k q = subTile a BlockTag.C k q := by
    intro a b hab ha
    induction hab with
    | refl => rfl
    | @step c hac ih =>
      rw [subTile_C_prefix c k q (le_trans ha (blockLen_mono (Nat.add_le_add_left hac k))),
        ih]
  unfold omegaTile
  rcases le_total d (q + 1) with h | h
  · exact (step d (q + 1) h hq).symm
  · exact step (q + 1) d h (tile_bound k q)

private theorem omegaStar_tile (k q : ℕ) {r : ℕ} (hr : r < blockLen k) :
    omegaStar (q * blockLen k + r) = blockSym k (omegaTile k q) r := by
  have hb := tile_bound k q
  have hlt : q * blockLen k + r < blockLen (k + (q + 1)) := by
    calc q * blockLen k + r < q * blockLen k + blockLen k := Nat.add_lt_add_left hr _
      _ = (q + 1) * blockLen k := by ring
      _ ≤ blockLen (k + (q + 1)) := hb
  have hq : q * blockLen k < blockLen (k + (q + 1)) := lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  rw [omegaStar_eq_blockSym hlt, blockSym_add_subTile_lt (q + 1) k BlockTag.C hq hr, omegaTile]

private theorem omegaTile_parent (k q : ℕ) :
    omegaTile k q =
      childTag (omegaTile (k + 1) (q / (2 * multParam k))) k (q % (2 * multParam k)) := by
  have h1 : (q + 1) * blockLen k ≤ blockLen (k + (q / (2 * multParam k) + 2)) := by
    have hQ := tile_bound (k + 1) (q / (2 * multParam k))
    have hmod : q % (2 * multParam k) < 2 * multParam k := Nat.mod_lt q (two_multParam_pos k)
    have hdiv : 2 * multParam k * (q / (2 * multParam k)) + q % (2 * multParam k) = q :=
      Nat.div_add_mod q (2 * multParam k)
    have hle : q + 1 ≤ (q / (2 * multParam k) + 1) * (2 * multParam k) := by
      have hrw : (q / (2 * multParam k) + 1) * (2 * multParam k) =
          2 * multParam k * (q / (2 * multParam k)) + 2 * multParam k := by ring
      omega
    calc (q + 1) * blockLen k
        ≤ ((q / (2 * multParam k) + 1) * (2 * multParam k)) * blockLen k :=
          Nat.mul_le_mul_right _ hle
      _ = (q / (2 * multParam k) + 1) * blockLen (k + 1) := by simp only [blockLen]; ring
      _ ≤ blockLen ((k + 1) + (q / (2 * multParam k) + 1)) := hQ
      _ = blockLen (k + (q / (2 * multParam k) + 2)) := by congr 1; omega
  rw [← subTile_eq_omegaTile h1]
  rfl

private def blockContains (k : ℕ) (s : BlockTag) (m : ℕ) (t : BlockTag) : Prop :=
  ∃ off : ℕ, off + blockLen k ≤ blockLen m ∧
    ∀ i < blockLen k, blockSym m t (off + i) = blockSym k s i

private theorem blockContains_child (k : ℕ) (t : BlockTag) {j : ℕ} (hj : j < 2 * multParam k) :
    blockContains k (childTag t k j) (k + 1) t := by
  refine ⟨j * blockLen k, ?_, fun i hi => blockSym_slot k t j hi⟩
  calc j * blockLen k + blockLen k = (j + 1) * blockLen k := by ring
    _ ≤ (2 * multParam k) * blockLen k := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    _ = blockLen (k + 1) := rfl

private theorem blockContains_trans {k₁ k₂ k₃ : ℕ} {t₁ t₂ t₃ : BlockTag}
    (h12 : blockContains k₁ t₁ k₂ t₂) (h23 : blockContains k₂ t₂ k₃ t₃) :
    blockContains k₁ t₁ k₃ t₃ := by
  obtain ⟨o₁, ho₁, h₁⟩ := h12
  obtain ⟨o₂, ho₂, h₂⟩ := h23
  refine ⟨o₂ + o₁, by omega, fun i hi => ?_⟩
  rw [add_assoc, h₂ (o₁ + i) (by omega), h₁ i hi]

private theorem childTag_A_zero (k : ℕ) : childTag BlockTag.A k 0 = BlockTag.A := by
  simp [childTag, multParam_pos k]

private theorem childTag_A_mid (k : ℕ) : childTag BlockTag.A k (multParam k) = BlockTag.C := by
  simp [childTag]

private theorem childTag_A_mid_succ (k : ℕ) :
    childTag BlockTag.A k (multParam k + 1) = BlockTag.B := by
  simp [childTag]

private theorem childTag_A_last (k : ℕ) :
    childTag BlockTag.A k (2 * multParam k - 1) = BlockTag.A := by
  have hm := multParam_ge k
  have h1 : ¬ (2 * multParam k - 1 < multParam k) := by omega
  have h2 : 2 * multParam k - 1 ≠ multParam k := by omega
  have h3 : 2 * multParam k - 1 ≠ multParam k + 1 := by omega
  simp [childTag, h1, h2, h3]

private theorem childTag_B_zero (k : ℕ) : childTag BlockTag.B k 0 = BlockTag.B := by
  simp [childTag, multParam_pos k]

private theorem childTag_B_mid (k : ℕ) : childTag BlockTag.B k (multParam k) = BlockTag.C := by
  simp [childTag]

private theorem childTag_B_mid_succ (k : ℕ) :
    childTag BlockTag.B k (multParam k + 1) = BlockTag.A := by
  simp [childTag]

private theorem childTag_B_last (k : ℕ) :
    childTag BlockTag.B k (2 * multParam k - 1) = BlockTag.B := by
  have hm := multParam_ge k
  have h1 : ¬ (2 * multParam k - 1 < multParam k) := by omega
  have h2 : 2 * multParam k - 1 ≠ multParam k := by omega
  have h3 : 2 * multParam k - 1 ≠ multParam k + 1 := by omega
  simp [childTag, h1, h2, h3]

private theorem blockContains_C_step2 (k : ℕ) (t : BlockTag) :
    blockContains k BlockTag.C (k + 2) t := by
  have hm0 := multParam_ge k
  have hm1 := multParam_ge (k + 1)
  have hCA : blockContains k BlockTag.C (k + 1) BlockTag.A := by
    have h := blockContains_child k BlockTag.A (show multParam k < 2 * multParam k by omega)
    rwa [childTag_A_mid] at h
  have hCB : blockContains k BlockTag.C (k + 1) BlockTag.B := by
    have h := blockContains_child k BlockTag.B (show multParam k < 2 * multParam k by omega)
    rwa [childTag_B_mid] at h
  have hCC : blockContains k BlockTag.C (k + 1) BlockTag.C := by
    have h := blockContains_child k BlockTag.C (show 0 < 2 * multParam k by omega)
    simpa [childTag] using h
  cases t with
  | A =>
    refine blockContains_trans hCA ?_
    have h := blockContains_child (k + 1) BlockTag.A
      (show 0 < 2 * multParam (k + 1) by omega)
    rwa [childTag_A_zero] at h
  | B =>
    refine blockContains_trans hCB ?_
    have h := blockContains_child (k + 1) BlockTag.B
      (show 0 < 2 * multParam (k + 1) by omega)
    rwa [childTag_B_zero] at h
  | C =>
    refine blockContains_trans hCC ?_
    have h := blockContains_child (k + 1) BlockTag.C
      (show 0 < 2 * multParam (k + 1) by omega)
    simpa [childTag] using h
  | D =>
    refine blockContains_trans hCA ?_
    have h := blockContains_child (k + 1) BlockTag.D
      (show 0 < 2 * multParam (k + 1) by omega)
    simpa [childTag] using h

private theorem block_appears_in_subshift (k : ℕ) (t : BlockTag) :
    ∃ x : Subshift, ∀ i < blockLen k, x.1 i = blockSym k t i := by
  have hm := multParam_ge k
  have hcont : blockContains k t (k + 2) BlockTag.C := by
    have hD1 : blockContains (k + 1) BlockTag.D (k + 2) BlockTag.C := by
      have h := blockContains_child (k + 1) BlockTag.C
        (show 1 < 2 * multParam (k + 1) by have := multParam_ge (k + 1); omega)
      simpa [childTag] using h
    cases t with
    | A =>
      refine blockContains_trans ?_ hD1
      have h := blockContains_child k BlockTag.D (show 0 < 2 * multParam k by omega)
      simpa [childTag] using h
    | B =>
      refine blockContains_trans ?_ hD1
      have h := blockContains_child k BlockTag.D (show 1 < 2 * multParam k by omega)
      simpa [childTag] using h
    | C => exact blockContains_C_step2 k BlockTag.C
    | D =>
      have h := blockContains_child k BlockTag.C (show 1 < 2 * multParam k by omega)
      have h1 : blockContains k BlockTag.D (k + 1) BlockTag.C := by simpa [childTag] using h
      refine blockContains_trans h1 ?_
      have h2 := blockContains_child (k + 1) BlockTag.C
        (show 0 < 2 * multParam (k + 1) by have := multParam_ge (k + 1); omega)
      simpa [childTag] using h2
  obtain ⟨off, hoff, heq⟩ := hcont
  refine ⟨⟨rawShift^[off] omegaStar, subset_closure ⟨off, rfl⟩⟩, fun i hi => ?_⟩
  change rawShift^[off] omegaStar i = blockSym k t i
  rw [rawShift_iterate_apply, omegaStar_eq_blockSym (show off + i < blockLen (k + 2) by omega),
    heq i hi]

private theorem shiftMap_iterate_val (x : Subshift) (m : ℕ) :
    (shiftMap^[m] x).1 = rawShift^[m] x.1 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', shiftMap, ih]

/-- Strict minimality of the four-block Cantor subshift `(Subshift, shiftMap)`. -/
theorem shiftMap_isMinimal : IsMinimalSystem shiftMap := by
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  intro A hAcl hAne hAinv
  have hiter : ∀ y ∈ A, ∀ m : ℕ, shiftMap^[m] y ∈ A := by
    intro y hy m
    induction m with
    | zero => exact hy
    | succ k ih =>
      have : shiftMap (shiftMap^[k] y) ∈ A := hAinv ⟨shiftMap^[k] y, ih, rfl⟩
      rwa [Function.iterate_succ_apply']
  obtain ⟨y, hy⟩ := hAne
  have homega : omegaPoint ∈ A := by
    have hmem : ∀ L : ℕ, ∃ z ∈ A, ∀ i < L, z.1 i = omegaPoint.1 i := by
      intro k
      set P := blockLen (k + 2)
      have hPpos : 0 < P := blockLen_pos (k + 2)
      obtain ⟨n, hn⟩ := (mem_subshiftSet_iff y.1).mp y.2 (2 * P)
      set q := n / P + 1
      have hq1 : n ≤ q * P := by
        have hlt : n % P < P := Nat.mod_lt n hPpos
        have hdiv : P * (n / P) + n % P = n := Nat.div_add_mod n P
        have hrw : q * P = P * (n / P) + P := by dsimp [q]; ring
        omega
      have hq2 : q * P + P ≤ n + 2 * P := by
        have hdiv : P * (n / P) + n % P = n := Nat.div_add_mod n P
        have hrw : q * P + P = P * (n / P) + 2 * P := by dsimp [q]; ring
        omega
      obtain ⟨off, hoff, hC⟩ := blockContains_C_step2 k (omegaTile (k + 2) q)
      have hoffP : off + blockLen k ≤ P := hoff
      set m := q * P - n + off
      refine ⟨shiftMap^[m] y, hiter y hy m, fun i hi => ?_⟩
      have hik : i < blockLen k := lt_trans hi (lt_blockLen k)
      have hmi : m + i < 2 * P := by omega
      have hadd : n + (m + i) = q * P + (off + i) := by omega
      have h1 : (shiftMap^[m] y).1 i = y.1 (m + i) := by
        rw [shiftMap_iterate_val, rawShift_iterate_apply]
      rw [h1, hn (m + i) hmi, hadd,
        omegaStar_tile (k + 2) q (show off + i < P by omega), hC i hik]
      exact (omegaStar_eq_blockSym hik).symm
    by_contra hnotA
    have hopen : IsOpen Aᶜ := hAcl.isOpen_compl
    have hopen_iff : ∃ L : ℕ, ∀ z : Subshift, (∀ i < L, z.1 i = omegaPoint.1 i) → z ∈ Aᶜ := by
      obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp hopen
      have hoU : omegaPoint.1 ∈ U := by
        have : omegaPoint ∈ Subtype.val ⁻¹' U := hUeq ▸ hnotA
        exact this
      obtain ⟨ε, hε, hball⟩ := (PiNat.isOpen_iff_dist U).mp hUopen omegaPoint.1 hoU
      obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨L + 1, fun z hz => ?_⟩
      have hcyl : z.1 ∈ PiNat.cylinder omegaPoint.1 (L + 1) :=
        PiNat.mem_cylinder_iff.mpr hz
      have hle : dist omegaPoint.1 z.1 ≤ (1 / 2 : ℝ) ^ (L + 1) := by
        rw [PiNat.dist_comm]
        exact PiNat.mem_cylinder_iff_dist_le.mp hcyl
      have hlt : (1 / 2 : ℝ) ^ (L + 1) < ε := lt_trans
        (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self L)) hL
      have hzU : z.1 ∈ U := hball z.1 (lt_of_le_of_lt hle hlt)
      have : z ∈ Subtype.val ⁻¹' U := hzU
      rwa [hUeq] at this
    obtain ⟨L, hL⟩ := hopen_iff
    obtain ⟨z, hzA, hzeq⟩ := hmem L
    exact hL z hzeq hzA
  ext x
  simp only [Set.mem_univ, iff_true]
  have _ : CompactSpace Subshift := subshift_compactSpace
  have hsub : subshiftSet ⊆ Subtype.val '' A := by
    have hclImg : IsClosed (Subtype.val '' A) :=
      (hAcl.isCompact.image continuous_subtype_val).isClosed
    refine closure_minimal ?_ hclImg
    rintro _ ⟨m, rfl⟩
    exact ⟨shiftMap^[m] omegaPoint, hiter omegaPoint homega m, shiftMap_iterate_val _ _⟩
  obtain ⟨z, hzA, hzx⟩ := hsub x.2
  exact Subtype.ext hzx ▸ hzA

/-- Number of `true` entries of `f` on `[a, a + len)`. -/
def onesIn (f : ℕ → Bool) (a len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if f (a + i) = true then 1 else 0

/-- Number of `true` entries in the level-`k` block of species `t`. -/
def blockOnes (k : ℕ) (t : BlockTag) : ℕ := onesIn (blockSym k t) 0 (blockLen k)

private theorem onesIn_add (f : ℕ → Bool) (a m n : ℕ) :
    onesIn f a (m + n) = onesIn f a m + onesIn f (a + m) n := by
  unfold onesIn
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [add_assoc]

private theorem onesIn_le (f : ℕ → Bool) (a len : ℕ) : onesIn f a len ≤ len := by
  unfold onesIn
  calc ∑ i ∈ range len, (if f (a + i) = true then 1 else 0)
      ≤ ∑ _i ∈ range len, 1 := sum_le_sum fun i _ => by split_ifs <;> omega
    _ = len := by simp

private theorem onesIn_congr {f g : ℕ → Bool} {a b len : ℕ}
    (h : ∀ i < len, f (a + i) = g (b + i)) :
    onesIn f a len = onesIn g b len := by
  unfold onesIn
  refine sum_congr rfl fun i hi => ?_
  rw [h i (mem_range.mp hi)]

private theorem onesIn_slots (f : ℕ → Bool) (a p q : ℕ) :
    onesIn f a (q * p) = ∑ j ∈ range q, onesIn f (a + j * p) p := by
  induction q with
  | zero => simp [onesIn]
  | succ m ih =>
    rw [Nat.succ_mul, onesIn_add, ih, sum_range_succ]

private theorem blockOnes_succ (k : ℕ) (t : BlockTag) :
    blockOnes (k + 1) t = ∑ j ∈ range (2 * multParam k), blockOnes k (childTag t k j) := by
  unfold blockOnes
  change onesIn (blockSym (k + 1) t) 0 ((2 * multParam k) * blockLen k) = _
  rw [onesIn_slots]
  refine sum_congr rfl fun j _ => ?_
  refine onesIn_congr fun i hi => ?_
  simp [blockSym_slot k t j hi]

private theorem blockOnes_AB_rec (m : ℕ) :
    blockOnes (m + 1) BlockTag.A =
      (2 * multParam m - 2) * blockOnes m BlockTag.A +
        blockOnes m BlockTag.C + blockOnes m BlockTag.B ∧
    blockOnes (m + 1) BlockTag.B =
      (2 * multParam m - 2) * blockOnes m BlockTag.B +
        blockOnes m BlockTag.C + blockOnes m BlockTag.A := by
  have hM : 16 ≤ multParam m := multParam_ge m
  have hsplit : ∀ f : ℕ → ℕ, ∑ j ∈ range (2 * multParam m), f j =
      (∑ j ∈ range (multParam m), f j) + f (multParam m) + f (multParam m + 1) +
        ∑ j ∈ Ico (multParam m + 2) (2 * multParam m), f j := by
    intro f
    have h1 : range (2 * multParam m) =
        range (multParam m + 2) ∪ Ico (multParam m + 2) (2 * multParam m) := by
      ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range (multParam m + 2))
        (Ico (multParam m + 2) (2 * multParam m)) := by
      rw [disjoint_left]; intro x hx1 hx2; simp only [mem_range, mem_Ico] at hx1 hx2; omega
    rw [h1, sum_union hdisj, sum_range_succ, sum_range_succ]
  have hcoef : multParam m + (2 * multParam m - (multParam m + 2)) = 2 * multParam m - 2 := by
    omega
  refine ⟨?_, ?_⟩
  · rw [blockOnes_succ, hsplit, childTag_A_mid, childTag_A_mid_succ]
    have hs1 : ∑ j ∈ range (multParam m), blockOnes m (childTag BlockTag.A m j) =
        multParam m * blockOnes m BlockTag.A := by
      rw [sum_congr rfl fun j hj => by rw [childTag, if_pos (mem_range.mp hj)]]
      simp
    have hs2 : ∑ j ∈ Ico (multParam m + 2) (2 * multParam m),
        blockOnes m (childTag BlockTag.A m j) =
        (2 * multParam m - (multParam m + 2)) * blockOnes m BlockTag.A := by
      rw [sum_congr rfl fun j hj => by
        have hj' := mem_Ico.mp hj
        rw [childTag, if_neg (by omega), if_neg (by omega), if_neg (by omega)]]
      simp
    rw [hs1, hs2, ← hcoef]; ring
  · rw [blockOnes_succ, hsplit, childTag_B_mid, childTag_B_mid_succ]
    have hs1 : ∑ j ∈ range (multParam m), blockOnes m (childTag BlockTag.B m j) =
        multParam m * blockOnes m BlockTag.B := by
      rw [sum_congr rfl fun j hj => by rw [childTag, if_pos (mem_range.mp hj)]]
      simp
    have hs2 : ∑ j ∈ Ico (multParam m + 2) (2 * multParam m),
        blockOnes m (childTag BlockTag.B m j) =
        (2 * multParam m - (multParam m + 2)) * blockOnes m BlockTag.B := by
      rw [sum_congr rfl fun j hj => by
        have hj' := mem_Ico.mp hj
        rw [childTag, if_neg (by omega), if_neg (by omega), if_neg (by omega)]]
      simp
    rw [hs1, hs2, ← hcoef]; ring

private theorem blockOnes_zero :
    blockOnes 0 BlockTag.A = 0 ∧ blockOnes 0 BlockTag.B = 2 ∧
    blockOnes 0 BlockTag.C = 1 ∧ blockOnes 0 BlockTag.D = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold blockOnes onesIn blockLen
    rw [sum_range_succ, sum_range_succ, sum_range_zero]
    rfl

private theorem blockOnes_symm_and_half (k : ℕ) :
    blockOnes k BlockTag.A + blockOnes k BlockTag.B = blockLen k ∧
    2 * blockOnes k BlockTag.C = blockLen k ∧
    2 * blockOnes k BlockTag.D = blockLen k := by
  induction k with
  | zero =>
    obtain ⟨hA, hB, hC, hD⟩ := blockOnes_zero
    simp [hA, hB, hC, hD, blockLen]
  | succ m ih =>
    obtain ⟨hAB, hC, hD⟩ := ih
    obtain ⟨hA, hB⟩ := blockOnes_AB_rec m
    have hM : 16 ≤ multParam m := multParam_ge m
    have hAB' : blockOnes (m + 1) BlockTag.A + blockOnes (m + 1) BlockTag.B =
        blockLen (m + 1) := by
      rw [hA, hB]
      have hpos : 2 ≤ 2 * multParam m := by omega
      have hlin : (2 * multParam m - 2) * blockOnes m BlockTag.A + blockOnes m BlockTag.C +
          blockOnes m BlockTag.B +
          ((2 * multParam m - 2) * blockOnes m BlockTag.B + blockOnes m BlockTag.C +
          blockOnes m BlockTag.A) =
          (2 * multParam m - 1) * (blockOnes m BlockTag.A + blockOnes m BlockTag.B) +
          2 * blockOnes m BlockTag.C := by
        zify [hpos, show 1 ≤ 2 * multParam m by omega]; ring
      rw [hlin, hAB, hC, blockLen]
      calc (2 * multParam m - 1) * blockLen m + blockLen m
          = (2 * multParam m - 1 + 1) * blockLen m := by ring
        _ = 2 * multParam m * blockLen m := by
          rw [show 2 * multParam m - 1 + 1 = 2 * multParam m by omega]
    have hC' : 2 * blockOnes (m + 1) BlockTag.C = blockLen (m + 1) := by
      have hterm : ∀ j ∈ range (2 * multParam m),
          2 * blockOnes m (childTag BlockTag.C m j) = blockLen m := fun j _ => by
        by_cases hj0 : j = 0
        · rw [childTag, if_pos hj0, hC]
        · rw [childTag, if_neg hj0, hD]
      rw [blockOnes_succ, mul_sum, sum_congr rfl hterm]
      simp [blockLen]
    have hD' : 2 * blockOnes (m + 1) BlockTag.D = blockLen (m + 1) := by
      rw [blockOnes_succ]
      have hpairs : ∀ r : ℕ, ∑ j ∈ range (2 * r), blockOnes m (childTag BlockTag.D m j) =
          r * blockLen m := by
        intro r
        induction r with
        | zero => simp
        | succ s ihs =>
          rw [show 2 * (s + 1) = 2 * s + 2 by ring, sum_range_succ, sum_range_succ, ihs]
          simp only [childTag, show (2 * s) % 2 = 0 by omega, ↓reduceIte,
            show (2 * s + 1) % 2 = 1 by omega, one_ne_zero]
          linarith
      rw [hpairs (multParam m), blockLen]; ring
    exact ⟨hAB', hC', hD'⟩

/-- Exact rational density `alpha_k = |A_k|_1 / p_k` of `true` symbols in block `A_k`. -/
noncomputable def alphaSeq (k : ℕ) : ℝ := (blockOnes k BlockTag.A : ℝ) / (blockLen k : ℝ)

private theorem alphaSeq_rec (k : ℕ) :
    1 - 2 * alphaSeq (k + 1) =
      (1 - 3 / (2 * (multParam k : ℝ))) * (1 - 2 * alphaSeq k) := by
  obtain ⟨hAB, hC, _⟩ := blockOnes_symm_and_half k
  have hA := (blockOnes_AB_rec k).1
  have hM : 16 ≤ multParam k := multParam_ge k
  have hAr : (blockOnes (k + 1) BlockTag.A : ℝ) =
      (2 * (multParam k : ℝ) - 3) * (blockOnes k BlockTag.A : ℝ) +
        (3 / 2) * (blockLen k : ℝ) := by
    have h2M : (2 : ℕ) ≤ 2 * multParam k := by omega
    have hCr : (blockOnes k BlockTag.C : ℝ) = (blockLen k : ℝ) / 2 := by
      have : (2 : ℝ) * (blockOnes k BlockTag.C : ℝ) = (blockLen k : ℝ) := by exact_mod_cast hC
      linarith
    have hBr : (blockOnes k BlockTag.B : ℝ) = (blockLen k : ℝ) - (blockOnes k BlockTag.A : ℝ) := by
      have : (blockOnes k BlockTag.A : ℝ) + (blockOnes k BlockTag.B : ℝ) = (blockLen k : ℝ) := by
        exact_mod_cast hAB
      linarith
    have hcast : ((2 * multParam k - 2 : ℕ) : ℝ) = 2 * (multParam k : ℝ) - 2 := by
      rw [Nat.cast_sub h2M]; simp
    rw [hA, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hcast, hCr, hBr]; ring
  have hp : (blockLen k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos k).ne'
  have hMr : (multParam k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multParam_pos k).ne'
  have hp1 : (blockLen (k + 1) : ℝ) = 2 * (multParam k : ℝ) * (blockLen k : ℝ) := by
    simp [blockLen]
  unfold alphaSeq
  rw [hAr, hp1]; field_simp; ring

private theorem alphaSeq_prod (k : ℕ) :
    1 - 2 * alphaSeq k = ∏ j ∈ range k, (1 - 3 / (2 * (multParam j : ℝ))) := by
  induction k with
  | zero => simp [alphaSeq, blockOnes_zero.1]
  | succ m ih => rw [alphaSeq_rec, ih, prod_range_succ, mul_comm]

private theorem alphaSeq_bounds (k : ℕ) :
    0 ≤ alphaSeq k ∧ alphaSeq k < 1 / 16 ∧ (1 ≤ k → 3 / 64 ≤ alphaSeq k) := by
  have hstep : ∀ j : ℕ, 0 < 1 - 3 / (2 * (multParam j : ℝ)) ∧
      1 - 3 / (2 * (multParam j : ℝ)) < 1 := fun j => by
    have hm : (16 : ℝ) ≤ (multParam j : ℝ) := by exact_mod_cast multParam_ge j
    have hpos : 0 < 3 / (2 * (multParam j : ℝ)) := by positivity
    have hlt : 3 / (2 * (multParam j : ℝ)) ≤ 3 / 32 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hmono : StrictMono alphaSeq := strictMono_nat_of_lt_succ fun j => by
    have hprod_pos : 0 < 1 - 2 * alphaSeq j := by
      rw [alphaSeq_prod]; exact prod_pos fun i _ => (hstep i).1
    have hrec := alphaSeq_rec j
    have hlt := mul_lt_mul_of_pos_right (hstep j).2 hprod_pos
    linarith
  have h0 : alphaSeq 0 = 0 := by simp [alphaSeq, blockOnes_zero.1]
  have h1 : alphaSeq 1 = 3 / 64 := by
    have hr := alphaSeq_rec 0
    have hm0 : (multParam 0 : ℝ) = 16 := by unfold multParam; norm_num
    rw [h0, hm0] at hr; linarith
  have hprod_lower : (7 / 8 : ℝ) < 1 - 2 * alphaSeq k := by
    have hsum : 1 - ∑ j ∈ range k, (3 / (2 * (multParam j : ℝ))) ≤
        ∏ j ∈ range k, (1 - 3 / (2 * (multParam j : ℝ))) := by
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [prod_range_succ, sum_range_succ]
        have hc0 : (0 : ℝ) ≤ 3 / (2 * (multParam m : ℝ)) := by positivity
        have hc1 : (0 : ℝ) ≤ 1 - 3 / (2 * (multParam m : ℝ)) := (hstep m).1.le
        have hS0 : (0 : ℝ) ≤ ∑ j ∈ range m, (3 / (2 * (multParam j : ℝ))) :=
          sum_nonneg fun _ _ => div_nonneg (by norm_num) (mul_nonneg (by norm_num)
            (Nat.cast_nonneg _))
        nlinarith [mul_le_mul_of_nonneg_right ihm hc1, mul_nonneg hc0 hS0]
    have hgeom : ∑ j ∈ range k, (3 / (2 * (multParam j : ℝ))) < 1 / 8 := by
      have hterm : ∀ j : ℕ, 3 / (2 * (multParam j : ℝ)) = (3 / 32) * (1 / 4 : ℝ) ^ j := fun j => by
        unfold multParam
        rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          show ((4 ^ 2 : ℕ) : ℝ) = 16 by norm_num, one_div_pow]
        ring
      have hgs : ∑ j ∈ range k, (1 / 4 : ℝ) ^ j < 4 / 3 := by
        have hge := geom_sum_eq (x := (1 / 4 : ℝ)) (by norm_num) k
        have hsub : ((1 / 4 : ℝ) - 1) = -(3 / 4) := by norm_num
        rw [hge, hsub]
        have hp0 : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
        linarith
      simp_rw [hterm, ← mul_sum]
      linarith
    rw [alphaSeq_prod]; linarith
  refine ⟨?_, by linarith, fun hk => h1 ▸ hmono.monotone hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp [h0]
  · exact le_of_lt (h0 ▸ hmono hpos)

private theorem blockOnes_A_le (k : ℕ) : 16 * blockOnes k BlockTag.A ≤ blockLen k := by
  have hlt := (alphaSeq_bounds k).2.1
  have hp : (0 : ℝ) < (blockLen k : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
  unfold alphaSeq at hlt
  have hr : (16 : ℝ) * (blockOnes k BlockTag.A : ℝ) ≤ (blockLen k : ℝ) := by
    have := (div_lt_iff₀ hp).mp hlt
    linarith
  exact_mod_cast hr

private theorem blockOnes_B_ge (k : ℕ) : 15 * blockLen k ≤ 16 * blockOnes k BlockTag.B := by
  have hAB := (blockOnes_symm_and_half k).1
  have hA := blockOnes_A_le k
  omega

private theorem subshift_no_isolated (x : Subshift) : ¬ IsOpen ({x} : Set Subshift) := by
  intro hopen
  have _ : CompactSpace Subshift := subshift_compactSpace
  have hfin : (Set.univ : Set Subshift).Finite := by
    obtain ⟨_, hy, ⟨k, rfl⟩⟩ :=
      (isMinimal_orbit_dense shiftMap_continuous shiftMap_isMinimal
        (shiftMap x)).inter_open_nonempty {x} hopen (Set.singleton_nonempty x)
    have hper : shiftMap^[k + 1] x = x := by
      rw [Function.iterate_succ_apply]; exact Set.mem_singleton_iff.mp hy
    set m := k + 1
    have hm : 0 < m := Nat.succ_pos k
    let S : Set Subshift := (fun i : ℕ => shiftMap^[i] x) '' (range m : Set ℕ)
    have hSfin : S.Finite := (finite_toSet (range m)).image _
    have hSinv : shiftMap '' S ⊆ S := by
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      have hi' : i < m := mem_range.mp (mem_coe.mp hi)
      by_cases hlast : i + 1 < m
      · exact ⟨i + 1, mem_coe.mpr (mem_range.mpr hlast),
          Function.iterate_succ_apply' shiftMap i x⟩
      · have heq : i + 1 = m := by omega
        refine ⟨0, mem_coe.mpr (mem_range.mpr hm), ?_⟩
        have hstep : shiftMap^[i + 1] x = shiftMap (shiftMap^[i] x) :=
          Function.iterate_succ_apply' shiftMap i x
        rw [heq, hper] at hstep
        exact hstep
    have huniv : S = Set.univ :=
      shiftMap_isMinimal S hSfin.isClosed ⟨x, 0, mem_coe.mpr (mem_range.mpr hm), rfl⟩ hSinv
    exact huniv ▸ hSfin
  have hper_ex : ∃ d : ℕ, 1 ≤ d ∧ ∀ z : Subshift, shiftMap^[d] z = z := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∃ _ : Subshift ≃ Fin N, True := by
      have _ : Finite Subshift := Set.finite_univ_iff.mp hfin
      have _ : Fintype Subshift := Fintype.ofFinite Subshift
      exact ⟨Fintype.card Subshift, Fintype.equivFin Subshift, trivial⟩
    obtain ⟨e, _⟩ := hN
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (N + 1) => e (shiftMap^[k.1] omegaPoint)) (by simp)
    have heq0 : shiftMap^[i.1] omegaPoint = shiftMap^[j.1] omegaPoint := e.injective heq
    have hor : i.1 < j.1 ∨ j.1 < i.1 := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
    obtain ⟨a, b, hab, heq'⟩ : ∃ a b : ℕ, a < b ∧
        shiftMap^[a] omegaPoint = shiftMap^[b] omegaPoint :=
      hor.elim (fun h => ⟨i.1, j.1, h, heq0⟩) (fun h => ⟨j.1, i.1, h, heq0.symm⟩)
    set d := b - a
    have hper0 : shiftMap^[d] (shiftMap^[a] omegaPoint) = shiftMap^[a] omegaPoint := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, heq']
    have hfix : IsClosed {w : Subshift | shiftMap^[d] w = w} :=
      isClosed_eq (shiftMap_continuous.iterate d) continuous_id
    refine ⟨d, by omega, fun z => closure_minimal ?_ hfix
      (isMinimal_orbit_dense shiftMap_continuous shiftMap_isMinimal
        (shiftMap^[a] omegaPoint) z)⟩
    rintro _ ⟨n, rfl⟩
    change shiftMap^[d] (shiftMap^[n] (shiftMap^[a] omegaPoint)) =
      shiftMap^[n] (shiftMap^[a] omegaPoint)
    rw [← Function.iterate_add_apply, add_comm d n, Function.iterate_add_apply, hper0]
  obtain ⟨d, hd1, hdall⟩ := hper_ex
  have hd_lt : d < blockLen d := lt_blockLen d
  obtain ⟨xA2, hxA2⟩ := block_appears_in_subshift (d + 1) BlockTag.A
  have hperA2 : ∀ q s : ℕ, xA2.1 (q * d + s) = xA2.1 s := by
    intro q s
    induction q with
    | zero => simp
    | succ u ihu =>
      have hp2 := congrFun (congrArg Subtype.val (hdall xA2)) (u * d + s)
      rw [shiftMap_iterate_val, rawShift_iterate_apply] at hp2
      rw [show (u + 1) * d + s = d + (u * d + s) by ring, hp2, ihu]
  obtain ⟨xB, hxB⟩ := block_appears_in_subshift (d + 1) BlockTag.B
  have hperB : ∀ q s : ℕ, xB.1 (q * d + s) = xB.1 s := by
    intro q s
    induction q with
    | zero => simp
    | succ u ihu =>
      have hp2 := congrFun (congrArg Subtype.val (hdall xB)) (u * d + s)
      rw [shiftMap_iterate_val, rawShift_iterate_apply] at hp2
      rw [show (u + 1) * d + s = d + (u * d + s) by ring, hp2, ihu]
  have hUopen : IsOpen {w : Subshift | ∀ i : Fin d, w.1 i.1 = xB.1 i.1} := by
    have heq : {w : Subshift | ∀ i : Fin d, w.1 i.1 = xB.1 i.1} =
        ⋂ i : Fin d, {w : Subshift | w.1 i.1 = xB.1 i.1} := by ext w; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      by
        have h : {w : Subshift | w.1 i.1 = xB.1 i.1} = {w : Subshift | w.1 i.1 = !(xB.1 i.1)}ᶜ := by
          ext w; cases xB.1 i.1 <;> cases w.1 i.1 <;> simp
        rw [h]
        exact (isClosed_eq ((continuous_apply i.1).comp continuous_subtype_val)
          continuous_const).isOpen_compl
  obtain ⟨_, hy, ⟨m, rfl⟩⟩ :=
    (isMinimal_orbit_dense shiftMap_continuous shiftMap_isMinimal xA2).inter_open_nonempty
      {w : Subshift | ∀ i : Fin d, w.1 i.1 = xB.1 i.1} hUopen ⟨xB, fun _ => rfl⟩
  have hshift_eq : ∀ i < d, xA2.1 (m + i) = xB.1 i := fun i hi => by
    have h0 := hy ⟨i, hi⟩
    simpa [shiftMap_iterate_val, rawShift_iterate_apply] using h0
  have hperiod_ones : onesIn xA2.1 0 d = onesIn xB.1 0 d := by
    have hrot : ∀ u : ℕ, onesIn xA2.1 u d = onesIn xA2.1 0 d := by
      intro u
      induction u with
      | zero => rfl
      | succ v ihv =>
        rw [← ihv]
        have hpv : xA2.1 (v + d) = xA2.1 v := by simpa [add_comm] using hperA2 1 v
        have hsum_eq : ∑ i ∈ range d, (if xA2.1 (v + (i + 1)) = true then 1 else 0) =
            ∑ i ∈ range d, (if xA2.1 (v + 1 + i) = true then 1 else 0) :=
          sum_congr rfl fun i _ => by rw [show v + (i + 1) = v + 1 + i by omega]
        have h1 : onesIn xA2.1 v d + (if xA2.1 (v + d) = true then 1 else 0) =
            onesIn xA2.1 (v + 1) d + (if xA2.1 v = true then 1 else 0) := by
          unfold onesIn; rw [← sum_range_succ, sum_range_succ', add_zero, hsum_eq]
        rw [hpv] at h1; omega
    rw [← hrot m]
    exact onesIn_congr fun i hi => by simpa using hshift_eq i hi
  set Q := blockLen (d + 1) / d
  set R := blockLen (d + 1) % d
  have hdecomp : blockLen (d + 1) = Q * d + R := by rw [mul_comm Q, Nat.div_add_mod]
  have hR : R < d := Nat.mod_lt _ hd1
  have hsumA : Q * onesIn xA2.1 0 d ≤ blockOnes (d + 1) BlockTag.A := by
    have heq : onesIn xA2.1 0 (blockLen (d + 1)) = blockOnes (d + 1) BlockTag.A :=
      onesIn_congr fun i hi => by simpa using hxA2 i hi
    have hconst : ∀ j ∈ range Q, onesIn xA2.1 (0 + j * d) d = onesIn xA2.1 0 d :=
      fun j _ => onesIn_congr fun i _ => by
        rw [zero_add, zero_add]
        exact hperA2 j i
    rw [← heq, hdecomp, onesIn_add, onesIn_slots, sum_congr rfl hconst]
    simp
  have hsumB : blockOnes (d + 1) BlockTag.B ≤ Q * onesIn xB.1 0 d + d := by
    have heq : onesIn xB.1 0 (blockLen (d + 1)) = blockOnes (d + 1) BlockTag.B :=
      onesIn_congr fun i hi => by simpa using hxB i hi
    have hconst : ∀ j ∈ range Q, onesIn xB.1 (0 + j * d) d = onesIn xB.1 0 d :=
      fun j _ => onesIn_congr fun i _ => by
        rw [zero_add, zero_add]
        exact hperB j i
    rw [← heq, hdecomp, onesIn_add, onesIn_slots, sum_congr rfl hconst]
    have hRle : onesIn xB.1 (0 + Q * d) R ≤ d := (onesIn_le _ _ _).trans hR.le
    have hsc : ∑ _j ∈ range Q, onesIn xB.1 0 d = Q * onesIn xB.1 0 d := by simp
    rw [hsc]; omega
  have hA2 := blockOnes_A_le (d + 1)
  have hB2 := blockOnes_B_ge (d + 1)
  have hd_small : 32 * d ≤ blockLen (d + 1) := by
    have hm := multParam_ge d
    calc 32 * d ≤ 32 * blockLen d := Nat.mul_le_mul_left 32 hd_lt.le
      _ ≤ (2 * multParam d) * blockLen d := Nat.mul_le_mul_right _ (by omega)
      _ = blockLen (d + 1) := rfl
  rw [← hperiod_ones] at hsumB
  omega

private theorem subshift_not_periodic (z : Subshift) {d : ℕ} (hd : 1 ≤ d) :
    shiftMap^[d] z ≠ z := by
  intro hper
  let S : Set Subshift := (fun i : ℕ => shiftMap^[i] z) '' (range d : Set ℕ)
  have hSfin : S.Finite := (finite_toSet (range d)).image _
  have hSinv : shiftMap '' S ⊆ S := by
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    have hi' : i < d := mem_range.mp (mem_coe.mp hi)
    by_cases hlt : i + 1 < d
    · exact ⟨i + 1, mem_coe.mpr (mem_range.mpr hlt),
        Function.iterate_succ_apply' shiftMap i z⟩
    · have heq : i + 1 = d := by omega
      refine ⟨0, mem_coe.mpr (mem_range.mpr hd), ?_⟩
      have hstep : shiftMap^[i + 1] z = shiftMap (shiftMap^[i] z) :=
        Function.iterate_succ_apply' shiftMap i z
      rw [heq, hper] at hstep
      exact hstep
  have huniv : S = Set.univ :=
    shiftMap_isMinimal S hSfin.isClosed ⟨z, 0, mem_coe.mpr (mem_range.mpr hd), rfl⟩ hSinv
  have hfin : (Set.univ : Set Subshift).Finite := huniv ▸ hSfin
  have hcl : IsClosed ({z}ᶜ : Set Subshift) := (hfin.subset (Set.subset_univ _)).isClosed
  exact subshift_no_isolated z (isClosed_compl_iff.mp hcl)

private theorem shiftMap_iterate_injective (z : Subshift) :
    Function.Injective (fun n : ℕ => shiftMap^[n] z) := by
  intro a b hab
  change shiftMap^[a] z = shiftMap^[b] z at hab
  rcases lt_trichotomy a b with h | rfl | h
  · exfalso
    have hpos : 1 ≤ b - a := Nat.sub_pos_of_lt h
    refine subshift_not_periodic (shiftMap^[a] z) hpos ?_
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hab.symm]
  · rfl
  · exfalso
    have hpos : 1 ≤ a - b := Nat.sub_pos_of_lt h
    refine subshift_not_periodic (shiftMap^[b] z) hpos ?_
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hab]

private def wordCount (L : ℕ) (u : Fin L → Bool) (f : ℕ → Bool) (a len : ℕ) : ℕ :=
  ∑ j ∈ range len, if ∀ i : Fin L, f (a + j + i.1) = u i then 1 else 0

private noncomputable def blockFreq (L : ℕ) (u : Fin L → Bool) (k : ℕ) (t : BlockTag) : ℝ :=
  (wordCount L u (blockSym k t) 0 (blockLen k - L) : ℝ) / (blockLen k : ℝ)

private theorem wordCount_le (L : ℕ) (u : Fin L → Bool) (f : ℕ → Bool) (a len : ℕ) :
    wordCount L u f a len ≤ len := by
  unfold wordCount
  calc ∑ j ∈ range len, (if ∀ i : Fin L, f (a + j + i.1) = u i then 1 else 0)
      ≤ ∑ _j ∈ range len, 1 := sum_le_sum fun j _ => by split_ifs <;> omega
    _ = len := by simp

private theorem wordCount_add (L : ℕ) (u : Fin L → Bool) (f : ℕ → Bool) (a m n : ℕ) :
    wordCount L u f a (m + n) = wordCount L u f a m + wordCount L u f (a + m) n := by
  unfold wordCount
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [add_assoc]

private theorem wordCount_congr (L : ℕ) (u : Fin L → Bool) {f g : ℕ → Bool} {a b len : ℕ}
    (h : ∀ j < len + L, f (a + j) = g (b + j)) :
    wordCount L u f a len = wordCount L u g b len := by
  unfold wordCount
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < len := mem_range.mp hj
  have hiff : (∀ i : Fin L, f (a + j + i.1) = u i) ↔ (∀ i : Fin L, g (b + j + i.1) = u i) :=
    forall_congr' fun i => by rw [add_assoc, add_assoc, h (j + i.1) (by omega)]
  by_cases hc : ∀ i : Fin L, f (a + j + i.1) = u i
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (fun hg => hc (hiff.mpr hg))]

private theorem wordCount_tiled_approx (L : ℕ) (u : Fin L → Bool) (f : ℕ → Bool)
    (a p q : ℕ) (hp : L ≤ p) :
    |(wordCount L u f a (q * p) : ℝ) -
      ∑ r ∈ range q, (wordCount L u f (a + r * p) (p - L) : ℝ)| ≤ (q : ℝ) * (L : ℝ) := by
  induction q with
  | zero => simp [wordCount]
  | succ m ih =>
    rw [Nat.succ_mul, wordCount_add, sum_range_succ, Nat.cast_add, Nat.cast_succ]
    have hsplit : wordCount L u f (a + m * p) p =
        wordCount L u f (a + m * p) (p - L) + wordCount L u f (a + m * p + (p - L)) L := by
      have h0 := wordCount_add L u f (a + m * p) (p - L) L
      rwa [Nat.sub_add_cancel hp] at h0
    have htail : (wordCount L u f (a + m * p + (p - L)) L : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast wordCount_le L u f (a + m * p + (p - L)) L
    have htail0 : (0 : ℝ) ≤ (wordCount L u f (a + m * p + (p - L)) L : ℝ) := Nat.cast_nonneg _
    rw [hsplit, Nat.cast_add]
    have heq : (wordCount L u f a (m * p) : ℝ) +
        ((wordCount L u f (a + m * p) (p - L) : ℝ) +
          (wordCount L u f (a + m * p + (p - L)) L : ℝ)) -
        ((∑ r ∈ range m, (wordCount L u f (a + r * p) (p - L) : ℝ)) +
          (wordCount L u f (a + m * p) (p - L) : ℝ)) =
        ((wordCount L u f a (m * p) : ℝ) -
          ∑ r ∈ range m, (wordCount L u f (a + r * p) (p - L) : ℝ)) +
        (wordCount L u f (a + m * p + (p - L)) L : ℝ) := by ring
    rw [heq]
    have htri := abs_add_le
      ((wordCount L u f a (m * p) : ℝ) -
        ∑ r ∈ range m, (wordCount L u f (a + r * p) (p - L) : ℝ))
      (wordCount L u f (a + m * p + (p - L)) L : ℝ)
    rw [abs_of_nonneg htail0] at htri
    have hrhs : ((m : ℝ) + 1) * (L : ℝ) = (m : ℝ) * (L : ℝ) + (L : ℝ) := by ring
    linarith

private theorem blockFreq_in_Icc (L : ℕ) (u : Fin L → Bool) (k : ℕ) (t : BlockTag) :
    0 ≤ blockFreq L u k t ∧ blockFreq L u k t ≤ 1 := by
  unfold blockFreq
  have hp : (0 : ℝ) < (blockLen k : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
  refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
  exact_mod_cast (wordCount_le L u _ 0 (blockLen k - L)).trans (Nat.sub_le _ _)

private theorem blockFreq_succ_approx (L : ℕ) (u : Fin L → Bool) {k : ℕ} (hk : L ≤ blockLen k)
    (t : BlockTag) :
    |blockFreq L u (k + 1) t -
      (∑ r ∈ range (2 * multParam k), blockFreq L u k (childTag t k r)) /
        (2 * (multParam k : ℝ))| ≤ 2 * (L : ℝ) / (blockLen k : ℝ) := by
  set p := blockLen k
  set Q := 2 * multParam k
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (two_multParam_pos k)
  have hp1 : blockLen (k + 1) = Q * p := rfl
  have hp1_ge : L ≤ Q * p := le_trans hk (blockLen_mono (Nat.le_succ k))
  have hfull : |(wordCount L u (blockSym (k + 1) t) 0 (Q * p - L) : ℝ) -
      (wordCount L u (blockSym (k + 1) t) 0 (Q * p) : ℝ)| ≤ (L : ℝ) := by
    have hsp : wordCount L u (blockSym (k + 1) t) 0 (Q * p) =
        wordCount L u (blockSym (k + 1) t) 0 (Q * p - L) +
        wordCount L u (blockSym (k + 1) t) (Q * p - L) L := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1_ge]
      simpa using wordCount_add L u (blockSym (k + 1) t) 0 (Q * p - L) L
    have hle : (wordCount L u (blockSym (k + 1) t) (Q * p - L) L : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast wordCount_le L u _ _ L
    have hge : (0 : ℝ) ≤ (wordCount L u (blockSym (k + 1) t) (Q * p - L) L : ℝ) :=
      Nat.cast_nonneg _
    rw [hsp, Nat.cast_add, abs_le]
    constructor <;> linarith
  have htile := wordCount_tiled_approx L u (blockSym (k + 1) t) 0 p Q hk
  have hslots : ∀ r ∈ range Q,
      wordCount L u (blockSym (k + 1) t) (0 + r * p) (p - L) =
        wordCount L u (blockSym k (childTag t k r)) 0 (p - L) := by
    intro r _
    refine wordCount_congr L u fun j hj => ?_
    have hjp : j < p := by omega
    simpa using blockSym_slot k t r hjp
  rw [sum_congr rfl fun r hr => by rw [hslots r hr]] at htile
  have hcomb : |(wordCount L u (blockSym (k + 1) t) 0 (Q * p - L) : ℝ) -
      ∑ r ∈ range Q, (wordCount L u (blockSym k (childTag t k r)) 0 (p - L) : ℝ)| ≤
      (L : ℝ) + (Q : ℝ) * (L : ℝ) := by
    have htri := abs_sub_le (wordCount L u (blockSym (k + 1) t) 0 (Q * p - L) : ℝ)
      (wordCount L u (blockSym (k + 1) t) 0 (Q * p) : ℝ)
      (∑ r ∈ range Q, (wordCount L u (blockSym k (childTag t k r)) 0 (p - L) : ℝ))
    linarith
  have hQp : (0 : ℝ) < (Q : ℝ) * (p : ℝ) := mul_pos hQ hp
  have hrew : blockFreq L u (k + 1) t -
      (∑ r ∈ range Q, blockFreq L u k (childTag t k r)) / (2 * (multParam k : ℝ)) =
      ((wordCount L u (blockSym (k + 1) t) 0 (Q * p - L) : ℝ) -
        ∑ r ∈ range Q, (wordCount L u (blockSym k (childTag t k r)) 0 (p - L) : ℝ)) /
        ((Q : ℝ) * (p : ℝ)) := by
    have hQr : 2 * (multParam k : ℝ) = (Q : ℝ) := by simp [Q]
    unfold blockFreq
    change (wordCount L u (blockSym (k + 1) t) 0 (Q * p - L) : ℝ) / ((Q * p : ℕ) : ℝ) -
      (∑ r ∈ range Q, (wordCount L u (blockSym k (childTag t k r)) 0 (p - L) : ℝ) / (p : ℝ)) /
        (2 * (multParam k : ℝ)) = _
    rw [Nat.cast_mul, hQr, ← sum_div, div_div, mul_comm (p : ℝ) (Q : ℝ), sub_div]
  rw [hrew, abs_div, abs_of_pos hQp]
  have h1leQ : (1 : ℝ) ≤ (Q : ℝ) := by
    have : 1 ≤ Q := two_multParam_pos k
    exact_mod_cast this
  calc |(wordCount L u (blockSym (k + 1) t) 0 (Q * p - L) : ℝ) -
          ∑ r ∈ range Q, (wordCount L u (blockSym k (childTag t k r)) 0 (p - L) : ℝ)| /
          ((Q : ℝ) * (p : ℝ))
      ≤ ((L : ℝ) + (Q : ℝ) * (L : ℝ)) / ((Q : ℝ) * (p : ℝ)) :=
        div_le_div_of_nonneg_right hcomb hQp.le
    _ ≤ (2 * (Q : ℝ) * (L : ℝ)) / ((Q : ℝ) * (p : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ hQp.le
        have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        nlinarith
    _ = 2 * (L : ℝ) / (p : ℝ) := by field_simp

private theorem blockFreq_step_AB (L : ℕ) (u : Fin L → Bool) {k : ℕ} (hk : L ≤ blockLen k)
    {t : BlockTag} (ht : t = BlockTag.A ∨ t = BlockTag.B) :
    |blockFreq L u (k + 1) t - blockFreq L u k t| ≤
      1 / (multParam k : ℝ) + 2 * (L : ℝ) / (blockLen k : ℝ) := by
  have happ := blockFreq_succ_approx L u hk t
  set M := multParam k
  have hM : 16 ≤ M := multParam_ge k
  have hMpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have havg : |(∑ r ∈ range (2 * M), blockFreq L u k (childTag t k r)) / (2 * (M : ℝ)) -
      blockFreq L u k t| ≤ 1 / (M : ℝ) := by
    have hdiff : (∑ r ∈ range (2 * M), blockFreq L u k (childTag t k r)) / (2 * (M : ℝ)) -
        blockFreq L u k t =
        (∑ r ∈ range (2 * M), (blockFreq L u k (childTag t k r) - blockFreq L u k t)) /
          (2 * (M : ℝ)) := by
      rw [sum_sub_distrib]
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    rw [hdiff, abs_div, abs_of_pos hMpos]
    have hterm : ∀ r ∈ range (2 * M),
        |blockFreq L u k (childTag t k r) - blockFreq L u k t| ≤
          if r = M ∨ r = M + 1 then 1 else 0 := by
      intro r _
      by_cases hbad : r = M ∨ r = M + 1
      · rw [if_pos hbad]
        have hb1 := blockFreq_in_Icc L u k (childTag t k r)
        have hb2 := blockFreq_in_Icc L u k t
        rw [abs_le]; constructor <;> linarith
      · rw [if_neg hbad]
        have hchild : childTag t k r = t := by
          rcases ht with rfl | rfl <;>
          · by_cases hlt : r < M
            · rw [childTag, if_pos hlt]
            · rw [childTag, if_neg hlt, if_neg (fun h => hbad (Or.inl h)),
                if_neg (fun h => hbad (Or.inr h))]
        simp [hchild]
    have hsum : |∑ r ∈ range (2 * M), (blockFreq L u k (childTag t k r) - blockFreq L u k t)| ≤
        2 := by
      calc |∑ r ∈ range (2 * M), (blockFreq L u k (childTag t k r) - blockFreq L u k t)|
          ≤ ∑ r ∈ range (2 * M), |blockFreq L u k (childTag t k r) - blockFreq L u k t| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ range (2 * M), (if r = M ∨ r = M + 1 then (1 : ℝ) else 0) :=
            sum_le_sum hterm
        _ = 2 := by
            have hfilt : (filter (fun r => r = M ∨ r = M + 1) (range (2 * M))) = {M, M + 1} := by
              ext r; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; omega
            rw [← sum_filter, hfilt, sum_pair (by omega)]
            norm_num
    calc |∑ r ∈ range (2 * M), (blockFreq L u k (childTag t k r) - blockFreq L u k t)| /
          (2 * (M : ℝ))
        ≤ 2 / (2 * (M : ℝ)) := div_le_div_of_nonneg_right hsum hMpos.le
      _ = 1 / (M : ℝ) := by field_simp
  have htri := abs_sub_le (blockFreq L u (k + 1) t)
    ((∑ r ∈ range (2 * M), blockFreq L u k (childTag t k r)) / (2 * (M : ℝ)))
    (blockFreq L u k t)
  linarith

private theorem blockFreq_tail_AB (L : ℕ) (u : Fin L → Bool) {t : BlockTag}
    (ht : t = BlockTag.A ∨ t = BlockTag.B) :
    ∀ k n : ℕ, L ≤ blockLen k →
      |blockFreq L u (k + n) t - blockFreq L u k t| ≤
        2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ) := by
  have hmp_decay : ∀ k s : ℕ,
      1 / (multParam (k + s) : ℝ) ≤ (1 / (multParam k : ℝ)) * (1 / 2 : ℝ) ^ s := by
    intro k s
    have hgrow : 2 ^ s * multParam k ≤ multParam (k + s) := by
      change 2 ^ s * 4 ^ (k + 2) ≤ 4 ^ (k + s + 2)
      rw [show k + s + 2 = s + (k + 2) by omega, pow_add 4 s (k + 2)]
      exact Nat.mul_le_mul_right (4 ^ (k + 2)) (Nat.pow_le_pow_left (by omega : 2 ≤ 4) s)
    have hgr : (2 : ℝ) ^ s * (multParam k : ℝ) ≤ (multParam (k + s) : ℝ) := by
      exact_mod_cast hgrow
    have hmk : (0 : ℝ) < (multParam k : ℝ) := Nat.cast_pos.mpr (multParam_pos k)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ s * (multParam k : ℝ) := mul_pos (by positivity) hmk
    rw [one_div_pow, one_div_mul_one_div, mul_comm (multParam k : ℝ)]
    exact one_div_le_one_div_of_le hpos hgr
  have hbl_decay : ∀ k s : ℕ,
      1 / (blockLen (k + s) : ℝ) ≤ (1 / (blockLen k : ℝ)) * (1 / 2 : ℝ) ^ s := by
    intro k s
    have hgrow : 2 ^ s * blockLen k ≤ blockLen (k + s) := by
      induction s with
      | zero => simp
      | succ r ihr =>
        have hm := multParam_ge (k + r)
        calc 2 ^ (r + 1) * blockLen k = 2 * (2 ^ r * blockLen k) := by ring
          _ ≤ (2 * multParam (k + r)) * blockLen (k + r) := Nat.mul_le_mul (by omega) ihr
          _ = blockLen (k + (r + 1)) := by rw [← Nat.add_assoc]; rfl
    have hgr : (2 : ℝ) ^ s * (blockLen k : ℝ) ≤ (blockLen (k + s) : ℝ) := by
      exact_mod_cast hgrow
    have hpk : (0 : ℝ) < (blockLen k : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ s * (blockLen k : ℝ) := mul_pos (by positivity) hpk
    rw [one_div_pow, one_div_mul_one_div, mul_comm (blockLen k : ℝ)]
    exact one_div_le_one_div_of_le hpos hgr
  have htail : ∀ k n : ℕ, L ≤ blockLen k →
      |blockFreq L u (k + n) t - blockFreq L u k t| ≤
        2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ) := by
    intro k n hk
    set C := 1 / (multParam k : ℝ) + 2 * (L : ℝ) / (blockLen k : ℝ)
    have hsum : |blockFreq L u (k + n) t - blockFreq L u k t| ≤
        ∑ j ∈ range n, C * (1 / 2 : ℝ) ^ j := by
      induction n with
      | zero => simp
      | succ s ihs =>
        rw [sum_range_succ, ← Nat.add_assoc]
        have hks : L ≤ blockLen (k + s) := le_trans hk (blockLen_mono (Nat.le_add_right k s))
        have hst := blockFreq_step_AB L u hks ht
        have hm_d := hmp_decay k s
        have hp_d : 2 * (L : ℝ) / (blockLen (k + s) : ℝ) ≤
            (2 * (L : ℝ) / (blockLen k : ℝ)) * (1 / 2 : ℝ) ^ s := by
          have := mul_le_mul_of_nonneg_left (hbl_decay k s)
            (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
        have hstepC : 1 / (multParam (k + s) : ℝ) + 2 * (L : ℝ) / (blockLen (k + s) : ℝ) ≤
            C * (1 / 2 : ℝ) ^ s := by
          have : C * (1 / 2 : ℝ) ^ s = (1 / (multParam k : ℝ)) * (1 / 2 : ℝ) ^ s +
              (2 * (L : ℝ) / (blockLen k : ℝ)) * (1 / 2 : ℝ) ^ s := add_mul _ _ _
          linarith
        have htri := abs_sub_le (blockFreq L u (k + s + 1) t)
          (blockFreq L u (k + s) t) (blockFreq L u k t)
        linarith
    have hgeom : ∑ j ∈ range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
      have hgs := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) n
      have hsub : ((1 / 2 : ℝ) - 1) = -(1 / 2) := by norm_num
      rw [hgs, hsub]
      have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    rw [← mul_sum] at hsum
    have hc0 : 0 ≤ C := by positivity
    calc |blockFreq L u (k + n) t - blockFreq L u k t|
        ≤ C * 2 := hsum.trans (mul_le_mul_of_nonneg_left hgeom hc0)
      _ = 2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ) := by dsimp [C]; ring
  exact htail

private theorem blockFreq_converges_AB (L : ℕ) (u : Fin L → Bool) {t : BlockTag}
    (ht : t = BlockTag.A ∨ t = BlockTag.B) :
    ∃ c : ℝ, Tendsto (fun k : ℕ => blockFreq L u k t) atTop (𝓝 c) ∧
      ∀ k : ℕ, L ≤ blockLen k →
        |blockFreq L u k t - c| ≤ 2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ) := by
  have htail := blockFreq_tail_AB L u ht
  have hmp_mono : StrictMono multParam := strictMono_nat_of_lt_succ fun k =>
    Nat.pow_lt_pow_right (by omega : 1 < 4) (Nat.lt_succ_self (k + 2))
  have hcauchy : CauchySeq (fun k : ℕ => blockFreq L u k t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun k : ℕ => 2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 2 / (multParam k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hmp_mono.tendsto_atTop)
      have h2 : Tendsto (fun k : ℕ => 4 * (L : ℝ) / (blockLen k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp blockLen_strictMono.tendsto_atTop)
      simpa using h1.add h2
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
    refine ⟨max K L, fun a ha b hb => ?_⟩
    let K₀ := max K L
    have hLK : L ≤ blockLen K₀ := le_trans (le_max_right K L) (lt_blockLen K₀).le
    have hKbound : 2 / (multParam K₀ : ℝ) + 4 * (L : ℝ) / (blockLen K₀ : ℝ) < ε / 2 := by
      have h0 := hK K₀ (le_max_left K L)
      have hnn : 0 ≤ 2 / (multParam K₀ : ℝ) + 4 * (L : ℝ) / (blockLen K₀ : ℝ) :=
        add_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _))
          (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
    have ha' : |blockFreq L u a t - blockFreq L u K₀ t| ≤
        2 / (multParam K₀ : ℝ) + 4 * (L : ℝ) / (blockLen K₀ : ℝ) := by
      have h0 := htail K₀ (a - K₀) hLK
      rwa [Nat.add_sub_cancel' ha] at h0
    have hb' : |blockFreq L u b t - blockFreq L u K₀ t| ≤
        2 / (multParam K₀ : ℝ) + 4 * (L : ℝ) / (blockLen K₀ : ℝ) := by
      have h0 := htail K₀ (b - K₀) hLK
      rwa [Nat.add_sub_cancel' hb] at h0
    rw [Real.dist_eq]
    have htri := abs_sub_le (blockFreq L u a t) (blockFreq L u K₀ t) (blockFreq L u b t)
    rw [abs_sub_comm (blockFreq L u K₀ t)] at htri
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨c, hc, fun k hk => ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  set B := 2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (|blockFreq L u k t - c| - B) (sub_pos.mpr hgt)
  have h1 := hN (k + N) (Nat.le_add_left N k)
  rw [Real.dist_eq] at h1
  have h2 := htail k N hk
  have h3 := abs_sub_le (blockFreq L u k t) (blockFreq L u (k + N) t) c
  rw [abs_sub_comm (blockFreq L u k t) (blockFreq L u (k + N) t)] at h3
  linarith

end SubshiftCombinatorics

section SubshiftMeasures

open Filter Finset MeasureTheory Set Topology

private noncomputable def cylInd (L : ℕ) (u : Fin L → Bool) : C(Subshift, ℝ) :=
  ⟨fun x => if ∀ i : Fin L, x.1 i.1 = u i then 1 else 0, by
    have hclopen : IsClopen {y : Subshift | ∀ i : Fin L, y.1 i.1 = u i} := by
      have hsub : {y : Subshift | ∀ i : Fin L, y.1 i.1 = u i} =
          ⋂ i : Fin L, {y : Subshift | y.1 i.1 = u i} := by ext y; simp
      rw [hsub]
      exact isClopen_iInter_of_finite fun i =>
        ⟨isClosed_eq ((continuous_apply i.1).comp continuous_subtype_val) continuous_const,
         by
           have h : {y : Subshift | y.1 i.1 = u i} = {y : Subshift | y.1 i.1 = !(u i)}ᶜ := by
             ext y; cases u i <;> cases y.1 i.1 <;> simp
           rw [h]
           exact (isClosed_eq ((continuous_apply i.1).comp continuous_subtype_val)
             continuous_const).isOpen_compl⟩
    exact continuous_if (fun x hx => False.elim (Set.notMem_empty x (hclopen.frontier_eq ▸ hx)))
      continuous_const.continuousOn continuous_const.continuousOn⟩

private theorem uniform_approx_by_cylinders (f : C(Subshift, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (coef : (Fin L → Bool) → ℝ),
      (∃ B : ℝ, 0 ≤ B ∧ ∀ u, |coef u| ≤ B) ∧
      ∀ x : Subshift, |f x - ∑ u : Fin L → Bool, coef u * cylInd L u x| < ε := by
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let ms : MetricSpace Subshift := @Subtype.metricSpace (ℕ → Bool) subshiftSet ms0
  have _ : CompactSpace Subshift := subshift_compactSpace
  obtain ⟨B, hB0, hfB⟩ := continuousMap_abs_bound f
  have huc : @UniformContinuous Subshift ℝ ms.toUniformSpace _ f :=
    @CompactSpace.uniformContinuous_of_continuous Subshift ℝ ms.toUniformSpace _
      subshift_compactSpace f f.continuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hrep : ∀ u : Fin (L + 1) → Bool,
      (∃ z : Subshift, ∀ i : Fin (L + 1), z.1 i.1 = u i) →
        ∃ c : ℝ, |c| ≤ B ∧ ∀ x : Subshift, (∀ i : Fin (L + 1), x.1 i.1 = u i) → |f x - c| < ε := by
    intro u ⟨z, hz⟩
    refine ⟨f z, hfB z, fun x hx => ?_⟩
    have hcyl : x.1 ∈ PiNat.cylinder z.1 (L + 1) :=
      PiNat.mem_cylinder_iff.mpr fun i hi => by rw [hx ⟨i, hi⟩, hz ⟨i, hi⟩]
    have hle : dist x z ≤ (1 / 2 : ℝ) ^ (L + 1) := by
      change dist x.1 z.1 ≤ (1 / 2 : ℝ) ^ (L + 1)
      exact PiNat.mem_cylinder_iff_dist_le.mp hcyl
    have hlt : dist x z < δ := lt_of_le_of_lt hle (lt_trans
      (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self L)) hL)
    simpa [Real.dist_eq] using hclose hlt
  have hcoef : ∀ u : Fin (L + 1) → Bool, ∃ c : ℝ, |c| ≤ B ∧
      ∀ x : Subshift, (∀ i : Fin (L + 1), x.1 i.1 = u i) → |f x - c| < ε := fun u => by
    by_cases hex : ∃ z : Subshift, ∀ i : Fin (L + 1), z.1 i.1 = u i
    · exact hrep u hex
    · exact ⟨0, by simpa using hB0, fun x hx => False.elim (hex ⟨x, hx⟩)⟩
  choose coef hcb hcc using hcoef
  refine ⟨L + 1, coef, ⟨B, hB0, hcb⟩, fun x => ?_⟩
  let ux : Fin (L + 1) → Bool := fun i => x.1 i.1
  have hsum : ∑ u : Fin (L + 1) → Bool, coef u * cylInd (L + 1) u x = coef ux := by
    rw [Finset.sum_eq_single ux]
    · have ht : cylInd (L + 1) ux x = 1 := if_pos fun _ => rfl
      rw [ht, mul_one]
    · intro u _ hne
      have hf : cylInd (L + 1) u x = 0 := if_neg fun hall => hne (funext fun i => (hall i).symm)
      rw [hf, mul_zero]
    · intro hnot; exact False.elim (hnot (mem_univ ux))
  rw [hsum]
  exact hcc ux x fun _ => rfl

private theorem omegaStar_embed_A (k : ℕ) {i : ℕ} (hi : i < blockLen k) :
    omegaStar (blockLen (k + 1) + i) = blockSym k BlockTag.A i := by
  have hm1 := multParam_ge (k + 1)
  have hm0 := multParam_ge k
  have hlt1 : i < blockLen (k + 1) := lt_trans hi (blockLen_strictMono (Nat.lt_succ_self k))
  have hlt2 : 1 * blockLen (k + 1) + i < blockLen (k + 2) := by
    calc 1 * blockLen (k + 1) + i < 2 * blockLen (k + 1) := by omega
      _ ≤ (2 * multParam (k + 1)) * blockLen (k + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = blockLen (k + 2) := rfl
  have h1 := blockSym_slot (k + 1) BlockTag.C 1 hlt1
  have h2 := blockSym_slot k BlockTag.D 0 hi
  rw [show blockLen (k + 1) + i = 1 * blockLen (k + 1) + i by ring,
    omegaStar_eq_blockSym hlt2, h1]
  simp only [childTag, one_ne_zero, ↓reduceIte]
  simpa [childTag] using h2

private theorem omegaStar_embed_B (k : ℕ) {i : ℕ} (hi : i < blockLen k) :
    omegaStar (blockLen (k + 1) + blockLen k + i) = blockSym k BlockTag.B i := by
  have hm1 := multParam_ge (k + 1)
  have hm0 := multParam_ge k
  have hlt1 : 1 * blockLen k + i < blockLen (k + 1) := by
    calc 1 * blockLen k + i < 2 * blockLen k := by omega
      _ ≤ (2 * multParam k) * blockLen k := Nat.mul_le_mul_right _ (by omega)
      _ = blockLen (k + 1) := rfl
  have hlt2 : 1 * blockLen (k + 1) + (1 * blockLen k + i) < blockLen (k + 2) := by
    calc 1 * blockLen (k + 1) + (1 * blockLen k + i) < 2 * blockLen (k + 1) := by omega
      _ ≤ (2 * multParam (k + 1)) * blockLen (k + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = blockLen (k + 2) := rfl
  have h1 := blockSym_slot (k + 1) BlockTag.C 1 hlt1
  have h2 := blockSym_slot k BlockTag.D 1 hi
  rw [show blockLen (k + 1) + blockLen k + i =
      1 * blockLen (k + 1) + (1 * blockLen k + i) by ring,
    omegaStar_eq_blockSym hlt2, h1]
  simp only [childTag, one_ne_zero, ↓reduceIte]
  simpa [childTag] using h2

end SubshiftMeasures

/-- Asymptotic density `alphaInf = lim_{k -> infinity} alphaSeq k` of `true` symbols in `A_k`. -/
noncomputable def alphaInf : ℝ := Filter.limUnder Filter.atTop alphaSeq

/-- Empirical Borel measure of block `A_k` inside `Subshift`. -/
noncomputable def empMeasureA (k : ℕ) : MeasureTheory.Measure Subshift :=
  (((blockLen k : ENNReal))⁻¹) •
    ∑ j ∈ Finset.range (blockLen k),
      MeasureTheory.Measure.dirac (shiftMap^[blockLen (k + 1) + j] omegaPoint)

/-- Empirical Borel measure of block `B_k` inside `Subshift`. -/
noncomputable def empMeasureB (k : ℕ) : MeasureTheory.Measure Subshift :=
  (((blockLen k : ENNReal))⁻¹) •
    ∑ j ∈ Finset.range (blockLen k),
      MeasureTheory.Measure.dirac (shiftMap^[blockLen (k + 1) + blockLen k + j] omegaPoint)

/-- Proof that `empMeasureA k` is a Borel probability measure on `Subshift`. -/
theorem empMeasureA_isProb (k : ℕ) : MeasureTheory.IsProbabilityMeasure (empMeasureA k) := by
  refine ⟨?_⟩
  have hne : (blockLen k : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos k).ne'
  simp [empMeasureA, ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)]

/-- Proof that `empMeasureB k` is a Borel probability measure on `Subshift`. -/
theorem empMeasureB_isProb (k : ℕ) : MeasureTheory.IsProbabilityMeasure (empMeasureB k) := by
  refine ⟨?_⟩
  have hne : (blockLen k : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos k).ne'
  simp [empMeasureB, ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)]

/-- The `A`-species shift-invariant Borel probability measure `muA` on `Subshift`. -/
noncomputable def muA : MeasureTheory.Measure Subshift :=
  (@Filter.limUnder (MeasureTheory.ProbabilityMeasure Subshift)
    MeasureTheory.ProbabilityMeasure.instTopologicalSpace
    ℕ ⟨⟨empMeasureA 0, empMeasureA_isProb 0⟩⟩ Filter.atTop
    (fun k : ℕ => ⟨empMeasureA k, empMeasureA_isProb k⟩)).toMeasure

/-- The `B`-species shift-invariant Borel probability measure `muB` on `Subshift`. -/
noncomputable def muB : MeasureTheory.Measure Subshift :=
  (@Filter.limUnder (MeasureTheory.ProbabilityMeasure Subshift)
    MeasureTheory.ProbabilityMeasure.instTopologicalSpace
    ℕ ⟨⟨empMeasureB 0, empMeasureB_isProb 0⟩⟩ Filter.atTop
    (fun k : ℕ => ⟨empMeasureB k, empMeasureB_isProb k⟩)).toMeasure

/-- The one-parameter family `(1 - t) muA + t muB` of shift-invariant probability measures. -/
noncomputable def convexMix (t : ℝ) : MeasureTheory.Measure Subshift :=
  ENNReal.ofReal (1 - t) • muA + ENNReal.ofReal t • muB

/-- The symmetric non-ergodic invariant probability measure `mu = (1 / 2) muA + (1 / 2) muB`
whose Birkhoff generic set is `F_sigma` and not `G_delta`. -/
noncomputable def mu : MeasureTheory.Measure Subshift := convexMix (1 / 2)

/-- The continuous single-site coordinate observable `1_{[true]}` on `Subshift`. -/
def oneObs : C(Subshift, ℝ) :=
  ⟨fun x => if x.1 0 = true then 1 else 0,
    Continuous.comp (g := fun b : Bool => if b = true then (1 : ℝ) else 0)
      continuous_bot ((continuous_apply 0).comp continuous_subtype_val)⟩

section MeasureProperties

open scoped ENNReal
open Filter Finset MeasureTheory Topology

/-- Exact product formula and sharp bounds `3 / 64 < alphaInf < 1 / 16` for the asymptotic
`A`-block one-density `alphaInf`. -/
theorem alphaInf_properties :
    Tendsto alphaSeq atTop (𝓝 alphaInf) ∧
    Tendsto (fun k : ℕ => ∏ j ∈ range k, (1 - 3 / (2 * (multParam j : ℝ))))
      atTop (𝓝 (1 - 2 * alphaInf)) ∧
    (3 / 64 : ℝ) < alphaInf ∧ alphaInf < 1 / 16 := by
  have hmono : Monotone alphaSeq := fun a b hab => by
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine ih.trans ?_
      have hrec := alphaSeq_rec m
      have hb := (alphaSeq_bounds m).2.1
      have hpos : 0 < 1 - 2 * alphaSeq m := by linarith
      have hmp : (0 : ℝ) < (multParam m : ℝ) := Nat.cast_pos.mpr (multParam_pos m)
      have hm : (0 : ℝ) < 3 / (2 * (multParam m : ℝ)) :=
        div_pos (by norm_num) (mul_pos (by norm_num) hmp)
      have hlt : (1 - 3 / (2 * (multParam m : ℝ))) * (1 - 2 * alphaSeq m) <
          1 * (1 - 2 * alphaSeq m) := mul_lt_mul_of_pos_right (by linarith) hpos
      linarith
  have htend : Tendsto alphaSeq atTop (𝓝 alphaInf) := by
    have ⟨c, hc⟩ : ∃ c : ℝ, Tendsto alphaSeq atTop (𝓝 c) :=
      ⟨_, tendsto_atTop_ciSup hmono ⟨1 / 16, by rintro _ ⟨k, rfl⟩; exact (alphaSeq_bounds
        k).2.1.le⟩⟩
    have heq : alphaInf = c := Filter.Tendsto.limUnder_eq hc
    rwa [heq]
  have hprod : Tendsto (fun k : ℕ => ∏ j ∈ range k, (1 - 3 / (2 * (multParam j : ℝ))))
      atTop (𝓝 (1 - 2 * alphaInf)) := by
    have h0 : Tendsto (fun k : ℕ => 1 - 2 * alphaSeq k) atTop (𝓝 (1 - 2 * alphaInf)) :=
      tendsto_const_nhds.sub (htend.const_mul 2)
    exact h0.congr fun k => alphaSeq_prod k
  have h1 : alphaSeq 1 = 3 / 64 := by
    have hr := alphaSeq_rec 0
    have h0 : alphaSeq 0 = 0 := by simp [alphaSeq, blockOnes_zero.1]
    have hm0 : (multParam 0 : ℝ) = 16 := by unfold multParam; norm_num
    rw [h0, hm0] at hr; linarith
  have h2_gt : (3 / 64 : ℝ) < alphaSeq 2 := by
    have hr := alphaSeq_rec 1
    have hm1 : (multParam 1 : ℝ) = 64 := by unfold multParam; norm_num
    rw [h1, hm1] at hr; linarith
  have hge2 : alphaSeq 2 ≤ alphaInf :=
    ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop 2] with k hk; exact hmono hk)
  have hupper : alphaInf < 1 / 16 := by
    have hprod_ge : ∀ k : ℕ, (7 / 8 : ℝ) + 1 / 512 ≤ 1 - 2 * alphaSeq k := fun k => by
      have hsum : 1 - ∑ j ∈ range k, (3 / (2 * (multParam j : ℝ))) ≤
          ∏ j ∈ range k, (1 - 3 / (2 * (multParam j : ℝ))) := by
        induction k with
        | zero => simp
        | succ m ihm =>
          rw [prod_range_succ, sum_range_succ]
          have hm : (16 : ℝ) ≤ (multParam m : ℝ) := by exact_mod_cast multParam_ge m
          have hc0 : (0 : ℝ) ≤ 3 / (2 * (multParam m : ℝ)) := by positivity
          have hc1 : (0 : ℝ) ≤ 1 - 3 / (2 * (multParam m : ℝ)) := by
            have : 3 / (2 * (multParam m : ℝ)) ≤ 3 / 32 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
            linarith
          have hS0 : (0 : ℝ) ≤ ∑ j ∈ range m, (3 / (2 * (multParam j : ℝ))) :=
            sum_nonneg fun _ _ => div_nonneg (by norm_num) (mul_nonneg (by norm_num)
              (Nat.cast_nonneg _))
          nlinarith [mul_le_mul_of_nonneg_right ihm hc1, mul_nonneg hc0 hS0]
      have hterm : ∀ j : ℕ, 3 / (2 * (multParam j : ℝ)) = (3 / 32) * (1 / 4 : ℝ) ^ j := fun j => by
        unfold multParam
        rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          show ((4 ^ 2 : ℕ) : ℝ) = 16 by norm_num, one_div_pow]
        ring
      have hgs := geom_sum_eq (x := (1 / 4 : ℝ)) (by norm_num) k
      have hp0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
      have hsum_le : ∑ j ∈ range k, (3 / (2 * (multParam j : ℝ))) ≤ 1 / 8 := by
        have hsub : ((1 / 4 : ℝ) - 1) = -(3 / 4) := by norm_num
        simp_rw [hterm, ← mul_sum, hgs, hsub]; linarith
      rcases k with _ | _ | k'
      · simp [alphaSeq, blockOnes_zero.1]; norm_num
      · rw [h1]; norm_num
      · have h2 : 1 - 2 * alphaSeq 2 = (29 / 32 : ℝ) * (125 / 128) := by
          rw [alphaSeq_prod, prod_range_succ, prod_range_succ, prod_range_zero]
          unfold multParam; norm_num
        have htail : ∀ r : ℕ,
            (1 - 2 * alphaSeq 2) * (1 - ∑ j ∈ range r, (3 / (2 * (multParam (j + 2) : ℝ)))) ≤
              1 - 2 * alphaSeq (r + 2) := by
          intro r
          induction r with
          | zero => simp
          | succ s ihs =>
            have hrec := alphaSeq_rec (s + 2)
            rw [show s + 1 + 2 = (s + 2) + 1 by omega, hrec, sum_range_succ]
            have hm : (16 : ℝ) ≤ (multParam (s + 2) : ℝ) := by exact_mod_cast multParam_ge (s + 2)
            have hc0 : (0 : ℝ) ≤ 3 / (2 * (multParam (s + 2) : ℝ)) := by positivity
            have hc1 : (0 : ℝ) ≤ 1 - 3 / (2 * (multParam (s + 2) : ℝ)) := by
              have : 3 / (2 * (multParam (s + 2) : ℝ)) ≤ 3 / 32 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
              linarith
            have hS0 : (0 : ℝ) ≤ ∑ j ∈ range s, (3 / (2 * (multParam (j + 2) : ℝ))) :=
              sum_nonneg fun _ _ => div_nonneg (by norm_num) (mul_nonneg (by norm_num)
                (Nat.cast_nonneg _))
            have h2pos : 0 < 1 - 2 * alphaSeq 2 := by rw [h2]; norm_num
            nlinarith [mul_le_mul_of_nonneg_left ihs hc1, mul_nonneg hc0 hS0, mul_nonneg h2pos.le
              hc0]
        have htsum : ∑ j ∈ range k', (3 / (2 * (multParam (j + 2) : ℝ))) ≤ 1 / 128 := by
          have ht2 : ∀ j : ℕ, 3 / (2 * (multParam (j + 2) : ℝ)) =
              (3 / 512) * (1 / 4 : ℝ) ^ j := fun j => by
            rw [hterm, pow_add]; norm_num; ring
          have hg2 := geom_sum_eq (x := (1 / 4 : ℝ)) (by norm_num) k'
          have hp2 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k' := by positivity
          have hsub : ((1 / 4 : ℝ) - 1) = -(3 / 4) := by norm_num
          simp_rw [ht2, ← mul_sum, hg2, hsub]; linarith
        have h2pos : 0 < 1 - 2 * alphaSeq 2 := by rw [h2]; norm_num
        have hmul : (1 - 2 * alphaSeq 2) * (1 - 1 / 128) ≤ 1 - 2 * alphaSeq (k' + 2) :=
          le_trans (mul_le_mul_of_nonneg_left (by linarith) h2pos.le) (htail k')
        rw [h2] at hmul; linarith
    have hlim_ge : (7 / 8 : ℝ) + 1 / 512 ≤ 1 - 2 * alphaInf :=
      ge_of_tendsto (tendsto_const_nhds.sub (htend.const_mul 2)) (Eventually.of_forall hprod_ge)
    linarith
  exact ⟨htend, hprod, lt_of_lt_of_le h2_gt hge2, hupper⟩

private noncomputable def limitFreq (L : ℕ) (u : Fin L → Bool) (t : BlockTag) : ℝ :=
  limUnder atTop (fun k : ℕ => blockFreq L u k t)

private theorem limitFreq_AB (L : ℕ) (u : Fin L → Bool) {t : BlockTag}
    (ht : t = BlockTag.A ∨ t = BlockTag.B) :
    Tendsto (fun k : ℕ => blockFreq L u k t) atTop (𝓝 (limitFreq L u t)) ∧
    ∀ k : ℕ, L ≤ blockLen k →
      |blockFreq L u k t - limitFreq L u t| ≤
        2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := blockFreq_converges_AB L u ht
  have heq : limitFreq L u t = c := hc.limUnder_eq
  rw [heq]
  exact ⟨hc, hbound⟩

private theorem empMeasure_integral (k : ℕ) (off : ℕ) (g : C(Subshift, ℝ)) :
    ∫ y, g y ∂((((blockLen k : ENNReal))⁻¹) •
      ∑ j ∈ range (blockLen k), Measure.dirac (shiftMap^[off + j] omegaPoint)) =
      (∑ j ∈ range (blockLen k), g (shiftMap^[off + j] omegaPoint)) / (blockLen k : ℝ) := by
  have _ : CompactSpace Subshift := subshift_compactSpace
  simp only [integral_smul_measure,
    integral_finsetSum_measure (fun _ _ =>
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)),
    integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]

private theorem empMeasure_cylInd_approx (L : ℕ) (u : Fin L → Bool) {k : ℕ} (hk : L ≤ blockLen k)
    (off : ℕ) (t : BlockTag)
    (hemb : ∀ i < blockLen k, omegaStar (off + i) = blockSym k t i) :
    |∫ y, cylInd L u y ∂((((blockLen k : ENNReal))⁻¹) •
        ∑ j ∈ range (blockLen k), Measure.dirac (shiftMap^[off + j] omegaPoint)) -
      blockFreq L u k t| ≤ (L : ℝ) / (blockLen k : ℝ) := by
  rw [empMeasure_integral, blockFreq]
  set p := blockLen k
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
  have hsplit : ∑ j ∈ range p, cylInd L u (shiftMap^[off + j] omegaPoint) =
      (∑ j ∈ range (p - L), cylInd L u (shiftMap^[off + j] omegaPoint)) +
      (∑ j ∈ Ico (p - L) p, cylInd L u (shiftMap^[off + j] omegaPoint)) := by
    rw [← sum_range_add_sum_Ico _ (Nat.sub_le p L)]
  have hmain : ∑ j ∈ range (p - L), cylInd L u (shiftMap^[off + j] omegaPoint) =
      (wordCount L u (blockSym k t) 0 (p - L) : ℝ) := by
    unfold wordCount
    rw [Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j < p - L := mem_range.mp hj
    have hiff : (∀ i : Fin L, (shiftMap^[off + j] omegaPoint).1 i.1 = u i) ↔
        (∀ i : Fin L, blockSym k t (0 + j + i.1) = u i) :=
      forall_congr' fun i => by
        rw [shiftMap_iterate_val, rawShift_iterate_apply, zero_add, add_assoc]
        exact Iff.of_eq (congrArg (· = u i) (hemb (j + i.1) (by omega)))
    change (if ∀ i : Fin L, (shiftMap^[off + j] omegaPoint).1 i.1 = u i then (1 : ℝ) else 0) = _
    by_cases hc : ∀ i : Fin L, (shiftMap^[off + j] omegaPoint).1 i.1 = u i
    · rw [if_pos hc, if_pos (hiff.mp hc)]; simp
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; simp
  have htail0 : 0 ≤ ∑ j ∈ Ico (p - L) p, cylInd L u (shiftMap^[off + j] omegaPoint) :=
    sum_nonneg fun j _ => by change 0 ≤ if _ then (1 : ℝ) else 0; split_ifs <;> norm_num
  have htail : ∑ j ∈ Ico (p - L) p, cylInd L u (shiftMap^[off + j] omegaPoint) ≤ (L : ℝ) := by
    calc ∑ j ∈ Ico (p - L) p, cylInd L u (shiftMap^[off + j] omegaPoint)
        ≤ ∑ _j ∈ Ico (p - L) p, (1 : ℝ) := sum_le_sum fun j _ => by
          change (if _ then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num
      _ = (L : ℝ) := by simp [Nat.sub_sub_self hk]
  rw [hsplit, hmain, ← sub_div, add_sub_cancel_left, abs_div, abs_of_pos hp, abs_of_nonneg htail0]
  exact div_le_div_of_nonneg_right htail hp.le

private theorem empProb_converges (off : ℕ → ℕ) (t : BlockTag)
    (ht : t = BlockTag.A ∨ t = BlockTag.B)
    (hemb : ∀ k i, i < blockLen k → omegaStar (off k + i) = blockSym k t i)
    (em : ℕ → Measure Subshift) (hprob : ∀ k, IsProbabilityMeasure (em k))
    (hem : ∀ k, em k = (((blockLen k : ENNReal))⁻¹) •
      ∑ j ∈ range (blockLen k), Measure.dirac (shiftMap^[off k + j] omegaPoint)) :
    let seq : ℕ → ProbabilityMeasure Subshift := fun k => ⟨em k, hprob k⟩
    let μt : Measure Subshift :=
      (@Filter.limUnder (ProbabilityMeasure Subshift)
        ProbabilityMeasure.instTopologicalSpace ℕ ⟨seq 0⟩ atTop seq).toMeasure
    IsInvariantProb shiftMap μt ∧
    (∀ (L : ℕ) (u : Fin L → Bool), ∫ y, cylInd L u y ∂μt = limitFreq L u t) ∧
    (∀ g : C(Subshift, ℝ), Tendsto (fun k => ∫ y, g y ∂(em k)) atTop (𝓝 (∫ y, g y ∂μt))) := by
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let _ : MetricSpace Subshift := @Subtype.metricSpace (ℕ → Bool) subshiftSet ms0
  have _ : CompactSpace Subshift := subshift_compactSpace
  have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
  intro seq μt
  have hcyl_tend : ∀ (L : ℕ) (u : Fin L → Bool),
      Tendsto (fun k => ∫ y, cylInd L u y ∂(em k)) atTop (𝓝 (limitFreq L u t)) := by
    intro L u
    have hbf := (limitFreq_AB L u ht).1
    have hdiff : Tendsto (fun k => ∫ y, cylInd L u y ∂(em k) - blockFreq L u k t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp blockLen_strictMono.tendsto_atTop) :
          Tendsto (fun k : ℕ => (L : ℝ) / (blockLen k : ℝ)) atTop (𝓝 0)))
      filter_upwards [eventually_ge_atTop L] with k hk
      rw [Real.norm_eq_abs, hem k]
      exact empMeasure_cylInd_approx L u (le_trans hk (lt_blockLen k).le) (off k) t (hemb k)
    simpa using hbf.add hdiff
  have hall_cauchy : ∀ g : C(Subshift, ℝ), CauchySeq (fun k => ∫ y, g y ∂(em k)) := by
    intro g
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨L, coef, _, happrox⟩ := uniform_approx_by_cylinders g (show 0 < ε / 3 by linarith)
    let approxFn : C(Subshift, ℝ) := ∑ u : Fin L → Bool, coef u • cylInd L u
    have hpt : ∀ x : Subshift, |g x - approxFn x| ≤ ε / 3 := fun x => by
      have hval : approxFn x = ∑ u : Fin L → Bool, coef u * cylInd L u x := by
        simp [approxFn]
      rw [hval]; exact (happrox x).le
    have happrox_tend : Tendsto (fun k => ∫ y, approxFn y ∂(em k))
        atTop (𝓝 (∑ u : Fin L → Bool, coef u * limitFreq L u t)) := by
      have heq : ∀ k, ∫ y, approxFn y ∂(em k) =
          ∑ u : Fin L → Bool, coef u * ∫ y, cylInd L u y ∂(em k) := fun k => by
        have _ := hprob k
        have hfn : (fun y => approxFn y) =
            fun y => ∑ u : Fin L → Bool, coef u * cylInd L u y := by ext y; simp [approxFn]
        rw [hfn, integral_finsetSum univ fun u _ =>
          ((cylInd L u).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul _]
        exact sum_congr rfl fun u _ => integral_const_mul (coef u) _
      simp_rw [heq]
      exact tendsto_finsetSum univ fun u _ => (hcyl_tend L u).const_mul (coef u)
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp happrox_tend.cauchySeq (ε / 3) (by linarith)
    have hint_diff : ∀ k, |∫ y, g y ∂(em k) - ∫ y, approxFn y ∂(em k)| ≤ ε / 3 := fun k => by
      have _ := hprob k
      have hgi : Integrable (fun y => g y) (em k) :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
      have hai : Integrable (fun y => approxFn y) (em k) :=
        approxFn.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace approxFn)
      rw [← integral_sub hgi hai, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ y, ‖g y - approxFn y‖ ∂(em k) ≤ ∫ _ : Subshift, (ε / 3) ∂(em k) :=
        integral_mono (hgi.sub hai).norm (integrable_const (ε / 3))
          (fun y => (Real.norm_eq_abs _).trans_le (hpt y))
      have hrhs : ∫ _ : Subshift, (ε / 3) ∂(em k) = ε / 3 := by simp [probReal_univ]
      rw [hrhs] at hle
      exact hle
    refine ⟨K, fun a ha b hb => ?_⟩
    have hab : |∫ y, approxFn y ∂(em a) - ∫ y, approxFn y ∂(em b)| < ε / 3 := by
      simpa [Real.dist_eq] using hK a ha b hb
    have hda := hint_diff a
    have hdb := hint_diff b
    rw [Real.dist_eq]
    have h1 := abs_sub_le (∫ y, g y ∂(em a)) (∫ y, approxFn y ∂(em a)) (∫ y, g y ∂(em b))
    have h2 := abs_sub_le (∫ y, approxFn y ∂(em a)) (∫ y, approxFn y ∂(em b)) (∫ y, g y ∂(em b))
    rw [abs_sub_comm (∫ y, approxFn y ∂(em b)) (∫ y, g y ∂(em b))] at h2
    linarith
  have hall_lim : ∀ g : C(Subshift, ℝ), ∃ cg : ℝ,
      Tendsto (fun k => ∫ y, g y ∂(em k)) atTop (𝓝 cg) :=
    fun g => cauchySeq_tendsto_of_complete (hall_cauchy g)
  let u0 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu0 : (u0 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨plim, _, hplim⟩ := isCompact_univ.ultrafilter_le_nhds' (u0.map seq) Filter.univ_mem
  have hplim_int : ∀ g : C(Subshift, ℝ),
      Tendsto (fun k => ∫ y, g y ∂(em k)) atTop (𝓝 (∫ y, g y ∂(plim : Measure Subshift))) := by
    intro g
    obtain ⟨cg, hcg⟩ := hall_lim g
    have h1 : Tendsto (fun k => ∫ y, g y ∂(em k)) (u0 : Filter ℕ) (𝓝 cg) := hcg.mono_left hu0
    have h2 : Tendsto (fun k => ∫ y, g y ∂(em k)) (u0 : Filter ℕ)
        (𝓝 (∫ y, g y ∂(plim : Measure Subshift))) :=
      let ⟨B, _, hB⟩ := continuousMap_abs_bound g
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplim
        ⟨g, 2 * B, fun x y => by
          rw [Real.dist_eq]; change |g x - g y| ≤ 2 * B
          linarith [abs_sub (g x) (g y), hB x, hB y]⟩
    rwa [tendsto_nhds_unique h1 h2] at hcg
  have hseq_tend : Tendsto seq atTop (𝓝 plim) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => hplim_int g.toContinuousMap
  have hμt_eq : μt = (plim : Measure Subshift) := by
    have _ : Nonempty (ProbabilityMeasure Subshift) := ⟨seq 0⟩
    exact congrArg ProbabilityMeasure.toMeasure hseq_tend.limUnder_eq
  rw [hμt_eq]
  have hinv : (plim : Measure Subshift).map shiftMap = (plim : Measure Subshift) := by
    have _ : IsProbabilityMeasure ((plim : Measure Subshift).map shiftMap) :=
      (Measure.isProbabilityMeasure_map_iff shiftMap_continuous.measurable.aemeasurable).2 plim.2
    refine probMeasure_eq_of_integral_eq fun g => ?_
    let gT : C(Subshift, ℝ) := g.comp ⟨shiftMap, shiftMap_continuous⟩
    rw [integral_map shiftMap_continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    obtain ⟨B, _, hB⟩ := continuousMap_abs_bound g
    have hdiff : Tendsto (fun k => ∫ y, gT y ∂(em k) - ∫ y, g y ∂(em k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_)
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp blockLen_strictMono.tendsto_atTop) :
          Tendsto (fun k : ℕ => 2 * B / (blockLen k : ℝ)) atTop (𝓝 0)))
      have hpk : (0 : ℝ) < (blockLen k : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
      rw [Real.norm_eq_abs, hem k, empMeasure_integral, empMeasure_integral, ← sub_div, abs_div,
        abs_of_pos hpk]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have htel : (∑ j ∈ range (blockLen k), gT (shiftMap^[off k + j] omegaPoint)) -
          (∑ j ∈ range (blockLen k), g (shiftMap^[off k + j] omegaPoint)) =
          g (shiftMap^[off k + blockLen k] omegaPoint) - g (shiftMap^[off k] omegaPoint) := by
        have hsh : ∀ j, gT (shiftMap^[off k + j] omegaPoint) =
            g (shiftMap^[off k + (j + 1)] omegaPoint) := fun j => by
          change g (shiftMap (shiftMap^[off k + j] omegaPoint)) =
            g (shiftMap^[off k + (j + 1)] omegaPoint)
          rw [← Function.iterate_succ_apply' shiftMap, Nat.succ_eq_add_one, Nat.add_assoc]
        simp_rw [hsh]
        have hs1 := sum_range_succ (fun j => g (shiftMap^[off k + j] omegaPoint)) (blockLen k)
        have hs2 := sum_range_succ' (fun j => g (shiftMap^[off k + j] omegaPoint)) (blockLen k)
        simp only [Nat.add_zero] at hs2
        linarith
      rw [htel]
      have h1 := hB (shiftMap^[off k + blockLen k] omegaPoint)
      have h2 := hB (shiftMap^[off k] omegaPoint)
      have h3 := abs_sub (g (shiftMap^[off k + blockLen k] omegaPoint))
        (g (shiftMap^[off k] omegaPoint))
      linarith
    exact tendsto_nhds_unique (hplim_int gT) (by simpa using (hplim_int g).add hdiff)
  exact ⟨⟨plim.prop, hinv⟩,
    fun L u => tendsto_nhds_unique (hplim_int (cylInd L u)) (hcyl_tend L u), hplim_int⟩

private theorem muA_spec :
    IsInvariantProb shiftMap muA ∧
    (∀ (L : ℕ) (u : Fin L → Bool), ∫ y, cylInd L u y ∂muA = limitFreq L u BlockTag.A) := by
  obtain ⟨h1, h2, _⟩ := empProb_converges (fun k => blockLen (k + 1)) BlockTag.A (Or.inl rfl)
    (fun k _ hi => omegaStar_embed_A k hi) empMeasureA empMeasureA_isProb (fun _ => rfl)
  exact ⟨h1, h2⟩

private theorem muB_spec :
    IsInvariantProb shiftMap muB ∧
    (∀ (L : ℕ) (u : Fin L → Bool), ∫ y, cylInd L u y ∂muB = limitFreq L u BlockTag.B) := by
  obtain ⟨h1, h2, _⟩ := empProb_converges (fun k => blockLen (k + 1) + blockLen k) BlockTag.B
    (Or.inr rfl) (fun k _ hi => omegaStar_embed_B k hi) empMeasureB empMeasureB_isProb
    (fun _ => rfl)
  exact ⟨h1, h2⟩

/-- Invariance of `convexMix t = (1 - t) muA + t muB` for every `t in [0, 1]`, and exact
evaluations of the coordinate observable `oneObs` under `muA`, `muB`, `convexMix t`, and `mu`. -/
theorem convexMix_invariant_and_oneObs :
    IsInvariantProb shiftMap muA ∧ IsInvariantProb shiftMap muB ∧ IsInvariantProb shiftMap mu ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsInvariantProb shiftMap (convexMix t)) ∧
    ∫ y, oneObs y ∂muA = alphaInf ∧
    ∫ y, oneObs y ∂muB = 1 - alphaInf ∧
    ∫ y, oneObs y ∂mu = 1 / 2 ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∫ y, oneObs y ∂(convexMix t) = (1 - t) * alphaInf + t * (1 - alphaInf)) ∧
    muA ≠ muB := by
  have hA := muA_spec
  have hB := muB_spec
  have _ : IsProbabilityMeasure muA := hA.1.1
  have _ : IsProbabilityMeasure muB := hB.1.1
  have _ : CompactSpace Subshift := subshift_compactSpace
  have hmix : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsInvariantProb shiftMap (convexMix t) := by
    intro t ht0 ht1
    have hprob : IsProbabilityMeasure (convexMix t) := by
      refine ⟨?_⟩
      simp only [convexMix, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        measure_univ, smul_eq_mul, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
      simp
    have hmap : (convexMix t).map shiftMap = convexMix t := by
      unfold convexMix
      rw [Measure.map_add _ _ shiftMap_continuous.measurable, Measure.map_smul,
        Measure.map_smul, hA.1.2, hB.1.2] <;> exact shiftMap_continuous.measurable.aemeasurable
    exact ⟨hprob, hmap⟩
  let u1 : Fin 1 → Bool := fun _ => true
  have hone_eq : oneObs = cylInd 1 u1 := by
    ext x
    simp only [oneObs, cylInd, ContinuousMap.coe_mk]
    have hiff : x.1 0 = true ↔ ∀ i : Fin 1, x.1 i.1 = true :=
      ⟨fun h i => by rw [Fin.eq_zero i]; exact h, fun h => h 0⟩
    by_cases hc : x.1 0 = true
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  have hfreqA : Tendsto (fun k => blockFreq 1 u1 k BlockTag.A) atTop (𝓝 alphaInf) := by
    have hdiff : Tendsto (fun k => blockFreq 1 u1 k BlockTag.A - alphaSeq k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_)
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp blockLen_strictMono.tendsto_atTop) :
          Tendsto (fun k : ℕ => (1 : ℝ) / (blockLen k : ℝ)) atTop (𝓝 0)))
      have hpk : (0 : ℝ) < (blockLen k : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
      rw [Real.norm_eq_abs, blockFreq, alphaSeq, ← sub_div, abs_div, abs_of_pos hpk]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hp1 : 1 ≤ blockLen k := blockLen_pos k
      have hwc : wordCount 1 u1 (blockSym k BlockTag.A) 0 (blockLen k) =
          blockOnes k BlockTag.A := by
        unfold wordCount blockOnes onesIn
        refine sum_congr rfl fun j _ => ?_
        have hiff : (∀ i : Fin 1, blockSym k BlockTag.A (0 + j + i.1) = true) ↔
            blockSym k BlockTag.A (0 + j) = true :=
          ⟨fun h => by simpa using h 0, fun h i => by rw [Fin.eq_zero i]; simpa using h⟩
        by_cases hc : blockSym k BlockTag.A (0 + j) = true
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
      have hsp : wordCount 1 u1 (blockSym k BlockTag.A) 0 (blockLen k) =
          wordCount 1 u1 (blockSym k BlockTag.A) 0 (blockLen k - 1) +
          wordCount 1 u1 (blockSym k BlockTag.A) (blockLen k - 1) 1 := by
        have h0 := wordCount_add 1 u1 (blockSym k BlockTag.A) 0 (blockLen k - 1) 1
        rwa [Nat.sub_add_cancel hp1, zero_add] at h0
      have hle : (wordCount 1 u1 (blockSym k BlockTag.A) (blockLen k - 1) 1 : ℝ) ≤ 1 := by
        exact_mod_cast wordCount_le 1 u1 _ _ 1
      have hge : (0 : ℝ) ≤ (wordCount 1 u1 (blockSym k BlockTag.A) (blockLen k - 1) 1 : ℝ) :=
        Nat.cast_nonneg _
      rw [← hwc, hsp, Nat.cast_add, abs_le]; constructor <;> linarith
    simpa using alphaInf_properties.1.add hdiff
  have hintA : ∫ y, oneObs y ∂muA = alphaInf := by
    rw [hone_eq, hA.2 1 u1]
    exact tendsto_nhds_unique (limitFreq_AB 1 u1 (Or.inl rfl)).1 hfreqA
  have hfreqB : Tendsto (fun k => blockFreq 1 u1 k BlockTag.B) atTop (𝓝 (1 - alphaInf)) := by
    have hbeta : Tendsto (fun k => (blockOnes k BlockTag.B : ℝ) / (blockLen k : ℝ))
        atTop (𝓝 (1 - alphaInf)) := by
      have heq : ∀ k, (blockOnes k BlockTag.B : ℝ) / (blockLen k : ℝ) = 1 - alphaSeq k :=
        fun k => by
        have hAB : (blockOnes k BlockTag.A : ℝ) + (blockOnes k BlockTag.B : ℝ) =
            (blockLen k : ℝ) := by exact_mod_cast (blockOnes_symm_and_half k).1
        have hp : (blockLen k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos k).ne'
        unfold alphaSeq; field_simp; linarith
      simp_rw [heq]
      exact tendsto_const_nhds.sub alphaInf_properties.1
    have hdiff : Tendsto (fun k => blockFreq 1 u1 k BlockTag.B -
        (blockOnes k BlockTag.B : ℝ) / (blockLen k : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_)
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp blockLen_strictMono.tendsto_atTop) :
          Tendsto (fun k : ℕ => (1 : ℝ) / (blockLen k : ℝ)) atTop (𝓝 0)))
      have hpk : (0 : ℝ) < (blockLen k : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
      rw [Real.norm_eq_abs, blockFreq, ← sub_div, abs_div, abs_of_pos hpk]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hp1 : 1 ≤ blockLen k := blockLen_pos k
      have hwc : wordCount 1 u1 (blockSym k BlockTag.B) 0 (blockLen k) =
          blockOnes k BlockTag.B := by
        unfold wordCount blockOnes onesIn
        refine sum_congr rfl fun j _ => ?_
        have hiff : (∀ i : Fin 1, blockSym k BlockTag.B (0 + j + i.1) = true) ↔
            blockSym k BlockTag.B (0 + j) = true :=
          ⟨fun h => by simpa using h 0, fun h i => by rw [Fin.eq_zero i]; simpa using h⟩
        by_cases hc : blockSym k BlockTag.B (0 + j) = true
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
      have hsp : wordCount 1 u1 (blockSym k BlockTag.B) 0 (blockLen k) =
          wordCount 1 u1 (blockSym k BlockTag.B) 0 (blockLen k - 1) +
          wordCount 1 u1 (blockSym k BlockTag.B) (blockLen k - 1) 1 := by
        have h0 := wordCount_add 1 u1 (blockSym k BlockTag.B) 0 (blockLen k - 1) 1
        rwa [Nat.sub_add_cancel hp1, zero_add] at h0
      have hle : (wordCount 1 u1 (blockSym k BlockTag.B) (blockLen k - 1) 1 : ℝ) ≤ 1 := by
        exact_mod_cast wordCount_le 1 u1 _ _ 1
      have hge : (0 : ℝ) ≤ (wordCount 1 u1 (blockSym k BlockTag.B) (blockLen k - 1) 1 : ℝ) :=
        Nat.cast_nonneg _
      rw [← hwc, hsp, Nat.cast_add, abs_le]; constructor <;> linarith
    simpa using hbeta.add hdiff
  have hintB : ∫ y, oneObs y ∂muB = 1 - alphaInf := by
    rw [hone_eq, hB.2 1 u1]
    exact tendsto_nhds_unique (limitFreq_AB 1 u1 (Or.inr rfl)).1 hfreqB
  have hmix_int : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ g : C(Subshift, ℝ),
      ∫ y, g y ∂(convexMix t) = (1 - t) * ∫ y, g y ∂muA + t * ∫ y, g y ∂muB := by
    intro t ht0 ht1 g
    unfold convexMix
    have hiA : Integrable (fun y => g y) (ENNReal.ofReal (1 - t) • muA) :=
      (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace g)).smul_measure ENNReal.ofReal_ne_top
    have hiB : Integrable (fun y => g y) (ENNReal.ofReal t • muB) :=
      (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace g)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hiA hiB, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
      smul_eq_mul, smul_eq_mul]
  have hmix_one : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∫ y, oneObs y ∂(convexMix t) = (1 - t) * alphaInf + t * (1 - alphaInf) := by
    intro t ht0 ht1
    rw [hmix_int t ht0 ht1 oneObs, hintA, hintB]
  have hintMu : ∫ y, oneObs y ∂mu = 1 / 2 := by
    change ∫ y, oneObs y ∂(convexMix (1 / 2)) = 1 / 2
    rw [hmix_one (1 / 2) (by norm_num) (by norm_num)]; ring
  have hne : muA ≠ muB := fun heq => by
    have h1 : alphaInf = 1 - alphaInf :=
      hintA.symm.trans ((congrArg (fun ν => ∫ y, oneObs y ∂ν) heq).trans hintB)
    have hlt := alphaInf_properties.2.2.2
    linarith
  exact ⟨hA.1, hB.1, hmix (1 / 2) (by norm_num) (by norm_num), hmix,
    hintA, hintB, hintMu, hmix_one, hne⟩

private theorem mem_genericPoints_of_cylInd {ν : Measure Subshift} [IsProbabilityMeasure ν]
    {x : Subshift}
    (hcyl : ∀ (L : ℕ) (u : Fin L → Bool),
      Tendsto (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => cylInd L u y) N x)
        atTop (𝓝 (∫ y, cylInd L u y ∂ν))) :
    x ∈ genericPoints shiftMap ν := by
  have _ : CompactSpace Subshift := subshift_compactSpace
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, coef, _, happrox⟩ := uniform_approx_by_cylinders f (show 0 < ε / 3 by linarith)
  let g : C(Subshift, ℝ) := ∑ u : Fin L → Bool, coef u • cylInd L u
  have hpt : ∀ y : Subshift, |f y - g y| ≤ ε / 3 := fun y => by
    have hg : g y = ∑ u : Fin L → Bool, coef u * cylInd L u y := by simp [g]
    rw [hg]; exact (happrox y).le
  have hg_int : ∫ y, g y ∂ν = ∑ u : Fin L → Bool, coef u * ∫ y, cylInd L u y ∂ν := by
    have hfn : (fun y => g y) = fun y => ∑ u : Fin L → Bool, coef u * cylInd L u y := by
      ext y; simp [g]
    rw [hfn, integral_finsetSum univ fun u _ =>
      ((cylInd L u).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _]
    exact sum_congr rfl fun u _ => integral_const_mul (coef u) _
  have hg_tend : Tendsto (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => g y) N x)
      atTop (𝓝 (∫ y, g y ∂ν)) := by
    have hba : ∀ N, birkhoffAverage ℝ shiftMap (fun y => g y) N x =
        ∑ u : Fin L → Bool, coef u * birkhoffAverage ℝ shiftMap (fun y => cylInd L u y) N x := by
      intro N
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, g, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]; ring
    simp_rw [hba, hg_int]
    exact tendsto_finsetSum univ fun u _ => (hcyl L u).const_mul (coef u)
  have hint : |∫ y, f y ∂ν - ∫ y, g y ∂ν| ≤ ε / 3 := by
    have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
    have hfi : Integrable (fun y => f y) ν :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hgi : Integrable (fun y => g y) ν :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    rw [← integral_sub hfi hgi, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ y, ‖f y - g y‖ ∂ν ≤ ∫ _ : Subshift, (ε / 3) ∂ν :=
      integral_mono (hfi.sub hgi).norm (integrable_const _)
        (fun y => (Real.norm_eq_abs _).trans_le (hpt y))
    simpa [probReal_univ] using hle
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hg_tend (ε / 3) (by linarith)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hN)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hba : |birkhoffAverage ℝ shiftMap (fun y => f y) N x -
      birkhoffAverage ℝ shiftMap (fun y => g y) N x| ≤ ε / 3 := by
    rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, ← mul_sub,
      birkhoffSum, birkhoffSum, ← sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hNr), inv_mul_eq_div, div_le_iff₀ hNr]
    calc |∑ i ∈ range N, (f (shiftMap^[i] x) - g (shiftMap^[i] x))|
        ≤ ∑ i ∈ range N, |f (shiftMap^[i] x) - g (shiftMap^[i] x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range N, (ε / 3) := sum_le_sum fun i _ => hpt (shiftMap^[i] x)
      _ = (ε / 3) * (N : ℝ) := by simp [mul_comm]
  have hgN : |birkhoffAverage ℝ shiftMap (fun y => g y) N x - ∫ y, g y ∂ν| < ε / 3 := by
    simpa [Real.dist_eq] using hN₀ N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq]
  have h1 := abs_sub_le (birkhoffAverage ℝ shiftMap (fun y => f y) N x)
    (birkhoffAverage ℝ shiftMap (fun y => g y) N x) (∫ y, f y ∂ν)
  have h2 := abs_sub_le (birkhoffAverage ℝ shiftMap (fun y => g y) N x)
    (∫ y, g y ∂ν) (∫ y, f y ∂ν)
  rw [abs_sub_comm (∫ y, g y ∂ν) (∫ y, f y ∂ν)] at h2
  linarith

private noncomputable def symFreq (L : ℕ) (u : Fin L → Bool) : ℝ :=
  (limitFreq L u BlockTag.A + limitFreq L u BlockTag.B) / 2

private theorem mu_integral_cylInd (L : ℕ) (u : Fin L → Bool) :
    ∫ y, cylInd L u y ∂mu = symFreq L u := by
  have _ : IsProbabilityMeasure muA := muA_spec.1.1
  have _ : IsProbabilityMeasure muB := muB_spec.1.1
  have _ : CompactSpace Subshift := subshift_compactSpace
  change ∫ y, cylInd L u y ∂(convexMix (1 / 2)) = symFreq L u
  unfold convexMix symFreq
  have hiA : Integrable (fun y => cylInd L u y) (ENNReal.ofReal (1 - 1 / 2) • muA) :=
    ((cylInd L u).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
  have hiB : Integrable (fun y => cylInd L u y) (ENNReal.ofReal (1 / 2) • muB) :=
    ((cylInd L u).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hiA hiB, integral_smul_measure, integral_smul_measure,
    muA_spec.2, muB_spec.2, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  ring

private theorem blockFreq_D_approx (L : ℕ) (u : Fin L → Bool) {k : ℕ} (hk : L ≤ blockLen k) :
    |blockFreq L u (k + 1) BlockTag.D - symFreq L u| ≤
      2 / (multParam k : ℝ) + 6 * (L : ℝ) / (blockLen k : ℝ) := by
  have happ := blockFreq_succ_approx L u hk BlockTag.D
  have hpairs : ∀ r : ℕ, ∑ j ∈ range (2 * r), blockFreq L u k (childTag BlockTag.D k j) =
      (r : ℝ) * (blockFreq L u k BlockTag.A + blockFreq L u k BlockTag.B) := by
    intro r
    induction r with
    | zero => simp
    | succ s ihs =>
      rw [show 2 * (s + 1) = 2 * s + 2 by ring, sum_range_succ, sum_range_succ, ihs,
        Nat.cast_succ]
      simp only [childTag, show (2 * s) % 2 = 0 by omega, ↓reduceIte,
        show (2 * s + 1) % 2 = 1 by omega, one_ne_zero]
      ring
  have hMr : (multParam k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multParam_pos k).ne'
  have havg : (∑ j ∈ range (2 * multParam k), blockFreq L u k (childTag BlockTag.D k j)) /
      (2 * (multParam k : ℝ)) = (blockFreq L u k BlockTag.A + blockFreq L u k BlockTag.B) / 2 := by
    rw [hpairs (multParam k)]; field_simp
  rw [havg] at happ
  have hA := (limitFreq_AB L u (Or.inl rfl)).2 k hk
  have hB := (limitFreq_AB L u (Or.inr rfl)).2 k hk
  have hhalf : |(blockFreq L u k BlockTag.A + blockFreq L u k BlockTag.B) / 2 - symFreq L u| ≤
      2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ) := by
    unfold symFreq
    have heq : (blockFreq L u k BlockTag.A + blockFreq L u k BlockTag.B) / 2 -
        (limitFreq L u BlockTag.A + limitFreq L u BlockTag.B) / 2 =
        ((blockFreq L u k BlockTag.A - limitFreq L u BlockTag.A) +
         (blockFreq L u k BlockTag.B - limitFreq L u BlockTag.B)) / 2 := by ring
    rw [heq, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have htri := abs_add_le (blockFreq L u k BlockTag.A - limitFreq L u BlockTag.A)
      (blockFreq L u k BlockTag.B - limitFreq L u BlockTag.B)
    linarith
  have htri := abs_sub_le (blockFreq L u (k + 1) BlockTag.D)
    ((blockFreq L u k BlockTag.A + blockFreq L u k BlockTag.B) / 2) (symFreq L u)
  have hcomb : 2 * (L : ℝ) / (blockLen k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ) =
      6 * (L : ℝ) / (blockLen k : ℝ) := by ring
  linarith

private theorem blockFreq_C_approx (L : ℕ) (u : Fin L → Bool) {k : ℕ} (hk : L ≤ blockLen k) :
    |blockFreq L u (k + 2) BlockTag.C - symFreq L u| ≤
      3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ) := by
  have hk1 : L ≤ blockLen (k + 1) := le_trans hk (blockLen_mono (Nat.le_succ k))
  have happ := blockFreq_succ_approx L u hk1 BlockTag.C
  have hD := blockFreq_D_approx L u hk
  set M1 := multParam (k + 1)
  have hM1p : (0 : ℝ) < (M1 : ℝ) := Nat.cast_pos.mpr (multParam_pos (k + 1))
  have hM1pos : (0 : ℝ) < 2 * (M1 : ℝ) := by positivity
  have havg_diff : |(∑ r ∈ range (2 * M1),
      blockFreq L u (k + 1) (childTag BlockTag.C (k + 1) r)) / (2 * (M1 : ℝ)) -
      blockFreq L u (k + 1) BlockTag.D| ≤ 1 / (M1 : ℝ) := by
    have hterm : ∑ r ∈ range (2 * M1),
        (blockFreq L u (k + 1) (childTag BlockTag.C (k + 1) r) -
          blockFreq L u (k + 1) BlockTag.D) =
        blockFreq L u (k + 1) BlockTag.C - blockFreq L u (k + 1) BlockTag.D := by
      rw [sum_eq_single 0]
      · simp [childTag]
      · intro r _ hr; simp [childTag, hr]
      · intro h0; exact False.elim (h0 (mem_range.mpr (two_multParam_pos (k + 1))))
    have hrw : (∑ r ∈ range (2 * M1),
        blockFreq L u (k + 1) (childTag BlockTag.C (k + 1) r)) / (2 * (M1 : ℝ)) -
        blockFreq L u (k + 1) BlockTag.D =
        (blockFreq L u (k + 1) BlockTag.C - blockFreq L u (k + 1) BlockTag.D) /
          (2 * (M1 : ℝ)) := by
      have hne : 2 * (M1 : ℝ) ≠ 0 := hM1pos.ne'
      rw [← hterm, sum_sub_distrib, sub_div]
      congr 1
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_div_cancel_left₀ _ hne]
    have hbC := blockFreq_in_Icc L u (k + 1) BlockTag.C
    have hbD := blockFreq_in_Icc L u (k + 1) BlockTag.D
    have hle1 : |blockFreq L u (k + 1) BlockTag.C - blockFreq L u (k + 1) BlockTag.D| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [hrw, abs_div, abs_of_pos hM1pos]
    calc |blockFreq L u (k + 1) BlockTag.C - blockFreq L u (k + 1) BlockTag.D| / (2 * (M1 : ℝ))
        ≤ 1 / (2 * (M1 : ℝ)) := div_le_div_of_nonneg_right hle1 hM1pos.le
      _ ≤ 1 / (M1 : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (multParam_pos (k + 1))) (by linarith)
  have hM_le : 1 / (M1 : ℝ) ≤ 1 / (multParam k : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (multParam_pos k))
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ (k + 2))))
  have hp_le : 2 * (L : ℝ) / (blockLen (k + 1) : ℝ) ≤ 2 * (L : ℝ) / (blockLen k : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (blockLen_pos k))
      (Nat.cast_le.mpr (blockLen_mono (Nat.le_succ k)))
  have h1 := abs_sub_le (blockFreq L u (k + 2) BlockTag.C)
    ((∑ r ∈ range (2 * M1), blockFreq L u (k + 1) (childTag BlockTag.C (k + 1) r)) /
      (2 * (M1 : ℝ))) (blockFreq L u (k + 1) BlockTag.D)
  have h2 := abs_sub_le (blockFreq L u (k + 2) BlockTag.C)
    (blockFreq L u (k + 1) BlockTag.D) (symFreq L u)
  have hcm : 1 / (multParam k : ℝ) + 2 / (multParam k : ℝ) = 3 / (multParam k : ℝ) := by ring
  have hcp : 2 * (L : ℝ) / (blockLen k : ℝ) + 6 * (L : ℝ) / (blockLen k : ℝ) =
      8 * (L : ℝ) / (blockLen k : ℝ) := by ring
  linarith

private theorem birkhoffAverage_cylInd_eq (L : ℕ) (u : Fin L → Bool) (x : Subshift) (N : ℕ) :
    birkhoffAverage ℝ shiftMap (fun y => cylInd L u y) N x =
      (wordCount L u x.1 0 N : ℝ) / (N : ℝ) := by
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul, wordCount, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hiff : (∀ i : Fin L, (shiftMap^[j] x).1 i.1 = u i) ↔
      (∀ i : Fin L, x.1 (0 + j + i.1) = u i) :=
    forall_congr' fun i => by rw [shiftMap_iterate_val, rawShift_iterate_apply, zero_add]
  change (if ∀ i : Fin L, (shiftMap^[j] x).1 i.1 = u i then (1 : ℝ) else 0) = _
  by_cases hc : ∀ i : Fin L, (shiftMap^[j] x).1 i.1 = u i
  · rw [if_pos hc, if_pos (hiff.mp hc)]; simp
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]; simp

/-- The chameleon basepoint `omegaPoint` is Birkhoff generic for `mu = (1 / 2) muA + (1 / 2)
  muB`. -/
theorem omegaPoint_mem_genericPoints_mu : omegaPoint ∈ genericPoints shiftMap mu := by
  have _ : IsProbabilityMeasure mu := convexMix_invariant_and_oneObs.2.2.1.1
  refine mem_genericPoints_of_cylInd fun L u => ?_
  rw [mu_integral_cylInd, Metric.tendsto_atTop]
  intro ε hε
  have herr_tend : Tendsto
      (fun k : ℕ => 5 / (multParam k : ℝ) + 12 * (L : ℝ) / (blockLen k : ℝ)) atTop (𝓝 0) := by
    have hmp : StrictMono multParam := strictMono_nat_of_lt_succ fun k =>
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self (k + 2))
    have h1 : Tendsto (fun k : ℕ => 5 / (multParam k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hmp.tendsto_atTop)
    have h2 : Tendsto (fun k : ℕ => 12 * (L : ℝ) / (blockLen k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp blockLen_strictMono.tendsto_atTop)
    simpa using h1.add h2
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp herr_tend ε hε
  set K := max K₀ (L + 1)
  refine ⟨blockLen (K + 2), fun N hN => ?_⟩
  have hexk : ∃ k : ℕ, K ≤ k ∧ blockLen (k + 2) ≤ N ∧ N < blockLen (k + 3) := by
    have hbig : ∃ m : ℕ, N < blockLen (K + 2 + m) :=
      ⟨N, lt_of_lt_of_le (lt_blockLen N) (blockLen_mono (by omega))⟩
    let m := Nat.find hbig
    have hm_spec : N < blockLen (K + 2 + m) := Nat.find_spec hbig
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, Nat.add_zero] at hm_spec; omega
    have hm_prev : blockLen (K + 2 + (m - 1)) ≤ N :=
      le_of_not_gt (Nat.find_min hbig (by omega))
    refine ⟨K + (m - 1), Nat.le_add_right _ _, ?_, ?_⟩
    · rwa [show K + (m - 1) + 2 = K + 2 + (m - 1) by omega]
    · rwa [show K + (m - 1) + 3 = K + 2 + m by omega]
  obtain ⟨k, hKk, hNlo, hNhi⟩ := hexk
  have hk1 : k ≥ K₀ := le_trans (le_max_left _ _) hKk
  have hLk : L ≤ blockLen k :=
    le_trans (by omega : L ≤ k) (lt_blockLen k).le
  set p1 := blockLen (k + 1)
  set p2 := blockLen (k + 2)
  have hLk1 : L ≤ p1 := le_trans hLk (blockLen_mono (Nat.le_succ k))
  have hLk2 : L ≤ p2 := le_trans hLk1 (blockLen_mono (Nat.le_succ (k + 1)))
  set rem := N - p2
  set q := rem / (2 * p1)
  set ρ := rem % (2 * p1)
  have hNdecomp : N = p2 + 2 * q * p1 + ρ := by
    have hdiv : 2 * p1 * q + ρ = rem := Nat.div_add_mod rem (2 * p1)
    have : 2 * q * p1 = 2 * p1 * q := by ring
    omega
  have hρ_lt : ρ < 2 * p1 := Nat.mod_lt rem (Nat.mul_pos (by norm_num) (blockLen_pos (k + 1)))
  have hNpos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (blockLen_pos (k + 2)) hNlo)
  have hslot_pair : ∀ r < 2 * q,
      ∀ j < p1, omegaStar (p2 + r * p1 + j) =
        blockSym (k + 1) (if r % 2 = 0 then BlockTag.A else BlockTag.B) j := by
    intro r hr j hj
    have hpos_lt : p2 + r * p1 + j < blockLen (k + 3) := by
      have : r + 1 ≤ 2 * q := hr
      have h1 : r * p1 + j < (r + 1) * p1 := by
        calc r * p1 + j < r * p1 + p1 := Nat.add_lt_add_left hj _
          _ = (r + 1) * p1 := by ring
      have h2 : (r + 1) * p1 ≤ 2 * q * p1 := Nat.mul_le_mul_right p1 this
      omega
    rw [omegaStar_eq_blockSym hpos_lt]
    set M1 := multParam (k + 1)
    set s1 := r / (2 * M1)
    set s0 := r % (2 * M1)
    have hr_eq : r = s1 * (2 * M1) + s0 := by rw [mul_comm s1, Nat.div_add_mod]
    have hs0_lt : s0 < 2 * M1 := Nat.mod_lt r (two_multParam_pos (k + 1))
    have hsub_lt : s0 * p1 + j < p2 := by
      calc s0 * p1 + j < (s0 + 1) * p1 := by
            calc s0 * p1 + j < s0 * p1 + p1 := Nat.add_lt_add_left hj _
              _ = (s0 + 1) * p1 := by ring
        _ ≤ (2 * M1) * p1 := Nat.mul_le_mul_right p1 hs0_lt
        _ = p2 := rfl
    have hidx : p2 + r * p1 + j = (s1 + 1) * p2 + (s0 * p1 + j) := by
      have hp2_def : p2 = 2 * M1 * p1 := rfl
      rw [hr_eq, hp2_def]; ring
    rw [hidx, blockSym_slot (k + 2) BlockTag.C (s1 + 1) hsub_lt]
    simp only [childTag, Nat.succ_ne_zero, ↓reduceIte]
    rw [blockSym_slot (k + 1) BlockTag.D s0 hj]
    have hpar : s0 % 2 = r % 2 := by
      rw [hr_eq, show s1 * (2 * M1) + s0 = s0 + 2 * (s1 * M1) by ring, Nat.add_mul_mod_self_left]
    simp [childTag, hpar]
  have hwc_split : wordCount L u omegaStar 0 N =
      wordCount L u omegaStar 0 p2 + wordCount L u omegaStar p2 (2 * q * p1) +
      wordCount L u omegaStar (p2 + 2 * q * p1) ρ := by
    conv_lhs => rw [hNdecomp]
    rw [Nat.add_assoc p2, wordCount_add, wordCount_add, zero_add, ← Nat.add_assoc]
  have hC_part : |(wordCount L u omegaStar 0 p2 : ℝ) - (p2 : ℝ) * symFreq L u| ≤
      (p2 : ℝ) * (3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ)) + (L : ℝ) := by
    have hsp : wordCount L u omegaStar 0 p2 =
        wordCount L u omegaStar 0 (p2 - L) + wordCount L u omegaStar (p2 - L) L := by
      have h0 := wordCount_add L u omegaStar 0 (p2 - L) L
      rwa [Nat.sub_add_cancel hLk2, zero_add] at h0
    have hmain : wordCount L u omegaStar 0 (p2 - L) =
        wordCount L u (blockSym (k + 2) BlockTag.C) 0 (p2 - L) :=
      wordCount_congr L u fun j hj => omegaStar_eq_blockSym (by omega)
    have hbf := blockFreq_C_approx L u hLk
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := Nat.cast_pos.mpr (blockLen_pos (k + 2))
    have hbf' : |(wordCount L u (blockSym (k + 2) BlockTag.C) 0 (p2 - L) : ℝ) -
        (p2 : ℝ) * symFreq L u| ≤
        (p2 : ℝ) * (3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hbf hp2pos.le
      have hrw : (p2 : ℝ) * |blockFreq L u (k + 2) BlockTag.C - symFreq L u| =
          |(wordCount L u (blockSym (k + 2) BlockTag.C) 0 (p2 - L) : ℝ) -
            (p2 : ℝ) * symFreq L u| := by
        have h1 : (p2 : ℝ) * |blockFreq L u (k + 2) BlockTag.C - symFreq L u| =
            |(p2 : ℝ) * (blockFreq L u (k + 2) BlockTag.C - symFreq L u)| := by
          rw [abs_mul, abs_of_pos hp2pos]
        rw [h1, blockFreq, mul_sub]
        have hne : (p2 : ℝ) ≠ 0 := hp2pos.ne'
        change |(p2 : ℝ) * ((wordCount L u (blockSym (k + 2) BlockTag.C) 0 (p2 - L) : ℝ) /
            (p2 : ℝ)) - (p2 : ℝ) * symFreq L u| = _
        rw [mul_div_cancel₀ _ hne]
      linarith
    have htl : (wordCount L u omegaStar (p2 - L) L : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast wordCount_le L u omegaStar (p2 - L) L
    have htl0 : (0 : ℝ) ≤ (wordCount L u omegaStar (p2 - L) L : ℝ) := Nat.cast_nonneg _
    rw [hsp, hmain, Nat.cast_add]
    have htri := abs_add_le
      ((wordCount L u (blockSym (k + 2) BlockTag.C) 0 (p2 - L) : ℝ) - (p2 : ℝ) * symFreq L u)
      (wordCount L u omegaStar (p2 - L) L : ℝ)
    rw [abs_of_nonneg htl0] at htri
    have hrearr : (wordCount L u (blockSym (k + 2) BlockTag.C) 0 (p2 - L) : ℝ) +
        (wordCount L u omegaStar (p2 - L) L : ℝ) - (p2 : ℝ) * symFreq L u =
        ((wordCount L u (blockSym (k + 2) BlockTag.C) 0 (p2 - L) : ℝ) -
          (p2 : ℝ) * symFreq L u) + (wordCount L u omegaStar (p2 - L) L : ℝ) := by ring
    rw [hrearr]; linarith
  have hAB_part : |(wordCount L u omegaStar p2 (2 * q * p1) : ℝ) -
      (2 * (q : ℝ) * (p1 : ℝ)) * symFreq L u| ≤
      (2 * (q : ℝ) * (p1 : ℝ)) * (3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ)) := by
    have htile := wordCount_tiled_approx L u omegaStar p2 p1 (2 * q) hLk1
    have hslot_eq : ∀ r ∈ range (2 * q),
        wordCount L u omegaStar (p2 + r * p1) (p1 - L) =
          wordCount L u (blockSym (k + 1) (if r % 2 = 0 then BlockTag.A else BlockTag.B))
            0 (p1 - L) := fun r hr =>
      wordCount_congr L u fun j hj => by
        rw [zero_add]
        exact hslot_pair r (mem_range.mp hr) j (by omega)
    have hsum_pair : ∑ r ∈ range (2 * q),
        (wordCount L u omegaStar (p2 + r * p1) (p1 - L) : ℝ) =
        (q : ℝ) * (p1 : ℝ) *
          (blockFreq L u (k + 1) BlockTag.A + blockFreq L u (k + 1) BlockTag.B) := by
      rw [sum_congr rfl fun r hr => by rw [hslot_eq r hr]]
      have hp1ne : (p1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos (k + 1)).ne'
      have hind : ∀ m : ℕ, ∑ r ∈ range (2 * m),
          (wordCount L u (blockSym (k + 1) (if r % 2 = 0 then BlockTag.A else BlockTag.B))
            0 (p1 - L) : ℝ) =
          (m : ℝ) * ((wordCount L u (blockSym (k + 1) BlockTag.A) 0 (p1 - L) : ℝ) +
            (wordCount L u (blockSym (k + 1) BlockTag.B) 0 (p1 - L) : ℝ)) := by
        intro m
        induction m with
        | zero => simp
        | succ s ihs =>
          rw [show 2 * (s + 1) = 2 * s + 2 by ring, sum_range_succ, sum_range_succ, ihs,
            Nat.cast_succ]
          simp only [show (2 * s) % 2 = 0 by omega, ↓reduceIte,
            show (2 * s + 1) % 2 = 1 by omega, one_ne_zero]
          ring
      rw [hind q, blockFreq, blockFreq]
      change _ = (q : ℝ) * (p1 : ℝ) *
        ((wordCount L u (blockSym (k + 1) BlockTag.A) 0 (p1 - L) : ℝ) / (p1 : ℝ) +
         (wordCount L u (blockSym (k + 1) BlockTag.B) 0 (p1 - L) : ℝ) / (p1 : ℝ))
      field_simp
    rw [hsum_pair] at htile
    have hA1 := (limitFreq_AB L u (Or.inl rfl)).2 (k + 1) hLk1
    have hB1 := (limitFreq_AB L u (Or.inr rfl)).2 (k + 1) hLk1
    have hM_le : 2 / (multParam (k + 1) : ℝ) ≤ 2 / (multParam k : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (multParam_pos k))
        (Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ (k + 2))))
    have hp_le : (L : ℝ) / (p1 : ℝ) ≤ (L : ℝ) / (blockLen k : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg L) (Nat.cast_pos.mpr (blockLen_pos k))
        (Nat.cast_le.mpr (blockLen_mono (Nat.le_succ k)))
    have havg : |(q : ℝ) * (p1 : ℝ) *
        (blockFreq L u (k + 1) BlockTag.A + blockFreq L u (k + 1) BlockTag.B) -
        (2 * (q : ℝ) * (p1 : ℝ)) * symFreq L u| ≤
        (2 * (q : ℝ) * (p1 : ℝ)) * (2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ)) := by
      unfold symFreq
      have hre : (q : ℝ) * (p1 : ℝ) *
          (blockFreq L u (k + 1) BlockTag.A + blockFreq L u (k + 1) BlockTag.B) -
          (2 * (q : ℝ) * (p1 : ℝ)) *
            ((limitFreq L u BlockTag.A + limitFreq L u BlockTag.B) / 2) =
          (2 * (q : ℝ) * (p1 : ℝ)) *
            (((blockFreq L u (k + 1) BlockTag.A - limitFreq L u BlockTag.A) +
              (blockFreq L u (k + 1) BlockTag.B - limitFreq L u BlockTag.B)) / 2) := by ring
      rw [hre, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ) * (p1 : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      have htri := abs_add_le (blockFreq L u (k + 1) BlockTag.A - limitFreq L u BlockTag.A)
        (blockFreq L u (k + 1) BlockTag.B - limitFreq L u BlockTag.B)
      have hcm : 2 * (1 / (multParam k : ℝ)) = 2 / (multParam k : ℝ) := by ring
      have hcp : 4 * ((L : ℝ) / (blockLen k : ℝ)) = 4 * (L : ℝ) / (blockLen k : ℝ) := by ring
      have hcp2 : 4 * (L : ℝ) / (blockLen (k + 1) : ℝ) =
          4 * ((L : ℝ) / (blockLen (k + 1) : ℝ)) := by ring
      have hcm2 : 2 / (multParam (k + 1) : ℝ) = 2 * (1 / (multParam (k + 1) : ℝ)) := by ring
      linarith
    have hseam : ((2 * q : ℕ) : ℝ) * (L : ℝ) ≤
        (2 * (q : ℝ) * (p1 : ℝ)) * (4 * (L : ℝ) / (blockLen k : ℝ)) := by
      have h1 : ((2 * q : ℕ) : ℝ) * (L : ℝ) = (2 * (q : ℝ) * (p1 : ℝ)) * ((L : ℝ) / (p1 : ℝ)) := by
        have hp1ne : (p1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos (k + 1)).ne'
        rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hL0 : 0 ≤ (L : ℝ) / (blockLen k : ℝ) := by positivity
      have hcp : 4 * (L : ℝ) / (blockLen k : ℝ) = 4 * ((L : ℝ) / (blockLen k : ℝ)) := by ring
      linarith
    have htri := abs_sub_le (wordCount L u omegaStar p2 (2 * q * p1) : ℝ)
      ((q : ℝ) * (p1 : ℝ) *
        (blockFreq L u (k + 1) BlockTag.A + blockFreq L u (k + 1) BlockTag.B))
      ((2 * (q : ℝ) * (p1 : ℝ)) * symFreq L u)
    have hadd : (2 * (q : ℝ) * (p1 : ℝ)) * (4 * (L : ℝ) / (blockLen k : ℝ)) +
        (2 * (q : ℝ) * (p1 : ℝ)) * (2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ)) ≤
        (2 * (q : ℝ) * (p1 : ℝ)) * (3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ)) := by
      have h0 : (0 : ℝ) ≤ 1 / (multParam k : ℝ) := by positivity
      have hle : 4 * (L : ℝ) / (blockLen k : ℝ) +
          (2 / (multParam k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ)) ≤
          3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ) := by
        have h1 : 2 / (multParam k : ℝ) + 1 / (multParam k : ℝ) =
            3 / (multParam k : ℝ) := by ring
        have h2 : 4 * (L : ℝ) / (blockLen k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ) =
            8 * (L : ℝ) / (blockLen k : ℝ) := by ring
        linarith
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  have hsym_bdd : 0 ≤ symFreq L u ∧ symFreq L u ≤ 1 := by
    have hbA : 0 ≤ limitFreq L u BlockTag.A ∧ limitFreq L u BlockTag.A ≤ 1 :=
      ⟨ge_of_tendsto (limitFreq_AB L u (Or.inl rfl)).1
        (Eventually.of_forall fun m => (blockFreq_in_Icc L u m BlockTag.A).1),
       le_of_tendsto (limitFreq_AB L u (Or.inl rfl)).1
        (Eventually.of_forall fun m => (blockFreq_in_Icc L u m BlockTag.A).2)⟩
    have hbB : 0 ≤ limitFreq L u BlockTag.B ∧ limitFreq L u BlockTag.B ≤ 1 :=
      ⟨ge_of_tendsto (limitFreq_AB L u (Or.inr rfl)).1
        (Eventually.of_forall fun m => (blockFreq_in_Icc L u m BlockTag.B).1),
       le_of_tendsto (limitFreq_AB L u (Or.inr rfl)).1
        (Eventually.of_forall fun m => (blockFreq_in_Icc L u m BlockTag.B).2)⟩
    unfold symFreq; constructor <;> linarith
  have htail_part : |(wordCount L u omegaStar (p2 + 2 * q * p1) ρ : ℝ) -
      (ρ : ℝ) * symFreq L u| ≤ 2 * (p1 : ℝ) := by
    have hwle : (wordCount L u omegaStar (p2 + 2 * q * p1) ρ : ℝ) ≤ (ρ : ℝ) := by
      exact_mod_cast wordCount_le L u omegaStar _ ρ
    have hw0 : (0 : ℝ) ≤ (wordCount L u omegaStar (p2 + 2 * q * p1) ρ : ℝ) := Nat.cast_nonneg _
    have hρr : (ρ : ℝ) ≤ 2 * (p1 : ℝ) := by exact_mod_cast hρ_lt.le
    have hsle : (ρ : ℝ) * symFreq L u ≤ (ρ : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg ρ) hsym_bdd.2
    have hs0 : (0 : ℝ) ≤ (ρ : ℝ) * symFreq L u := mul_nonneg (Nat.cast_nonneg ρ) hsym_bdd.1
    rw [abs_le]; constructor <;> linarith
  rw [Real.dist_eq, birkhoffAverage_cylInd_eq]
  change |(wordCount L u omegaStar 0 N : ℝ) / (N : ℝ) - symFreq L u| < ε
  have hNr_eq : (N : ℝ) = (p2 : ℝ) + (2 * (q : ℝ) * (p1 : ℝ)) + (ρ : ℝ) := by
    conv_lhs => rw [hNdecomp]
    simp [mul_assoc]
  have hnum : |(wordCount L u omegaStar 0 N : ℝ) - (N : ℝ) * symFreq L u| ≤
      (N : ℝ) * (3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ)) +
        (L : ℝ) + 2 * (p1 : ℝ) := by
    rw [hwc_split, Nat.cast_add, Nat.cast_add, hNr_eq]
    set e := 3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ)
    have he0 : 0 ≤ e := by positivity
    have hρe : 0 ≤ (ρ : ℝ) * e := mul_nonneg (Nat.cast_nonneg ρ) he0
    set d1 := (wordCount L u omegaStar 0 p2 : ℝ) - (p2 : ℝ) * symFreq L u
    set d2 := (wordCount L u omegaStar p2 (2 * q * p1) : ℝ) - (2 * (q : ℝ) * (p1 : ℝ)) * symFreq L u
    set d3 := (wordCount L u omegaStar (p2 + 2 * q * p1) ρ : ℝ) - (ρ : ℝ) * symFreq L u
    have hre : (wordCount L u omegaStar 0 p2 : ℝ) +
        (wordCount L u omegaStar p2 (2 * q * p1) : ℝ) +
        (wordCount L u omegaStar (p2 + 2 * q * p1) ρ : ℝ) -
        ((p2 : ℝ) + 2 * (q : ℝ) * (p1 : ℝ) + (ρ : ℝ)) * symFreq L u = d1 + d2 + d3 := by ring
    rw [hre]
    have ht1 := abs_add_le (d1 + d2) d3
    have ht2 := abs_add_le d1 d2
    linarith
  have hdiv_eq : (wordCount L u omegaStar 0 N : ℝ) / (N : ℝ) - symFreq L u =
      ((wordCount L u omegaStar 0 N : ℝ) - (N : ℝ) * symFreq L u) / (N : ℝ) := by
    field_simp
  have hL_div : (L : ℝ) / (N : ℝ) ≤ 4 * (L : ℝ) / (blockLen k : ℝ) := by
    have h1 : (L : ℝ) / (N : ℝ) ≤ (L : ℝ) / (blockLen k : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg L) (Nat.cast_pos.mpr (blockLen_pos k))
        (Nat.cast_le.mpr (le_trans (blockLen_mono (by omega)) hNlo))
    have h0 : 0 ≤ (L : ℝ) / (blockLen k : ℝ) := by positivity
    have hcp : 4 * (L : ℝ) / (blockLen k : ℝ) = 4 * ((L : ℝ) / (blockLen k : ℝ)) := by ring
    linarith
  have hp1_div : 2 * (p1 : ℝ) / (N : ℝ) ≤ 2 / (multParam k : ℝ) := by
    have hp2_le : (2 * (multParam (k + 1) : ℝ) * (p1 : ℝ)) ≤ (N : ℝ) := by
      have : blockLen (k + 2) ≤ N := hNlo
      have hcast : (blockLen (k + 2) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr this
      simpa [blockLen, p1, mul_assoc] using hcast
    have hm1p : (0 : ℝ) < (multParam (k + 1) : ℝ) := Nat.cast_pos.mpr (multParam_pos (k + 1))
    have hp1p : (0 : ℝ) < (p1 : ℝ) := Nat.cast_pos.mpr (blockLen_pos (k + 1))
    have h1 : 2 * (p1 : ℝ) / (N : ℝ) ≤
        2 * (p1 : ℝ) / (2 * (multParam (k + 1) : ℝ) * (p1 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hp2_le
    have h2 : 2 * (p1 : ℝ) / (2 * (multParam (k + 1) : ℝ) * (p1 : ℝ)) =
        1 / (multParam (k + 1) : ℝ) := by
      have hp1ne : (p1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos (k + 1)).ne'
      have hmne : (multParam (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multParam_pos (k + 1)).ne'
      field_simp
    have h3 : 1 / (multParam (k + 1) : ℝ) ≤ 2 / (multParam k : ℝ) := by
      have hle : 1 / (multParam (k + 1) : ℝ) ≤ 1 / (multParam k : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (multParam_pos k))
          (Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ (k + 2))))
      have h0 : 0 ≤ 1 / (multParam k : ℝ) := by positivity
      have hcm : 2 / (multParam k : ℝ) = 2 * (1 / (multParam k : ℝ)) := by ring
      linarith
    linarith
  have hKlt : 5 / (multParam k : ℝ) + 12 * (L : ℝ) / (blockLen k : ℝ) < ε := by
    have h0 := hK₀ k hk1
    have hnn : 0 ≤ 5 / (multParam k : ℝ) + 12 * (L : ℝ) / (blockLen k : ℝ) := by positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
  rw [hdiv_eq, abs_div, abs_of_pos hNpos]
  have hstep := div_le_div_of_nonneg_right hnum hNpos.le
  have hsplit_div : ((N : ℝ) * (3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ)) +
      (L : ℝ) + 2 * (p1 : ℝ)) / (N : ℝ) =
      (3 / (multParam k : ℝ) + 8 * (L : ℝ) / (blockLen k : ℝ)) +
      (L : ℝ) / (N : ℝ) + 2 * (p1 : ℝ) / (N : ℝ) := by
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp
  rw [hsplit_div] at hstep
  have hcm : 3 / (multParam k : ℝ) + 2 / (multParam k : ℝ) = 5 / (multParam k : ℝ) := by ring
  have hcp : 8 * (L : ℝ) / (blockLen k : ℝ) + 4 * (L : ℝ) / (blockLen k : ℝ) =
      12 * (L : ℝ) / (blockLen k : ℝ) := by ring
  linarith

end MeasureProperties

section GrandOrbitAndMain

open Filter Finset MeasureTheory Topology

private def validAdj : BlockTag → BlockTag → Prop
  | BlockTag.A, BlockTag.D => False
  | BlockTag.B, BlockTag.D => False
  | BlockTag.C, BlockTag.C => False
  | BlockTag.D, BlockTag.C => False
  | _, _ => True

private theorem childTag_first (t : BlockTag) (k : ℕ) :
    childTag t k 0 =
      match t with
      | BlockTag.A => BlockTag.A
      | BlockTag.B => BlockTag.B
      | BlockTag.C => BlockTag.C
      | BlockTag.D => BlockTag.A := by
  cases t <;> simp [childTag, multParam_pos k]

private theorem childTag_last (t : BlockTag) (k : ℕ) :
    childTag t k (2 * multParam k - 1) =
      match t with
      | BlockTag.A => BlockTag.A
      | BlockTag.B => BlockTag.B
      | BlockTag.C => BlockTag.D
      | BlockTag.D => BlockTag.B := by
  have hm := multParam_ge k
  cases t
  · exact childTag_A_last k
  · exact childTag_B_last k
  · simp [childTag, show 2 * multParam k - 1 ≠ 0 by omega]
  · simp [childTag, show (2 * multParam k - 1) % 2 = 1 by omega]

private theorem validAdj_interior (p : BlockTag) (k j : ℕ) (_ : j + 1 < 2 * multParam k) :
    validAdj (childTag p k j) (childTag p k (j + 1)) := by
  have hm := multParam_ge k
  cases p with
  | A =>
    by_cases h1 : j < multParam k
    · rw [childTag, if_pos h1]
      by_cases h2 : j + 1 < multParam k
      · rw [childTag, if_pos h2]; trivial
      · have heq : j + 1 = multParam k := by omega
        rw [heq, childTag_A_mid]; trivial
    · by_cases h2 : j = multParam k
      · rw [h2, childTag_A_mid, childTag_A_mid_succ]; trivial
      · by_cases h3 : j = multParam k + 1
        · rw [h3, childTag_A_mid_succ, childTag, if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]; trivial
        · rw [childTag, if_neg h1, if_neg h2, if_neg h3, childTag, if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]; trivial
  | B =>
    by_cases h1 : j < multParam k
    · rw [childTag, if_pos h1]
      by_cases h2 : j + 1 < multParam k
      · rw [childTag, if_pos h2]; trivial
      · have heq : j + 1 = multParam k := by omega
        rw [heq, childTag_B_mid]; trivial
    · by_cases h2 : j = multParam k
      · rw [h2, childTag_B_mid, childTag_B_mid_succ]; trivial
      · by_cases h3 : j = multParam k + 1
        · rw [h3, childTag_B_mid_succ, childTag, if_neg (by omega), if_neg (by omega),
            if_neg (by omega)]; trivial
        · rw [childTag, if_neg h1, if_neg h2, if_neg h3, childTag, if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]; trivial
  | C =>
    by_cases h0 : j = 0
    · simp [childTag, h0, validAdj]
    · simp [childTag, h0, validAdj]
  | D =>
    by_cases he : j % 2 = 0
    · simp [childTag, he, show (j + 1) % 2 = 1 by omega, validAdj]
    · simp [childTag, he, show (j + 1) % 2 = 0 by omega, validAdj]

private theorem validAdj_omegaTile (k q : ℕ) :
    validAdj (omegaTile k q) (omegaTile k (q + 1)) := by
  have step : ∀ m r : ℕ, validAdj (omegaTile (m + 1) r) (omegaTile (m + 1) (r + 1)) →
      ∀ s : ℕ, s / (2 * multParam m) = r → validAdj (omegaTile m s) (omegaTile m (s + 1)) := by
    intro m r hpar s hs
    set Q := 2 * multParam m
    have hQ : 0 < Q := two_multParam_pos m
    set j := s % Q
    have hj : j < Q := Nat.mod_lt s hQ
    rw [omegaTile_parent m s, omegaTile_parent m (s + 1), hs]
    by_cases hlast : j + 1 < Q
    · have hdiv : (s + 1) / Q = r := by
        have hd : Q * r + j = s := by rw [← hs]; exact Nat.div_add_mod s Q
        have : s + 1 = r * Q + (j + 1) := by rw [mul_comm r Q]; omega
        rw [this, mul_comm, Nat.mul_add_div hQ, Nat.div_eq_of_lt hlast, add_zero]
      have hmod : (s + 1) % Q = j + 1 := by
        have hd : Q * r + j = s := by rw [← hs]; exact Nat.div_add_mod s Q
        have : s + 1 = r * Q + (j + 1) := by rw [mul_comm r Q]; omega
        rw [this, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
      rw [hdiv, hmod]
      exact validAdj_interior (omegaTile (m + 1) r) m j hlast
    · have hjeq : j = Q - 1 := by omega
      have hdiv : (s + 1) / Q = r + 1 := by
        have hd : Q * r + j = s := by rw [← hs]; exact Nat.div_add_mod s Q
        have : s + 1 = (r + 1) * Q := by
          calc s + 1 = Q * r + (j + 1) := by omega
            _ = Q * r + Q := by rw [show j + 1 = Q by omega]
            _ = (r + 1) * Q := by ring
        rw [this, Nat.mul_div_cancel _ hQ]
      have hmod : (s + 1) % Q = 0 := by
        have hd : Q * r + j = s := by rw [← hs]; exact Nat.div_add_mod s Q
        have : s + 1 = (r + 1) * Q := by
          calc s + 1 = Q * r + (j + 1) := by omega
            _ = Q * r + Q := by rw [show j + 1 = Q by omega]
            _ = (r + 1) * Q := by ring
        rw [this, Nat.mul_mod_left]
      change s % Q = Q - 1 at hjeq
      rw [hjeq, hdiv, hmod, childTag_last, childTag_first]
      cases h1 : omegaTile (m + 1) r <;> cases h2 : omegaTile (m + 1) (r + 1) <;>
        simp_all [validAdj]
  have top : ∀ d : ℕ, ∀ m r : ℕ, r + 2 ≤ 2 * multParam m →
      validAdj (omegaTile m r) (omegaTile m (r + 1)) := by
    intro _ m r hr
    have hC0 : ∀ d : ℕ, subTile 0 BlockTag.C d 0 = BlockTag.C := by
      intro d; induction d with
      | zero => rfl
      | succ _ _ => simp only [subTile]
    have h0 : omegaTile (m + 1) 0 = BlockTag.C := hC0 (m + 2)
    have hd0 : r / (2 * multParam m) = 0 := Nat.div_eq_of_lt (by omega)
    have hd1 : (r + 1) / (2 * multParam m) = 0 := Nat.div_eq_of_lt (by omega)
    have hm0 : r % (2 * multParam m) = r := Nat.mod_eq_of_lt (by omega)
    have hm1 : (r + 1) % (2 * multParam m) = r + 1 := Nat.mod_eq_of_lt (by omega)
    rw [omegaTile_parent m r, omegaTile_parent m (r + 1), hd0, hd1, hm0, hm1, h0]
    exact validAdj_interior BlockTag.C m r (by omega)
  have descend : ∀ n k q : ℕ, q ≤ n → validAdj (omegaTile k q) (omegaTile k (q + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k q hqn
      by_cases hsmall : q + 2 ≤ 2 * multParam k
      · exact top 0 k q hsmall
      · have hm := multParam_ge k
        have hlt : q / (2 * multParam k) < n := by
          have : q / (2 * multParam k) < q :=
            Nat.div_lt_self (by omega) (by omega)
          omega
        exact step k (q / (2 * multParam k))
          (ih _ hlt (k + 1) _ le_rfl) q rfl
  exact descend q k q le_rfl

private structure Alignment (x : Subshift) where
  r : ℕ → ℕ
  t0 : ℕ → BlockTag
  t1 : ℕ → BlockTag
  t2 : ℕ → BlockTag
  r_lt : ∀ k, r k < blockLen k
  r_mod : ∀ k, r (k + 1) % blockLen k = r k
  t0_parent : ∀ k, t0 k = childTag (t0 (k + 1)) k (r (k + 1) / blockLen k)
  t1_parent : ∀ k, t1 k =
    if r (k + 1) / blockLen k + 1 < 2 * multParam k then
      childTag (t0 (k + 1)) k (r (k + 1) / blockLen k + 1)
    else childTag (t1 (k + 1)) k 0
  t2_interior : ∀ k, r (k + 1) / blockLen k + 2 < 2 * multParam k →
    t2 k = childTag (t0 (k + 1)) k (r (k + 1) / blockLen k + 2)
  adj01 : ∀ k, validAdj (t0 k) (t1 k)
  adj12 : ∀ k, validAdj (t1 k) (t2 k)
  seg0 : ∀ k i, i < blockLen k - r k → x.1 i = blockSym k (t0 k) (r k + i)
  seg1 : ∀ k i, i < blockLen k → x.1 (blockLen k - r k + i) = blockSym k (t1 k) i
  seg2 : ∀ k i, i < blockLen k → x.1 (blockLen k - r k + blockLen k + i) = blockSym k (t2 k) i

private def tagEquivFin4 : BlockTag ≃ Fin 4 where
  toFun
    | BlockTag.A => 0
    | BlockTag.B => 1
    | BlockTag.C => 2
    | BlockTag.D => 3
  invFun
    | ⟨0, _⟩ => BlockTag.A
    | ⟨1, _⟩ => BlockTag.B
    | ⟨2, _⟩ => BlockTag.C
    | ⟨_ + 3, _⟩ => BlockTag.D
  left_inv t := by cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem exists_alignment (x : Subshift) : Nonempty (Alignment x) := by
  have _ : Finite BlockTag := Finite.of_equiv (Fin 4) tagEquivFin4.symm
  choose npos hnpos using fun M : ℕ => (mem_subshiftSet_iff x.1).mp x.2 (4 * blockLen M)
  let code : ∀ k : ℕ, ℕ → Fin (blockLen k) × BlockTag × BlockTag × BlockTag := fun k M =>
    (⟨npos M % blockLen k, Nat.mod_lt _ (blockLen_pos k)⟩,
     omegaTile k (npos M / blockLen k),
     omegaTile k (npos M / blockLen k + 1),
     omegaTile k (npos M / blockLen k + 2))
  have fiber : ∀ (k : ℕ) (S : Set ℕ), S.Infinite →
      ∃ S' : Set ℕ, S' ⊆ S ∧ S'.Infinite ∧
        ∃ c : Fin (blockLen k) × BlockTag × BlockTag × BlockTag, ∀ M ∈ S', code k M = c := by
    intro k S hS
    let _ : Fintype BlockTag :=
      ⟨⟨Multiset.ofList [BlockTag.A, BlockTag.B, BlockTag.C, BlockTag.D], by simp⟩,
        fun t => by cases t <;> simp⟩
    have ⟨c, hc⟩ : ∃ c, (S ∩ code k ⁻¹' {c}).Infinite := by
      by_contra hall
      have hfin : ∀ c, (S ∩ code k ⁻¹' {c}).Finite := fun c =>
        Set.not_infinite.mp fun hi => hall ⟨c, hi⟩
      have hcov : S ⊆ ⋃ c, (S ∩ code k ⁻¹' {c}) := fun M hM =>
        Set.mem_iUnion.mpr ⟨code k M, hM, rfl⟩
      exact hS ((Set.finite_iUnion hfin).subset hcov)
    exact ⟨S ∩ code k ⁻¹' {c}, Set.inter_subset_left, hc, c, fun _ hM => hM.2⟩
  choose nextS hsub hinf hval using fiber
  let sets : ℕ → {S : Set ℕ // S.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun k cur => ⟨nextS k cur.1 cur.2, hinf k cur.1 cur.2⟩
  have hsets_sub : ∀ a b : ℕ, a ≤ b → (sets b).1 ⊆ (sets a).1 := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact (hsub m (sets m).1 (sets m).2).trans ih
  choose val hval_eq using fun k => hval k (sets k).1 (sets k).2
  have hpick : ∀ k : ℕ, ∃ M ∈ (sets (k + 2)).1, k + 1 ≤ M := fun k => by
    obtain ⟨M, hMS, hMk⟩ := ((sets (k + 2)).2.sdiff (Set.finite_lt_nat (k + 1))).nonempty
    exact ⟨M, hMS, le_of_not_gt hMk⟩
  refine ⟨{
    r := fun k => (val k).1.1
    t0 := fun k => (val k).2.1
    t1 := fun k => (val k).2.2.1
    t2 := fun k => (val k).2.2.2
    r_lt := fun k => (val k).1.2
    r_mod := fun k => by
      obtain ⟨M, hM, _⟩ := hpick k
      have hk := congrArg (fun z => z.1.1) (hval_eq k M (hsets_sub (k + 1) (k + 2) (by omega) hM))
      have hk1 := congrArg (fun z => z.1.1) (hval_eq (k + 1) M hM)
      dsimp only [code] at hk hk1
      rw [← hk, ← hk1]
      exact Nat.mod_mod_of_dvd (npos M) (blockLen_dvd (Nat.le_succ k))
    t0_parent := fun k => by
      obtain ⟨M, hM, _⟩ := hpick k
      have hk := hval_eq k M (hsets_sub (k + 1) (k + 2) (by omega) hM)
      have hk1 := hval_eq (k + 1) M hM
      have h0 : (val k).2.1 = omegaTile k (npos M / blockLen k) := (congrArg (·.2.1) hk).symm
      have h1 : (val (k + 1)).2.1 = omegaTile (k + 1) (npos M / blockLen (k + 1)) :=
        (congrArg (·.2.1) hk1).symm
      have hr1 : (val (k + 1)).1.1 = npos M % blockLen (k + 1) := (congrArg (·.1.1) hk1).symm
      set q := npos M / blockLen k
      have hq_div : q / (2 * multParam k) = npos M / blockLen (k + 1) := by
        change npos M / blockLen k / (2 * multParam k) =
          npos M / (2 * multParam k * blockLen k)
        rw [Nat.div_div_eq_div_mul, mul_comm]
      have hq_mod : q % (2 * multParam k) = (npos M % blockLen (k + 1)) / blockLen k := by
        have hp := blockLen_pos k
        set Q := 2 * multParam k
        have hdecomp : npos M = (npos M / (Q * blockLen k)) * (Q * blockLen k) +
            npos M % (Q * blockLen k) := by rw [mul_comm, Nat.div_add_mod]
        have hdiv2 : npos M / blockLen k =
            (npos M / (Q * blockLen k)) * Q + (npos M % (Q * blockLen k)) / blockLen k := by
          conv_lhs => rw [hdecomp]
          rw [show (npos M / (Q * blockLen k)) * (Q * blockLen k) =
              blockLen k * ((npos M / (Q * blockLen k)) * Q) by ring,
            Nat.mul_add_div hp]
        have hlt : (npos M % (Q * blockLen k)) / blockLen k < Q :=
          Nat.div_lt_of_lt_mul (by
            rw [mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos (blockLen_pos k) (two_multParam_pos k)))
        change (npos M / blockLen k) % Q = (npos M % (Q * blockLen k)) / blockLen k
        rw [hdiv2, mul_comm _ Q, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [h0, h1, hr1, omegaTile_parent k q, hq_div, hq_mod]
    t1_parent := fun k => by
      obtain ⟨M, hM, _⟩ := hpick k
      have hk := hval_eq k M (hsets_sub (k + 1) (k + 2) (by omega) hM)
      have hk1 := hval_eq (k + 1) M hM
      have ht1k : (val k).2.2.1 = omegaTile k (npos M / blockLen k + 1) :=
        (congrArg (·.2.2.1) hk).symm
      have ht0k1 : (val (k + 1)).2.1 = omegaTile (k + 1) (npos M / blockLen (k + 1)) :=
        (congrArg (·.2.1) hk1).symm
      have ht1k1 : (val (k + 1)).2.2.1 = omegaTile (k + 1) (npos M / blockLen (k + 1) + 1) :=
        (congrArg (·.2.2.1) hk1).symm
      have hr1 : (val (k + 1)).1.1 = npos M % blockLen (k + 1) := (congrArg (·.1.1) hk1).symm
      set Q := 2 * multParam k
      have hQ : 0 < Q := two_multParam_pos k
      set q := npos M / blockLen k
      set d := (npos M % blockLen (k + 1)) / blockLen k
      have hq_eq : q = (npos M / blockLen (k + 1)) * Q + d := by
        have hp := blockLen_pos k
        have hdecomp : npos M = blockLen k * ((npos M / blockLen (k + 1)) * Q) +
            npos M % blockLen (k + 1) := by
          have hd := (Nat.div_add_mod (npos M) (blockLen (k + 1))).symm
          have hbl : blockLen (k + 1) = Q * blockLen k := rfl
          calc npos M = blockLen (k + 1) * (npos M / blockLen (k + 1)) +
                npos M % blockLen (k + 1) := hd
            _ = blockLen k * ((npos M / blockLen (k + 1)) * Q) +
                npos M % blockLen (k + 1) := by rw [hbl]; ring
        change npos M / blockLen k = _
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_div hp]
      have hd_lt : d < Q := Nat.div_lt_of_lt_mul (by
        rw [mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos (two_multParam_pos k) (blockLen_pos k)))
      rw [ht1k, ht0k1, ht1k1, hr1, omegaTile_parent k (q + 1)]
      change childTag (omegaTile (k + 1) ((q + 1) / Q)) k ((q + 1) % Q) =
        if d + 1 < Q then childTag (omegaTile (k + 1) (npos M / blockLen (k + 1))) k (d + 1)
        else childTag (omegaTile (k + 1) (npos M / blockLen (k + 1) + 1)) k 0
      by_cases hlt : d + 1 < Q
      · rw [if_pos hlt]
        have h1 : q + 1 = Q * (npos M / blockLen (k + 1)) + (d + 1) := by rw [hq_eq]; ring
        rw [h1, Nat.mul_add_div hQ, Nat.div_eq_of_lt hlt, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      · rw [if_neg hlt]
        have hdeq : d + 1 = Q := by omega
        have h1 : q + 1 = (npos M / blockLen (k + 1) + 1) * Q := by
          calc q + 1 = (npos M / blockLen (k + 1)) * Q + (d + 1) := by rw [hq_eq, add_assoc]
            _ = (npos M / blockLen (k + 1) + 1) * Q := by rw [hdeq]; ring
        rw [h1, Nat.mul_div_cancel _ hQ, Nat.mul_mod_left]
    t2_interior := fun k hlt => by
      obtain ⟨M, hM, _⟩ := hpick k
      have hk := hval_eq k M (hsets_sub (k + 1) (k + 2) (by omega) hM)
      have hk1 := hval_eq (k + 1) M hM
      have ht2k : (val k).2.2.2 = omegaTile k (npos M / blockLen k + 2) :=
        (congrArg (·.2.2.2) hk).symm
      have ht0k1 : (val (k + 1)).2.1 = omegaTile (k + 1) (npos M / blockLen (k + 1)) :=
        (congrArg (·.2.1) hk1).symm
      have hr1 : (val (k + 1)).1.1 = npos M % blockLen (k + 1) := (congrArg (·.1.1) hk1).symm
      rw [hr1] at hlt ⊢
      set Q := 2 * multParam k
      have hQ : 0 < Q := two_multParam_pos k
      set d := (npos M % blockLen (k + 1)) / blockLen k
      have hq2 : npos M / blockLen k + 2 = Q * (npos M / blockLen (k + 1)) + (d + 2) := by
        have hp := blockLen_pos k
        have hdecomp : npos M = blockLen k * ((npos M / blockLen (k + 1)) * Q) +
            npos M % blockLen (k + 1) := by
          have hd := (Nat.div_add_mod (npos M) (blockLen (k + 1))).symm
          have hbl : blockLen (k + 1) = Q * blockLen k := rfl
          calc npos M = blockLen (k + 1) * (npos M / blockLen (k + 1)) +
                npos M % blockLen (k + 1) := hd
            _ = blockLen k * ((npos M / blockLen (k + 1)) * Q) +
                npos M % blockLen (k + 1) := by rw [hbl]; ring
        have hq : npos M / blockLen k = (npos M / blockLen (k + 1)) * Q + d := by
          conv_lhs => rw [hdecomp]
          rw [Nat.mul_add_div hp]
        rw [hq]; ring
      rw [ht2k, ht0k1, omegaTile_parent k (npos M / blockLen k + 2), hq2,
        Nat.mul_add_div hQ, Nat.div_eq_of_lt hlt, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    adj01 := fun k => by
      obtain ⟨M, hM, _⟩ := hpick k
      have hk := hval_eq k M (hsets_sub (k + 1) (k + 2) (by omega) hM)
      rw [← congrArg (·.2.1) hk, ← congrArg (·.2.2.1) hk]
      exact validAdj_omegaTile k (npos M / blockLen k)
    adj12 := fun k => by
      obtain ⟨M, hM, _⟩ := hpick k
      have hk := hval_eq k M (hsets_sub (k + 1) (k + 2) (by omega) hM)
      rw [← congrArg (·.2.2.1) hk, ← congrArg (·.2.2.2) hk]
      exact validAdj_omegaTile k (npos M / blockLen k + 1)
    seg0 := fun k i hi => by
      obtain ⟨M, hM, hMk⟩ := hpick k
      have hk := hval_eq k M (hsets_sub (k + 1) (k + 2) (by omega) hM)
      have hr : (val k).1.1 = npos M % blockLen k := (congrArg (·.1.1) hk).symm
      have ht : (val k).2.1 = omegaTile k (npos M / blockLen k) := (congrArg (·.2.1) hk).symm
      have hpM : blockLen k ≤ blockLen M := blockLen_mono (by omega)
      rw [hr] at hi
      rw [hnpos M i (by omega), hr, ht]
      have hidx : npos M + i = (npos M / blockLen k) * blockLen k + (npos M % blockLen k + i) := by
        have hd := (Nat.div_add_mod (npos M) (blockLen k)).symm
        calc npos M + i = blockLen k * (npos M / blockLen k) + npos M % blockLen k + i := by
              rw [← hd]
          _ = _ := by ring
      rw [hidx, omegaStar_tile k _ (by omega)]
    seg1 := fun k i hi => by
      obtain ⟨M, hM, hMk⟩ := hpick k
      have hk := hval_eq k M (hsets_sub (k + 1) (k + 2) (by omega) hM)
      have hr : (val k).1.1 = npos M % blockLen k := (congrArg (·.1.1) hk).symm
      have ht : (val k).2.2.1 = omegaTile k (npos M / blockLen k + 1) :=
        (congrArg (·.2.2.1) hk).symm
      have hpM : blockLen k ≤ blockLen M := blockLen_mono (by omega)
      have hrm : npos M % blockLen k < blockLen k := Nat.mod_lt _ (blockLen_pos k)
      rw [hr, hnpos M _ (by omega), ht]
      have hidx : npos M + (blockLen k - npos M % blockLen k + i) =
          (npos M / blockLen k + 1) * blockLen k + i := by
        have hd := Nat.div_add_mod (npos M) (blockLen k)
        have h1 : (npos M / blockLen k + 1) * blockLen k =
            blockLen k * (npos M / blockLen k) + blockLen k := by ring
        omega
      rw [hidx, omegaStar_tile k _ hi]
    seg2 := fun k i hi => by
      obtain ⟨M, hM, hMk⟩ := hpick k
      have hk := hval_eq k M (hsets_sub (k + 1) (k + 2) (by omega) hM)
      have hr : (val k).1.1 = npos M % blockLen k := (congrArg (·.1.1) hk).symm
      have ht : (val k).2.2.2 = omegaTile k (npos M / blockLen k + 2) :=
        (congrArg (·.2.2.2) hk).symm
      have hpM : blockLen k ≤ blockLen M := blockLen_mono (by omega)
      have hrm : npos M % blockLen k < blockLen k := Nat.mod_lt _ (blockLen_pos k)
      rw [hr, hnpos M _ (by omega), ht]
      have hidx : npos M + (blockLen k - npos M % blockLen k + blockLen k + i) =
          (npos M / blockLen k + 2) * blockLen k + i := by
        have hd := Nat.div_add_mod (npos M) (blockLen k)
        have h1 : (npos M / blockLen k + 2) * blockLen k =
            blockLen k * (npos M / blockLen k) + 2 * blockLen k := by ring
        omega
      rw [hidx, omegaStar_tile k _ hi] }⟩

private theorem suffix_ones_A_le (k : ℕ) {r : ℕ} (hr : r < blockLen (k + 1)) :
    onesIn (blockSym (k + 1) BlockTag.A) r (blockLen (k + 1) - r) ≤
      (blockLen (k + 1) - r) / 16 + 3 * blockLen k := by
  set p := blockLen k
  have hp : 0 < p := blockLen_pos k
  set Q := 2 * multParam k
  set d := r / p
  have hd_lt : d < Q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr)
  set rem := p - r % p
  have hrem_le : rem ≤ p := Nat.sub_le _ _
  have hsplit_len : blockLen (k + 1) - r = rem + (Q - (d + 1)) * p := by
    have hdiv := Nat.div_add_mod r p
    have hrm : r % p < p := Nat.mod_lt r hp
    have hbl : blockLen (k + 1) = Q * p := rfl
    have hmul : (Q - (d + 1)) * p + p * d + p = blockLen (k + 1) := by
      calc (Q - (d + 1)) * p + p * d + p = (Q - (d + 1) + (d + 1)) * p := by ring
        _ = Q * p := by rw [Nat.sub_add_cancel hd_lt]
    change blockLen (k + 1) - r = p - r % p + (Q - (d + 1)) * p
    change p * d + r % p = r at hdiv
    omega
  rw [hsplit_len, onesIn_add, onesIn_slots]
  have hstart : r + rem = (d + 1) * p := by
    have hdiv : p * d + r % p = r := Nat.div_add_mod r p
    have hrm : r % p < p := Nat.mod_lt r hp
    have h1 : (d + 1) * p = p * d + p := by ring
    change r + (p - r % p) = (d + 1) * p
    omega
  have hslots : ∀ j ∈ range (Q - (d + 1)),
      onesIn (blockSym (k + 1) BlockTag.A) (r + rem + j * p) p =
        blockOnes k (childTag BlockTag.A k (d + 1 + j)) := fun j _ =>
    onesIn_congr fun i hi => by
      rw [hstart, zero_add, show (d + 1) * p + j * p + i = (d + 1 + j) * p + i by ring]
      exact blockSym_slot k BlockTag.A (d + 1 + j) hi
  rw [sum_congr rfl hslots]
  have hA_slot : 16 * blockOnes k BlockTag.A ≤ p := blockOnes_A_le k
  have hterm : ∀ j ∈ range (Q - (d + 1)),
      16 * blockOnes k (childTag BlockTag.A k (d + 1 + j)) ≤
        p + if d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1 then 16 * p else 0 := by
    intro j _
    by_cases hbad : d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1
    · rw [if_pos hbad]
      have hle : blockOnes k (childTag BlockTag.A k (d + 1 + j)) ≤ p := onesIn_le _ _ _
      omega
    · rw [if_neg hbad, add_zero]
      have hch : childTag BlockTag.A k (d + 1 + j) = BlockTag.A := by
        by_cases hlt : d + 1 + j < multParam k
        · rw [childTag, if_pos hlt]
        · rw [childTag, if_neg hlt, if_neg (fun h => hbad (Or.inl h)),
            if_neg (fun h => hbad (Or.inr h))]
      rw [hch]; exact hA_slot
  have hbad_cnt : ∑ j ∈ range (Q - (d + 1)),
      (if d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1 then 16 * p else 0) ≤
      32 * p := by
    set S := filter (fun j => d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1)
      (range (Q - (d + 1)))
    have hsub : S ⊆ {multParam k - (d + 1), multParam k + 1 - (d + 1)} := by
      intro j hj
      simp only [S, mem_filter, mem_insert, mem_singleton] at hj ⊢
      omega
    have hcard : S.card ≤ 2 := (card_le_card hsub).trans (card_insert_le _ _)
    rw [← sum_filter]
    calc ∑ _j ∈ S, 16 * p = S.card * (16 * p) := by simp
      _ ≤ 2 * (16 * p) := Nat.mul_le_mul_right _ hcard
      _ = 32 * p := by ring
  have hsum16 : 16 * ∑ j ∈ range (Q - (d + 1)),
      blockOnes k (childTag BlockTag.A k (d + 1 + j)) ≤
      (Q - (d + 1)) * p + 32 * p := by
    rw [mul_sum]
    calc ∑ j ∈ range (Q - (d + 1)), 16 * blockOnes k (childTag BlockTag.A k (d + 1 + j))
        ≤ ∑ j ∈ range (Q - (d + 1)),
            (p + if d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1 then 16 * p else 0) :=
          sum_le_sum hterm
      _ = (Q - (d + 1)) * p + ∑ j ∈ range (Q - (d + 1)),
            (if d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1 then 16 * p else 0) := by
          rw [sum_add_distrib]; simp
      _ ≤ (Q - (d + 1)) * p + 32 * p := Nat.add_le_add_left hbad_cnt _
  have hfirst : onesIn (blockSym (k + 1) BlockTag.A) r rem ≤ p :=
    (onesIn_le _ _ _).trans hrem_le
  omega

private theorem suffix_ones_B_ge (k : ℕ) {r : ℕ} (hr : r < blockLen (k + 1)) :
    15 * (blockLen (k + 1) - r) ≤
      16 * onesIn (blockSym (k + 1) BlockTag.B) r (blockLen (k + 1) - r) + 48 * blockLen k := by
  set p := blockLen k
  have hp : 0 < p := blockLen_pos k
  set Q := 2 * multParam k
  set d := r / p
  have hd_lt : d < Q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr)
  set rem := p - r % p
  have hrem_le : rem ≤ p := Nat.sub_le _ _
  have hsplit_len : blockLen (k + 1) - r = rem + (Q - (d + 1)) * p := by
    have hdiv := Nat.div_add_mod r p
    have hrm : r % p < p := Nat.mod_lt r hp
    have hbl : blockLen (k + 1) = Q * p := rfl
    have hmul : (Q - (d + 1)) * p + p * d + p = blockLen (k + 1) := by
      calc (Q - (d + 1)) * p + p * d + p = (Q - (d + 1) + (d + 1)) * p := by ring
        _ = Q * p := by rw [Nat.sub_add_cancel hd_lt]
    change blockLen (k + 1) - r = p - r % p + (Q - (d + 1)) * p
    change p * d + r % p = r at hdiv
    omega
  rw [hsplit_len, onesIn_add, onesIn_slots]
  have hstart : r + rem = (d + 1) * p := by
    have hdiv : p * d + r % p = r := Nat.div_add_mod r p
    have hrm : r % p < p := Nat.mod_lt r hp
    have h1 : (d + 1) * p = p * d + p := by ring
    change r + (p - r % p) = (d + 1) * p
    omega
  have hslots : ∀ j ∈ range (Q - (d + 1)),
      onesIn (blockSym (k + 1) BlockTag.B) (r + rem + j * p) p =
        blockOnes k (childTag BlockTag.B k (d + 1 + j)) := fun j _ =>
    onesIn_congr fun i hi => by
      rw [hstart, zero_add, show (d + 1) * p + j * p + i = (d + 1 + j) * p + i by ring]
      exact blockSym_slot k BlockTag.B (d + 1 + j) hi
  rw [sum_congr rfl hslots]
  have hB_slot : 15 * p ≤ 16 * blockOnes k BlockTag.B := blockOnes_B_ge k
  have hterm : ∀ j ∈ range (Q - (d + 1)),
      15 * p ≤ 16 * blockOnes k (childTag BlockTag.B k (d + 1 + j)) +
        if d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1 then 15 * p else 0 := by
    intro j _
    by_cases hbad : d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1
    · rw [if_pos hbad]; omega
    · rw [if_neg hbad, add_zero]
      have hch : childTag BlockTag.B k (d + 1 + j) = BlockTag.B := by
        by_cases hlt : d + 1 + j < multParam k
        · rw [childTag, if_pos hlt]
        · rw [childTag, if_neg hlt, if_neg (fun h => hbad (Or.inl h)),
            if_neg (fun h => hbad (Or.inr h))]
      rw [hch]; exact hB_slot
  have hbad_cnt : ∑ j ∈ range (Q - (d + 1)),
      (if d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1 then 15 * p else 0) ≤
      30 * p := by
    set S := filter (fun j => d + 1 + j = multParam k ∨ d + 1 + j = multParam k + 1)
      (range (Q - (d + 1)))
    have hsub : S ⊆ {multParam k - (d + 1), multParam k + 1 - (d + 1)} := by
      intro j hj; simp only [S, mem_filter, mem_insert, mem_singleton] at hj ⊢; omega
    have hcard : S.card ≤ 2 := (card_le_card hsub).trans (card_insert_le _ _)
    rw [← sum_filter]
    calc ∑ _j ∈ S, 15 * p = S.card * (15 * p) := by simp
      _ ≤ 2 * (15 * p) := Nat.mul_le_mul_right _ hcard
      _ = 30 * p := by ring
  have hsum16 : (Q - (d + 1)) * (15 * p) ≤
      16 * ∑ j ∈ range (Q - (d + 1)), blockOnes k (childTag BlockTag.B k (d + 1 + j)) +
        30 * p := by
    rw [mul_sum]
    have h1 := sum_le_sum hterm
    simp only [sum_const, card_range, smul_eq_mul, sum_add_distrib] at h1
    omega
  have hlin : (Q - (d + 1)) * (15 * p) = 15 * ((Q - (d + 1)) * p) := by ring
  omega

private theorem suffix_ones_C_bounds (k : ℕ) {r : ℕ} (hr : r < blockLen (k + 1)) :
    blockLen (k + 1) - r ≤
      2 * onesIn (blockSym (k + 1) BlockTag.C) r (blockLen (k + 1) - r) + blockLen k ∧
    2 * onesIn (blockSym (k + 1) BlockTag.C) r (blockLen (k + 1) - r) ≤
      (blockLen (k + 1) - r) + blockLen k := by
  set p := blockLen k
  have hp : 0 < p := blockLen_pos k
  set Q := 2 * multParam k
  set d := r / p
  have hd_lt : d < Q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr)
  set rem := p - r % p
  have hrem_le : rem ≤ p := Nat.sub_le _ _
  have hsplit_len : blockLen (k + 1) - r = rem + (Q - (d + 1)) * p := by
    have hdiv := Nat.div_add_mod r p
    have hrm : r % p < p := Nat.mod_lt r hp
    have hbl : blockLen (k + 1) = Q * p := rfl
    have hmul : (Q - (d + 1)) * p + p * d + p = blockLen (k + 1) := by
      calc (Q - (d + 1)) * p + p * d + p = (Q - (d + 1) + (d + 1)) * p := by ring
        _ = Q * p := by rw [Nat.sub_add_cancel hd_lt]
    change blockLen (k + 1) - r = p - r % p + (Q - (d + 1)) * p
    change p * d + r % p = r at hdiv
    omega
  have hstart : r + rem = (d + 1) * p := by
    have hdiv : p * d + r % p = r := Nat.div_add_mod r p
    have hrm : r % p < p := Nat.mod_lt r hp
    have h1 : (d + 1) * p = p * d + p := by ring
    change r + (p - r % p) = (d + 1) * p
    omega
  obtain ⟨_, _, hD⟩ := blockOnes_symm_and_half k
  have hslots : ∑ j ∈ range (Q - (d + 1)),
      2 * onesIn (blockSym (k + 1) BlockTag.C) (r + rem + j * p) p =
      (Q - (d + 1)) * p := by
    have hterm : ∀ j ∈ range (Q - (d + 1)),
        2 * onesIn (blockSym (k + 1) BlockTag.C) (r + rem + j * p) p = p := fun j _ => by
      have heq : onesIn (blockSym (k + 1) BlockTag.C) (r + rem + j * p) p =
          blockOnes k (childTag BlockTag.C k (d + 1 + j)) :=
        onesIn_congr fun i hi => by
          rw [hstart, zero_add, show (d + 1) * p + j * p + i = (d + 1 + j) * p + i by ring]
          exact blockSym_slot k BlockTag.C (d + 1 + j) hi
      have hne0 : d + 1 + j ≠ 0 := by
        rw [show d + 1 + j = (d + j) + 1 by ring]
        exact Nat.succ_ne_zero (d + j)
      rw [heq, childTag, if_neg hne0]
      exact hD
    rw [sum_congr rfl hterm]; simp
  have htail_eq : 2 * onesIn (blockSym (k + 1) BlockTag.C) (r + rem) ((Q - (d + 1)) * p) =
      (Q - (d + 1)) * p := by
    rw [onesIn_slots, mul_sum, hslots]
  have hrem_ones : onesIn (blockSym (k + 1) BlockTag.C) r rem ≤ rem := onesIn_le _ _ _
  rw [hsplit_len, onesIn_add]
  omega

private theorem birkhoffAverage_oneObs_eq (x : Subshift) (N : ℕ) :
    birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x = (onesIn x.1 0 N : ℝ) / (N : ℝ) := by
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul, onesIn, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  dsimp only [oneObs]; change (if (shiftMap^[i] x).1 0 = true then (1 : ℝ) else 0) = _
  rw [shiftMap_iterate_val, rawShift_iterate_apply, add_zero, zero_add]
  by_cases hc : x.1 i = true <;> simp [hc]

private def hasMidWindow (x : Subshift) (K : ℕ) : Prop :=
  ∀ N : ℕ, blockLen K / 4 ≤ N →
    (2 / 5 : ℝ) < birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x ∧
    birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x < 3 / 5

private theorem midWindow_ones_bounds {x : Subshift} {K N : ℕ} (hmid : hasMidWindow x K)
    (hN : blockLen K / 4 ≤ N) (hNpos : 0 < N) :
    2 * N < 5 * onesIn x.1 0 N ∧ 5 * onesIn x.1 0 N < 3 * N := by
  obtain ⟨hlo, hhi⟩ := hmid N hN
  rw [birkhoffAverage_oneObs_eq] at hlo hhi
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have h1 : (2 : ℝ) * (N : ℝ) < 5 * (onesIn x.1 0 N : ℝ) := by
    have := (lt_div_iff₀ hNr).mp hlo; linarith
  have h2 : (5 : ℝ) * (onesIn x.1 0 N : ℝ) < 3 * (N : ℝ) := by
    have := (div_lt_iff₀ hNr).mp hhi; linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem escape_six_rules {x : Subshift} (al : Alignment x) {K k : ℕ}
    (hmid : hasMidWindow x K) (hKk : K ≤ k) (hk2 : 2 ≤ k) :
    (al.t0 k = BlockTag.A → 4 * (blockLen k - al.r k) < blockLen k) ∧
    (al.t0 k = BlockTag.B → 4 * (blockLen k - al.r k) < blockLen k) ∧
    (4 * (blockLen k - al.r k) < blockLen k → al.t1 k ≠ BlockTag.A ∧ al.t1 k ≠ BlockTag.B) ∧
    (al.t0 k = BlockTag.C → al.t1 k ≠ BlockTag.A ∧ al.t1 k ≠ BlockTag.B) ∧
    (4 * (blockLen k - al.r k) < blockLen k → al.t1 k = BlockTag.C →
      al.t2 k ≠ BlockTag.A ∧ al.t2 k ≠ BlockTag.B) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hMm : 64 ≤ multParam m := by
    unfold multParam
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ 4 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set p := blockLen (m + 1)
  set p0 := blockLen m
  have hp_def : p = 2 * multParam m * p0 := rfl
  have hp0_pos : 0 < p0 := blockLen_pos m
  have hp_ge_128 : 128 * p0 ≤ p := by
    rw [hp_def]; exact Nat.mul_le_mul_right p0 (by omega)
  set s := p - al.r (m + 1)
  have hr_lt : al.r (m + 1) < p := al.r_lt (m + 1)
  have hs_pos : 0 < s := by omega
  have hs_le : s ≤ p := Nat.sub_le _ _
  have hK_le : blockLen K / 4 ≤ p / 4 := Nat.div_le_div_right (blockLen_mono hKk)
  have hseg0 : onesIn x.1 0 s = onesIn (blockSym (m + 1) (al.t0 (m + 1))) (al.r (m + 1)) s :=
    onesIn_congr fun i hi => by rw [zero_add]; exact al.seg0 (m + 1) i hi
  have hseg1 : onesIn x.1 s p = blockOnes (m + 1) (al.t1 (m + 1)) :=
    onesIn_congr fun i hi => by rw [zero_add]; exact al.seg1 (m + 1) i hi
  have hseg2 : onesIn x.1 (s + p) p = blockOnes (m + 1) (al.t2 (m + 1)) :=
    onesIn_congr fun i hi => by rw [zero_add]; exact al.seg2 (m + 1) i hi
  have hA1 : 16 * blockOnes (m + 1) BlockTag.A ≤ p := blockOnes_A_le (m + 1)
  have hB1 : 15 * p ≤ 16 * blockOnes (m + 1) BlockTag.B := blockOnes_B_ge (m + 1)
  have hC1 : 2 * blockOnes (m + 1) BlockTag.C = p := (blockOnes_symm_and_half (m + 1)).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro htA
    by_contra hge
    have hs_ge : p / 4 ≤ s := by omega
    have ⟨hlo, _⟩ := midWindow_ones_bounds hmid (le_trans hK_le hs_ge) hs_pos
    have hsuf : onesIn (blockSym (m + 1) BlockTag.A) (al.r (m + 1)) s ≤
        s / 16 + 3 * blockLen m := suffix_ones_A_le m hr_lt
    rw [hseg0, htA] at hlo
    omega
  · intro htB
    by_contra hge
    have hs_ge : p / 4 ≤ s := by omega
    have ⟨_, hhi⟩ := midWindow_ones_bounds hmid (le_trans hK_le hs_ge) hs_pos
    have hsuf : 15 * s ≤
        16 * onesIn (blockSym (m + 1) BlockTag.B) (al.r (m + 1)) s + 48 * blockLen m :=
      suffix_ones_B_ge m hr_lt
    rw [hseg0, htB] at hhi
    omega
  · intro hshort
    have hN : blockLen K / 4 ≤ s + p := le_trans hK_le (by omega)
    have ⟨hlo, hhi⟩ := midWindow_ones_bounds hmid hN (by omega)
    rw [onesIn_add, zero_add, hseg1] at hlo hhi
    have h0le : onesIn x.1 0 s ≤ s := onesIn_le _ _ _
    refine ⟨fun h1A => by rw [h1A] at hlo; omega, fun h1B => by rw [h1B] at hhi; omega⟩
  · intro htC
    have hN : blockLen K / 4 ≤ s + p := le_trans hK_le (by omega)
    have ⟨hlo, hhi⟩ := midWindow_ones_bounds hmid hN (by omega)
    rw [onesIn_add, zero_add, hseg0, htC, hseg1] at hlo hhi
    have hc : s ≤ 2 * onesIn (blockSym (m + 1) BlockTag.C) (al.r (m + 1)) s + blockLen m ∧
        2 * onesIn (blockSym (m + 1) BlockTag.C) (al.r (m + 1)) s ≤ s + blockLen m :=
      suffix_ones_C_bounds m hr_lt
    refine ⟨fun h1A => by rw [h1A] at hlo; omega, fun h1B => by rw [h1B] at hhi; omega⟩
  · intro hshort h1C
    have hN : blockLen K / 4 ≤ s + p + p := le_trans hK_le (by omega)
    have ⟨hlo, hhi⟩ := midWindow_ones_bounds hmid hN (by omega)
    rw [onesIn_add, onesIn_add, zero_add, zero_add, hseg1, h1C, hseg2] at hlo hhi
    have h0le : onesIn x.1 0 s ≤ s := onesIn_le _ _ _
    refine ⟨fun h2A => by rw [h2A] at hlo; omega, fun h2B => by rw [h2B] at hhi; omega⟩

private theorem branchSeq_mem_aux (isB : Bool) (s : ℕ) :
    (if isB then branchSeqB s else branchSeqA s) ∈ subshiftSet := by
  rw [mem_subshiftSet_iff]; intro L
  let tg : BlockTag := if isB then BlockTag.B else BlockTag.A
  set k := max s L
  have hsk : s ≤ k := le_max_left s L
  have hsp : s < blockLen k := lt_of_le_of_lt hsk (lt_blockLen k)
  have hLp : L < blockLen k := lt_of_le_of_lt (le_max_right s L) (lt_blockLen k)
  have hmk : 16 ≤ multParam k := multParam_ge k
  have hsuf : ∀ j : ℕ, s ≤ j → ∀ i < s,
      blockSym j tg (blockLen j - s + i) = blockSym s tg (blockLen s - s + i) := by
    intro j hsj; induction hsj with
    | refl => intro _ _; rfl
    | @step m hsm ih =>
      intro i hi
      have hsm_lt : s < blockLen m := lt_of_le_of_lt hsm (lt_blockLen m)
      have hidx : blockLen (m + 1) - s + i =
          (2 * multParam m - 1) * blockLen m + (blockLen m - s + i) := by
        have hbl : blockLen (m + 1) = 2 * multParam m * blockLen m := rfl
        have h1 : (2 * multParam m - 1) * blockLen m + blockLen m =
            2 * multParam m * blockLen m := by
          calc (2 * multParam m - 1) * blockLen m + blockLen m
              = (2 * multParam m - 1 + 1) * blockLen m := by ring
            _ = _ := by rw [Nat.sub_add_cancel (two_multParam_pos m)]
        omega
      have hlast : childTag tg m (2 * multParam m - 1) = tg := by
        cases isB
        · exact childTag_A_last m
        · exact childTag_B_last m
      rw [hidx, blockSym_slot m tg _ (by omega), hlast, ih i hi]
  let off : ℕ := if isB then blockLen (k + 2) + blockLen (k + 1) else blockLen (k + 2)
  let pos : ℕ := multParam k * blockLen k - s
  refine ⟨off + pos, fun i hi => ?_⟩
  have hpa : pos + i < blockLen (k + 1) := by
    have h1 : pos ≤ multParam k * blockLen k := Nat.sub_le _ _
    have h2 : blockLen k ≤ multParam k * blockLen k :=
      le_trans (by simp) (Nat.mul_le_mul_right (blockLen k) (by omega : 1 ≤ multParam k))
    change pos + i < 2 * multParam k * blockLen k; rw [two_mul, Nat.add_mul]; omega
  have hemb : omegaStar (off + (pos + i)) = blockSym (k + 1) tg (pos + i) := by
    cases isB
    · exact omegaStar_embed_A (k + 1) hpa
    · exact omegaStar_embed_B (k + 1) hpa
  rw [add_assoc, hemb]
  by_cases his : i < s
  · have h1 : pos + i = (multParam k - 1) * blockLen k + (blockLen k - s + i) := by
      have : (multParam k - 1) * blockLen k + blockLen k = multParam k * blockLen k := by
        calc (multParam k - 1) * blockLen k + blockLen k
            = (multParam k - 1 + 1) * blockLen k := by ring
          _ = _ := by rw [Nat.sub_add_cancel (multParam_pos k)]
      omega
    have hch : childTag tg k (multParam k - 1) = tg := by
      cases isB <;> simp [tg, childTag, show multParam k - 1 < multParam k by omega]
    rw [h1, blockSym_slot k tg (multParam k - 1) (by omega), hch, hsuf k hsk i his]
    cases isB <;> simp [tg, branchSeqA, branchSeqB, his]
  · have hlt : i - s < blockLen k := by omega
    have h1 : pos + i = multParam k * blockLen k + (i - s) := by
      have := le_trans hsp.le (Nat.le_mul_of_pos_left _ (multParam_pos k)); omega
    have hmid : childTag tg k (multParam k) = BlockTag.C := by
      cases isB
      · exact childTag_A_mid k
      · exact childTag_B_mid k
    rw [h1, blockSym_slot k tg (multParam k) hlt, hmid, ← omegaStar_eq_blockSym hlt]
    cases isB <;> simp [branchSeqA, branchSeqB, his]

/-- Proof that `branchSeqA s` belongs to `subshiftSet` for every `s : Nat`. -/
theorem branchSeqA_mem_subshiftSet (s : ℕ) : branchSeqA s ∈ subshiftSet := by
  exact branchSeq_mem_aux false s

/-- Proof that `branchSeqB s` belongs to `subshiftSet` for every `s : Nat`. -/
theorem branchSeqB_mem_subshiftSet (s : ℕ) : branchSeqB s ∈ subshiftSet := by
  exact branchSeq_mem_aux true s

end GrandOrbitAndMain

/-- The `A`-branch point of depth `s` in `Subshift` satisfying `shiftMap^[s] = omegaPoint`. -/
def branchPointA (s : ℕ) : Subshift := ⟨branchSeqA s, branchSeqA_mem_subshiftSet s⟩

/-- The `B`-branch point of depth `s` in `Subshift` satisfying `shiftMap^[s] = omegaPoint`. -/
def branchPointB (s : ℕ) : Subshift := ⟨branchSeqB s, branchSeqB_mem_subshiftSet s⟩

/-- The grand orbit `{x : X | exists s r : Nat, T^[s] x = T^[r] z}` of `z` under `T`. -/
def grandOrbit {X : Type*} (T : X → X) (z : X) : Set X :=
  {x : X | ∃ s r : ℕ, T^[s] x = T^[r] z}

section GrandOrbitProof

open Filter Finset MeasureTheory Set Topology

private theorem branchA_suffix_stable {s j : ℕ} (hsj : s ≤ j) {i : ℕ} (hi : i < s) :
    blockSym j BlockTag.A (blockLen j - s + i) =
      blockSym s BlockTag.A (blockLen s - s + i) := by
  induction hsj with
  | refl => rfl
  | @step m hsm ih =>
    have hsm_lt : s < blockLen m := lt_of_le_of_lt hsm (lt_blockLen m)
    have hidx : blockLen (m + 1) - s + i =
        (2 * multParam m - 1) * blockLen m + (blockLen m - s + i) := by
      have hbl : blockLen (m + 1) = 2 * multParam m * blockLen m := rfl
      have h1 : (2 * multParam m - 1) * blockLen m + blockLen m =
          2 * multParam m * blockLen m := by
        calc (2 * multParam m - 1) * blockLen m + blockLen m
            = (2 * multParam m - 1 + 1) * blockLen m := by ring
          _ = _ := by rw [Nat.sub_add_cancel (two_multParam_pos m)]
      omega
    rw [hidx, blockSym_slot m BlockTag.A _ (by omega), childTag_A_last, ih]

private theorem branchB_suffix_stable {s j : ℕ} (hsj : s ≤ j) {i : ℕ} (hi : i < s) :
    blockSym j BlockTag.B (blockLen j - s + i) =
      blockSym s BlockTag.B (blockLen s - s + i) := by
  induction hsj with
  | refl => rfl
  | @step m hsm ih =>
    have hsm_lt : s < blockLen m := lt_of_le_of_lt hsm (lt_blockLen m)
    have hidx : blockLen (m + 1) - s + i =
        (2 * multParam m - 1) * blockLen m + (blockLen m - s + i) := by
      have hbl : blockLen (m + 1) = 2 * multParam m * blockLen m := rfl
      have h1 : (2 * multParam m - 1) * blockLen m + blockLen m =
          2 * multParam m * blockLen m := by
        calc (2 * multParam m - 1) * blockLen m + blockLen m
            = (2 * multParam m - 1 + 1) * blockLen m := by ring
          _ = _ := by rw [Nat.sub_add_cancel (two_multParam_pos m)]
      omega
    rw [hidx, blockSym_slot m BlockTag.B _ (by omega), childTag_B_last, ih]

private theorem branchPointA_shift (s : ℕ) : shiftMap (branchPointA (s + 1)) = branchPointA s := by
  apply Subtype.ext; funext n
  change branchSeqA (s + 1) (n + 1) = branchSeqA s n
  unfold branchSeqA
  by_cases hn : n < s
  · rw [if_pos (by omega), if_pos hn, ← branchA_suffix_stable (Nat.le_succ s) hn]
    have h2 := lt_blockLen (s + 1); congr 1; simp only [Nat.succ_eq_add_one]; omega
  · rw [if_neg (by omega), if_neg hn]
    congr 1; omega

private theorem branchPointB_shift (s : ℕ) : shiftMap (branchPointB (s + 1)) = branchPointB s := by
  apply Subtype.ext; funext n
  change branchSeqB (s + 1) (n + 1) = branchSeqB s n
  unfold branchSeqB
  by_cases hn : n < s
  · rw [if_pos (by omega), if_pos hn, ← branchB_suffix_stable (Nat.le_succ s) hn]
    have h2 := lt_blockLen (s + 1); congr 1; simp only [Nat.succ_eq_add_one]; omega
  · rw [if_neg (by omega), if_neg hn]
    congr 1; omega

private theorem branchPointA_iterate (s : ℕ) : shiftMap^[s] (branchPointA s) = omegaPoint := by
  induction s with
  | zero => apply Subtype.ext; funext n; simp [branchPointA, branchSeqA, omegaPoint]
  | succ m ih => rw [Function.iterate_succ_apply, branchPointA_shift, ih]

private theorem branchPointB_iterate (s : ℕ) : shiftMap^[s] (branchPointB s) = omegaPoint := by
  induction s with
  | zero => apply Subtype.ext; funext n; simp [branchPointB, branchSeqB, omegaPoint]
  | succ m ih => rw [Function.iterate_succ_apply, branchPointB_shift, ih]

private theorem blockSym_A_last (k : ℕ) : blockSym k BlockTag.A (blockLen k - 1) = false := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hp := blockLen_pos m
    have hidx : blockLen (m + 1) - 1 = (2 * multParam m - 1) * blockLen m + (blockLen m - 1) := by
      have hbl : blockLen (m + 1) = 2 * multParam m * blockLen m := rfl
      have h1 : (2 * multParam m - 1) * blockLen m + blockLen m =
          2 * multParam m * blockLen m := by
        calc (2 * multParam m - 1) * blockLen m + blockLen m
            = (2 * multParam m - 1 + 1) * blockLen m := by ring
          _ = _ := by rw [Nat.sub_add_cancel (two_multParam_pos m)]
      omega
    rw [hidx, blockSym_slot m BlockTag.A _ (by omega), childTag_A_last, ih]

private theorem blockSym_B_last (k : ℕ) : blockSym k BlockTag.B (blockLen k - 1) = true := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hp := blockLen_pos m
    have hidx : blockLen (m + 1) - 1 = (2 * multParam m - 1) * blockLen m + (blockLen m - 1) := by
      have hbl : blockLen (m + 1) = 2 * multParam m * blockLen m := rfl
      have h1 : (2 * multParam m - 1) * blockLen m + blockLen m =
          2 * multParam m * blockLen m := by
        calc (2 * multParam m - 1) * blockLen m + blockLen m
            = (2 * multParam m - 1 + 1) * blockLen m := by ring
          _ = _ := by rw [Nat.sub_add_cancel (two_multParam_pos m)]
      omega
    rw [hidx, blockSym_slot m BlockTag.B _ (by omega), childTag_B_last, ih]

private theorem midWindow_implies_three_branches {x : Subshift} {K : ℕ} (hmid : hasMidWindow x K) :
    (∃ r : ℕ, x = shiftMap^[r] omegaPoint) ∨
    (∃ s : ℕ, 1 ≤ s ∧ x = branchPointA s) ∨
    (∃ s : ℕ, 1 ≤ s ∧ x = branchPointB s) := by
  obtain ⟨al⟩ := exists_alignment x
  set k₀ := max K 2
  have hrules : ∀ k ≥ k₀,
      (al.t0 k = BlockTag.A → 4 * (blockLen k - al.r k) < blockLen k) ∧
      (al.t0 k = BlockTag.B → 4 * (blockLen k - al.r k) < blockLen k) ∧
      (4 * (blockLen k - al.r k) < blockLen k → al.t1 k ≠ BlockTag.A ∧ al.t1 k ≠ BlockTag.B) ∧
      (al.t0 k = BlockTag.C → al.t1 k ≠ BlockTag.A ∧ al.t1 k ≠ BlockTag.B) ∧
      (4 * (blockLen k - al.r k) < blockLen k → al.t1 k = BlockTag.C →
        al.t2 k ≠ BlockTag.A ∧ al.t2 k ≠ BlockTag.B) :=
    fun k hk => escape_six_rules al hmid (le_trans (le_max_left _ _) hk)
      (le_trans (le_max_right _ _) hk)
  have hAB_case : ∀ k ≥ k₀, (al.t0 k = BlockTag.A ∨ al.t0 k = BlockTag.B) →
      4 * (blockLen k - al.r k) < blockLen k ∧ al.t1 k = BlockTag.C ∧
      al.r (k + 1) / blockLen k = 2 * multParam k - 1 ∧
      blockLen (k + 1) - al.r (k + 1) = blockLen k - al.r k ∧
      al.t0 (k + 1) = al.t0 k ∧ al.t1 (k + 1) = BlockTag.C := by
    intro k hk hAB
    obtain ⟨hrA, hrB, hr3, _, hr5⟩ := hrules k hk
    have hshort : 4 * (blockLen k - al.r k) < blockLen k := hAB.elim hrA hrB
    obtain ⟨hnA, hnB⟩ := hr3 hshort
    have hadj := al.adj01 k
    have ht1C : al.t1 k = BlockTag.C := by
      rcases hAB with h0 | h0 <;> rw [h0] at hadj <;>
        cases h1 : al.t1 k <;> simp_all [validAdj]
    set d := al.r (k + 1) / blockLen k
    have hd_lt : d < 2 * multParam k :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact al.r_lt (k + 1))
    have hlast : d = 2 * multParam k - 1 := by
      by_contra hne
      have hlt : d + 1 < 2 * multParam k :=
        Nat.lt_of_le_of_ne hd_lt (fun h => hne (by rw [← h, Nat.add_sub_cancel]))
      have ht0p := al.t0_parent k
      have ht1p := al.t1_parent k
      rw [if_pos hlt] at ht1p
      have hmk := multParam_ge k
      have hd_mid : (al.t0 (k + 1) = BlockTag.A ∨ al.t0 (k + 1) = BlockTag.B) ∧
          d = multParam k - 1 := by
        cases hp : al.t0 (k + 1) with
        | A =>
          rw [hp] at ht1p
          refine ⟨Or.inl rfl, ?_⟩
          by_contra hdm
          by_cases h1 : d + 1 < multParam k
          · rw [childTag, if_pos h1] at ht1p; cases ht1C.symm.trans ht1p
          · by_cases h2 : d + 1 = multParam k + 1
            · rw [h2, childTag_A_mid_succ] at ht1p; cases ht1C.symm.trans ht1p
            · rw [childTag, if_neg h1, if_neg (by omega), if_neg h2] at ht1p
              cases ht1C.symm.trans ht1p
        | B =>
          rw [hp] at ht1p
          refine ⟨Or.inr rfl, ?_⟩
          by_contra hdm
          by_cases h1 : d + 1 < multParam k
          · rw [childTag, if_pos h1] at ht1p; cases ht1C.symm.trans ht1p
          · by_cases h2 : d + 1 = multParam k + 1
            · rw [h2, childTag_B_mid_succ] at ht1p; cases ht1C.symm.trans ht1p
            · rw [childTag, if_neg h1, if_neg (by omega), if_neg h2] at ht1p
              cases ht1C.symm.trans ht1p
        | C =>
          rw [hp, childTag, if_neg (Nat.succ_ne_zero d)] at ht1p
          cases ht1C.symm.trans ht1p
        | D =>
          rw [hp, childTag] at ht1p
          split_ifs at ht1p <;> cases ht1C.symm.trans ht1p
      have hd2_lt : d + 2 < 2 * multParam k := by omega
      have ht2p := al.t2_interior k hd2_lt
      obtain ⟨hn2A, hn2B⟩ := hr5 hshort ht1C
      rcases hd_mid with ⟨hpA | hpB, hdm⟩
      · rw [hpA, show d + 2 = multParam k + 1 by omega, childTag_A_mid_succ] at ht2p
        exact hn2B ht2p
      · rw [hpB, show d + 2 = multParam k + 1 by omega, childTag_B_mid_succ] at ht2p
        exact hn2A ht2p
    have hs_eq : blockLen (k + 1) - al.r (k + 1) = blockLen k - al.r k := by
      have hdiv := Nat.div_add_mod (al.r (k + 1)) (blockLen k)
      rw [al.r_mod k] at hdiv
      change blockLen k * d + al.r k = al.r (k + 1) at hdiv
      rw [hlast] at hdiv
      have hbl : blockLen (k + 1) = 2 * multParam k * blockLen k := rfl
      have hmul : blockLen k * (2 * multParam k - 1) + blockLen k =
          2 * multParam k * blockLen k := by
        calc blockLen k * (2 * multParam k - 1) + blockLen k
            = (2 * multParam k - 1 + 1) * blockLen k := by ring
          _ = _ := by rw [Nat.sub_add_cancel (two_multParam_pos k)]
      have hrl := al.r_lt k
      omega
    have ht1_up : al.t1 (k + 1) = BlockTag.C := by
      have ht1p := al.t1_parent k
      rw [if_neg (show ¬ d + 1 < 2 * multParam k by omega), childTag_first] at ht1p
      cases h11 : al.t1 (k + 1) <;> rw [h11] at ht1p <;>
        first | rfl | cases ht1C.symm.trans ht1p
    have ht0_up : al.t0 (k + 1) = al.t0 k := by
      have ht0p := al.t0_parent k
      change al.t0 k = childTag (al.t0 (k + 1)) k d at ht0p
      rw [hlast, childTag_last] at ht0p
      have hadj1 := al.adj01 (k + 1)
      rw [ht1_up] at hadj1
      cases hp : al.t0 (k + 1) <;> rw [hp] at ht0p hadj1
      · exact ht0p.symm
      · exact ht0p.symm
      · exact False.elim hadj1
      · exact False.elim hadj1
    exact ⟨hshort, ht1C, hlast, hs_eq, ht0_up, ht1_up⟩
  have hC_case : ∀ k ≥ k₀, al.t0 k = BlockTag.C →
      al.t0 (k + 1) = BlockTag.C ∧ al.r (k + 1) = al.r k := by
    intro k hk hC
    obtain ⟨_, _, _, hr4, _⟩ := hrules k hk
    obtain ⟨hnA, hnB⟩ := hr4 hC
    have hadj := al.adj01 k
    rw [hC] at hadj
    have ht1D : al.t1 k = BlockTag.D := by
      cases h1 : al.t1 k <;> simp_all [validAdj]
    set d := al.r (k + 1) / blockLen k
    have hd_lt : d < 2 * multParam k :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact al.r_lt (k + 1))
    have hnot_last : d + 1 < 2 * multParam k := by
      by_contra hge
      have hdeq : d = 2 * multParam k - 1 := by
        have : 2 * multParam k ≤ d + 1 := Nat.not_lt.mp hge
        exact le_antisymm (Nat.le_sub_one_of_lt hd_lt) (Nat.sub_le_of_le_add this)
      have ht0p := al.t0_parent k
      change al.t0 k = childTag (al.t0 (k + 1)) k d at ht0p
      rw [hdeq, childTag_last] at ht0p
      cases hp : al.t0 (k + 1) <;> rw [hp] at ht0p <;> cases hC.symm.trans ht0p
    have ht0p := al.t0_parent k
    have ht1p := al.t1_parent k
    rw [if_pos hnot_last] at ht1p
    change al.t0 k = childTag (al.t0 (k + 1)) k d at ht0p
    have hres : al.t0 (k + 1) = BlockTag.C ∧ d = 0 := by
      have hmk := multParam_ge k
      cases hp : al.t0 (k + 1) with
      | A =>
        rw [hp] at ht1p
        exfalso
        by_cases h1 : d + 1 < multParam k
        · rw [childTag, if_pos h1] at ht1p; cases ht1D.symm.trans ht1p
        · by_cases h2 : d + 1 = multParam k
          · rw [h2, childTag_A_mid] at ht1p; cases ht1D.symm.trans ht1p
          · by_cases h3 : d + 1 = multParam k + 1
            · rw [h3, childTag_A_mid_succ] at ht1p; cases ht1D.symm.trans ht1p
            · rw [childTag, if_neg h1, if_neg h2, if_neg h3] at ht1p
              cases ht1D.symm.trans ht1p
      | B =>
        rw [hp] at ht1p
        exfalso
        by_cases h1 : d + 1 < multParam k
        · rw [childTag, if_pos h1] at ht1p; cases ht1D.symm.trans ht1p
        · by_cases h2 : d + 1 = multParam k
          · rw [h2, childTag_B_mid] at ht1p; cases ht1D.symm.trans ht1p
          · by_cases h3 : d + 1 = multParam k + 1
            · rw [h3, childTag_B_mid_succ] at ht1p; cases ht1D.symm.trans ht1p
            · rw [childTag, if_neg h1, if_neg h2, if_neg h3] at ht1p
              cases ht1D.symm.trans ht1p
      | C =>
        refine ⟨rfl, ?_⟩
        rw [hp] at ht0p
        by_contra hd0
        rw [childTag, if_neg hd0] at ht0p
        cases hC.symm.trans ht0p
      | D =>
        rw [hp, childTag] at ht0p
        split_ifs at ht0p <;> cases hC.symm.trans ht0p
    refine ⟨hres.1, ?_⟩
    have hdiv := Nat.div_add_mod (al.r (k + 1)) (blockLen k)
    change blockLen k * d + al.r (k + 1) % blockLen k = al.r (k + 1) at hdiv
    rw [hres.2, mul_zero, zero_add, al.r_mod k] at hdiv
    exact hdiv.symm
  set k₁ := k₀ + 1
  cases ht : al.t0 k₁ with
  | C =>
    left
    refine ⟨al.r k₁, ?_⟩
    have hstab : ∀ m : ℕ, al.t0 (k₁ + m) = BlockTag.C ∧ al.r (k₁ + m) = al.r k₁ := by
      intro m
      induction m with
      | zero => exact ⟨ht, rfl⟩
      | succ j ih =>
        obtain ⟨hc, hr⟩ := hC_case (k₁ + j) (by omega) ih.1
        exact ⟨hc, hr.trans ih.2⟩
    apply Subtype.ext; funext n
    set m := al.r k₁ + n + 1
    obtain ⟨hcm, hrm⟩ := hstab m
    have hlt : al.r k₁ + n < blockLen (k₁ + m) :=
      lt_of_lt_of_le (lt_blockLen (al.r k₁ + n)) (blockLen_mono (by omega))
    have hseg := al.seg0 (k₁ + m) n (by rw [hrm]; omega)
    rw [hseg, hcm, hrm, shiftMap_iterate_val, rawShift_iterate_apply]
    exact (omegaStar_eq_blockSym hlt).symm
  | A =>
    right; left
    set s := blockLen k₁ - al.r k₁
    have hs1 : 1 ≤ s := by have := al.r_lt k₁; omega
    have hstab : ∀ m : ℕ, al.t0 (k₁ + m) = BlockTag.A ∧ al.t1 (k₁ + m) = BlockTag.C ∧
        blockLen (k₁ + m) - al.r (k₁ + m) = s := by
      intro m
      induction m with
      | zero =>
        obtain ⟨_, h1, _, _, _, _⟩ := hAB_case k₁ (by omega) (Or.inl ht)
        exact ⟨ht, h1, rfl⟩
      | succ j ih =>
        obtain ⟨_, _, _, hse, h0u, h1u⟩ := hAB_case (k₁ + j) (by omega) (Or.inl ih.1)
        exact ⟨h0u.trans ih.1, h1u, hse.trans ih.2.2⟩
    refine ⟨s, hs1, ?_⟩
    apply Subtype.ext; funext n
    change x.1 n = branchSeqA s n
    unfold branchSeqA
    by_cases hns : n < s
    · rw [if_pos hns]
      obtain ⟨h0m, _, hsm⟩ := hstab s
      have hseg := al.seg0 (k₁ + s) n (by rw [hsm]; exact hns)
      have hreq : al.r (k₁ + s) = blockLen (k₁ + s) - s := by
        have := al.r_lt (k₁ + s); omega
      rw [hseg, h0m, hreq, branchA_suffix_stable (Nat.le_add_left s k₁) hns]
    · rw [if_neg hns]
      set m := n - s + 1
      obtain ⟨_, h1m, hsm⟩ := hstab m
      have hlt : n - s < blockLen (k₁ + m) :=
        lt_of_lt_of_le (lt_blockLen (n - s)) (blockLen_mono (by omega))
      have hseg := al.seg1 (k₁ + m) (n - s) hlt
      rw [hsm, show s + (n - s) = n by omega, h1m] at hseg
      rw [hseg, omegaStar_eq_blockSym hlt]
  | B =>
    right; right
    set s := blockLen k₁ - al.r k₁
    have hs1 : 1 ≤ s := by have := al.r_lt k₁; omega
    have hstab : ∀ m : ℕ, al.t0 (k₁ + m) = BlockTag.B ∧ al.t1 (k₁ + m) = BlockTag.C ∧
        blockLen (k₁ + m) - al.r (k₁ + m) = s := by
      intro m
      induction m with
      | zero =>
        obtain ⟨_, h1, _, _, _, _⟩ := hAB_case k₁ (by omega) (Or.inr ht)
        exact ⟨ht, h1, rfl⟩
      | succ j ih =>
        obtain ⟨_, _, _, hse, h0u, h1u⟩ := hAB_case (k₁ + j) (by omega) (Or.inr ih.1)
        exact ⟨h0u.trans ih.1, h1u, hse.trans ih.2.2⟩
    refine ⟨s, hs1, ?_⟩
    apply Subtype.ext; funext n
    change x.1 n = branchSeqB s n
    unfold branchSeqB
    by_cases hns : n < s
    · rw [if_pos hns]
      obtain ⟨h0m, _, hsm⟩ := hstab s
      have hseg := al.seg0 (k₁ + s) n (by rw [hsm]; exact hns)
      have hreq : al.r (k₁ + s) = blockLen (k₁ + s) - s := by
        have := al.r_lt (k₁ + s); omega
      rw [hseg, h0m, hreq, branchB_suffix_stable (Nat.le_add_left s k₁) hns]
    · rw [if_neg hns]
      set m := n - s + 1
      obtain ⟨_, h1m, hsm⟩ := hstab m
      have hlt : n - s < blockLen (k₁ + m) :=
        lt_of_lt_of_le (lt_blockLen (n - s)) (blockLen_mono (by omega))
      have hseg := al.seg1 (k₁ + m) (n - s) hlt
      rw [hsm, show s + (n - s) = n by omega, h1m] at hseg
      rw [hseg, omegaStar_eq_blockSym hlt]
  | D =>
    exfalso
    have ht0p := al.t0_parent k₀
    change al.t0 k₀ = childTag (al.t0 k₁) k₀ _ at ht0p
    rw [ht, childTag] at ht0p
    have hAB0 : al.t0 k₀ = BlockTag.A ∨ al.t0 k₀ = BlockTag.B := by
      split_ifs at ht0p
      · exact Or.inl ht0p
      · exact Or.inr ht0p
    obtain ⟨_, _, _, _, h0u, _⟩ := hAB_case k₀ le_rfl hAB0
    rcases hAB0 with h0 | h0 <;> rw [h0, ht] at h0u <;> cases h0u

/-- Exact characterization and three-branch decomposition of `genericPoints shiftMap mu`:
it coincides with the grand orbit of `omegaPoint`, with the single-observable mid-window set,
and with the disjoint union of the forward orbit `{shiftMap^[r] omegaPoint : r >= 0}` and the
two backward rays `{branchPointA s : s >= 1}` and `{branchPointB s : s >= 1}`. -/
theorem genericPoints_mu_exact :
    genericPoints shiftMap mu = grandOrbit shiftMap omegaPoint ∧
    genericPoints shiftMap mu =
      {x : Subshift | ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
        (2 / 5 : ℝ) < birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x ∧
        birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x < 3 / 5} ∧
    genericPoints shiftMap mu =
      range (fun r : ℕ => shiftMap^[r] omegaPoint) ∪
      range (fun s : ℕ => branchPointA (s + 1)) ∪
      range (fun s : ℕ => branchPointB (s + 1)) ∧
    Disjoint (range (fun r : ℕ => shiftMap^[r] omegaPoint))
      (range (fun s : ℕ => branchPointA (s + 1))) ∧
    Disjoint (range (fun r : ℕ => shiftMap^[r] omegaPoint))
      (range (fun s : ℕ => branchPointB (s + 1))) ∧
    Disjoint (range (fun s : ℕ => branchPointA (s + 1)))
      (range (fun s : ℕ => branchPointB (s + 1))) ∧
    Function.Injective (fun r : ℕ => shiftMap^[r] omegaPoint) ∧
    Function.Injective (fun s : ℕ => branchPointA (s + 1)) ∧
    Function.Injective (fun s : ℕ => branchPointB (s + 1)) ∧
    shiftMap ⁻¹' {omegaPoint} = {branchPointA 1, branchPointB 1} ∧
    branchPointA 1 ≠ branchPointB 1 := by
  have _ : CompactSpace Subshift := subshift_compactSpace
  let fwd := range (fun r : ℕ => shiftMap^[r] omegaPoint)
  let rayA := range (fun s : ℕ => branchPointA (s + 1))
  let rayB := range (fun s : ℕ => branchPointB (s + 1))
  let midSet : Set Subshift := {x : Subshift | ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    (2 / 5 : ℝ) < birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x ∧
    birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x < 3 / 5}
  have hgrand_sub_gen : grandOrbit shiftMap omegaPoint ⊆ genericPoints shiftMap mu := by
    rintro x ⟨s, r, hsr⟩
    have hr : shiftMap^[r] omegaPoint ∈ genericPoints shiftMap mu :=
      (genericPoints_iterate_iff shiftMap mu r omegaPoint).mpr omegaPoint_mem_genericPoints_mu
    rw [← hsr] at hr
    exact (genericPoints_iterate_iff shiftMap mu s x).mp hr
  have hgen_sub_mid : genericPoints shiftMap mu ⊆ midSet := by
    intro x hx
    have ht := hx oneObs
    rw [convexMix_invariant_and_oneObs.2.2.2.2.2.2.1] at ht
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht (1 / 10) (by norm_num)
    refine ⟨K, fun N hN => ?_⟩
    have hlt : |birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x - 1 / 2| < 1 / 10 := by
      simpa [Real.dist_eq] using hK N hN
    rw [abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩
  have hmid_sub_three : midSet ⊆ fwd ∪ rayA ∪ rayB := by
    rintro x ⟨K, hK⟩
    have hmw : hasMidWindow x (4 * K) := fun N hN => hK N (by
      have := lt_blockLen (4 * K); omega)
    rcases midWindow_implies_three_branches hmw with ⟨r, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact Or.inl (Or.inl ⟨r, rfl⟩)
    · exact Or.inl (Or.inr ⟨s - 1, by dsimp only; rw [Nat.sub_add_cancel hs]⟩)
    · exact Or.inr ⟨s - 1, by dsimp only; rw [Nat.sub_add_cancel hs]⟩
  have hthree_sub_grand : fwd ∪ rayA ∪ rayB ⊆ grandOrbit shiftMap omegaPoint := by
    rintro x ((⟨r, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
    · exact ⟨0, r, rfl⟩
    · exact ⟨s + 1, 0, branchPointA_iterate (s + 1)⟩
    · exact ⟨s + 1, 0, branchPointB_iterate (s + 1)⟩
  have h1 : genericPoints shiftMap mu = grandOrbit shiftMap omegaPoint :=
    Subset.antisymm ((hgen_sub_mid.trans hmid_sub_three).trans hthree_sub_grand) hgrand_sub_gen
  have h2 : genericPoints shiftMap mu = midSet :=
    Subset.antisymm hgen_sub_mid ((hmid_sub_three.trans hthree_sub_grand).trans hgrand_sub_gen)
  have h3 : genericPoints shiftMap mu = fwd ∪ rayA ∪ rayB :=
    Subset.antisymm (hgen_sub_mid.trans hmid_sub_three) (hthree_sub_grand.trans hgrand_sub_gen)
  have hdisjFA : Disjoint fwd rayA := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, rfl⟩ ⟨s, heq⟩
    have hper : shiftMap^[s + 1 + r] omegaPoint = omegaPoint := by
      dsimp only at heq; rw [Function.iterate_add_apply, ← heq, branchPointA_iterate]
    exact subshift_not_periodic omegaPoint (by omega) hper
  have hdisjFB : Disjoint fwd rayB := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, rfl⟩ ⟨s, heq⟩
    have hper : shiftMap^[s + 1 + r] omegaPoint = omegaPoint := by
      dsimp only at heq; rw [Function.iterate_add_apply, ← heq, branchPointB_iterate]
    exact subshift_not_periodic omegaPoint (by omega) hper
  have hbitA : ∀ s : ℕ, (branchPointA (s + 1)).1 s = false := fun s => by
    change branchSeqA (s + 1) s = false
    unfold branchSeqA
    rw [if_pos (Nat.lt_succ_self s),
      show blockLen (s + 1) - (s + 1) + s = blockLen (s + 1) - 1 by
        have := lt_blockLen (s + 1); omega]
    exact blockSym_A_last (s + 1)
  have hbitB : ∀ s : ℕ, (branchPointB (s + 1)).1 s = true := fun s => by
    change branchSeqB (s + 1) s = true
    unfold branchSeqB
    rw [if_pos (Nat.lt_succ_self s),
      show blockLen (s + 1) - (s + 1) + s = blockLen (s + 1) - 1 by
        have := lt_blockLen (s + 1); omega]
    exact blockSym_B_last (s + 1)
  have hdisjAB : Disjoint rayA rayB := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, heq⟩
    rcases lt_trichotomy a b with h | rfl | h
    · have hper : shiftMap^[b - a] omegaPoint = omegaPoint := by
        have h1 : shiftMap^[b + 1] (branchPointA (a + 1)) = omegaPoint := by
          dsimp only at heq; rw [← heq, branchPointB_iterate]
        rw [show b + 1 = (b - a) + (a + 1) by omega, Function.iterate_add_apply,
          branchPointA_iterate] at h1
        exact h1
      exact subshift_not_periodic omegaPoint (by omega) hper
    · have hb := congrFun (congrArg Subtype.val heq) a
      rw [hbitB a, hbitA a] at hb
      exact Bool.false_ne_true hb.symm
    · have hper : shiftMap^[a - b] omegaPoint = omegaPoint := by
        have h1 : shiftMap^[a + 1] (branchPointB (b + 1)) = omegaPoint := by
          dsimp only at heq; rw [heq, branchPointA_iterate]
        rw [show a + 1 = (a - b) + (b + 1) by omega, Function.iterate_add_apply,
          branchPointB_iterate] at h1
        exact h1
      exact subshift_not_periodic omegaPoint (by omega) hper
  have hinjF : Function.Injective (fun r : ℕ => shiftMap^[r] omegaPoint) :=
    shiftMap_iterate_injective omegaPoint
  have hinjA : Function.Injective (fun s : ℕ => branchPointA (s + 1)) := by
    intro a b hab
    change branchPointA (a + 1) = branchPointA (b + 1) at hab
    rcases lt_trichotomy a b with h | rfl | h
    · exfalso
      have h1 : shiftMap^[b + 1] (branchPointA (a + 1)) = omegaPoint := by
        rw [hab, branchPointA_iterate]
      rw [show b + 1 = (b - a) + (a + 1) by omega, Function.iterate_add_apply,
        branchPointA_iterate] at h1
      exact subshift_not_periodic omegaPoint (by omega) h1
    · rfl
    · exfalso
      have h1 : shiftMap^[a + 1] (branchPointA (b + 1)) = omegaPoint := by
        rw [← hab, branchPointA_iterate]
      rw [show a + 1 = (a - b) + (b + 1) by omega, Function.iterate_add_apply,
        branchPointA_iterate] at h1
      exact subshift_not_periodic omegaPoint (by omega) h1
  have hinjB : Function.Injective (fun s : ℕ => branchPointB (s + 1)) := by
    intro a b hab
    change branchPointB (a + 1) = branchPointB (b + 1) at hab
    rcases lt_trichotomy a b with h | rfl | h
    · exfalso
      have h1 : shiftMap^[b + 1] (branchPointB (a + 1)) = omegaPoint := by
        rw [hab, branchPointB_iterate]
      rw [show b + 1 = (b - a) + (a + 1) by omega, Function.iterate_add_apply,
        branchPointB_iterate] at h1
      exact subshift_not_periodic omegaPoint (by omega) h1
    · rfl
    · exfalso
      have h1 : shiftMap^[a + 1] (branchPointB (b + 1)) = omegaPoint := by
        rw [← hab, branchPointB_iterate]
      rw [show a + 1 = (a - b) + (b + 1) by omega, Function.iterate_add_apply,
        branchPointB_iterate] at h1
      exact subshift_not_periodic omegaPoint (by omega) h1
  have hpre : shiftMap ⁻¹' {omegaPoint} = {branchPointA 1, branchPointB 1} := by
    ext x
    simp only [Set.mem_preimage, mem_singleton_iff, mem_insert_iff]
    constructor
    · intro hx
      have hmem : x ∈ fwd ∪ rayA ∪ rayB := by
        rw [← h3, h1]; exact ⟨1, 0, hx⟩
      rcases hmem with (⟨r, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩
      · exfalso
        have hper : shiftMap^[r + 1] omegaPoint = omegaPoint := by
          rw [Function.iterate_succ_apply']; exact hx
        exact subshift_not_periodic omegaPoint (by omega) hper
      · left
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · rfl
        · exfalso
          have h1 : shiftMap^[s + 1] (branchPointA (s + 1)) = omegaPoint :=
            branchPointA_iterate (s + 1)
          rw [Function.iterate_succ_apply, hx] at h1
          exact subshift_not_periodic omegaPoint hs h1
      · right
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · rfl
        · exfalso
          have h1 : shiftMap^[s + 1] (branchPointB (s + 1)) = omegaPoint :=
            branchPointB_iterate (s + 1)
          rw [Function.iterate_succ_apply, hx] at h1
          exact subshift_not_periodic omegaPoint hs h1
    · rintro (rfl | rfl)
      · exact branchPointA_iterate 1
      · exact branchPointB_iterate 1
  have hne1 : branchPointA 1 ≠ branchPointB 1 := fun h => by
    have hb := congrFun (congrArg Subtype.val h) 0
    rw [hbitA 0, hbitB 0] at hb
    exact Bool.false_ne_true hb
  exact ⟨h1, h2, h3, hdisjFA, hdisjFB, hdisjAB, hinjF, hinjA, hinjB, hpre, hne1⟩

private theorem invariant_measure_singleton_zero {ν : Measure Subshift}
    (hν : IsInvariantProb shiftMap ν) (z : Subshift) : ν {z} = 0 := by
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let _ : MetricSpace Subshift := @Subtype.metricSpace (ℕ → Bool) subshiftSet ms0
  have _ : IsProbabilityMeasure ν := hν.1
  have hmeasT : Measurable shiftMap := shiftMap_continuous.measurable
  have hpre_eq : ∀ n : ℕ, ν (shiftMap^[n] ⁻¹' {z}) = ν {z} := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have h1 : shiftMap^[m + 1] ⁻¹' {z} = shiftMap ⁻¹' (shiftMap^[m] ⁻¹' {z}) := by
        ext y; simp
      have hm_set : MeasurableSet (shiftMap^[m] ⁻¹' {z}) :=
        (measurableSet_singleton z).preimage (hmeasT.iterate m)
      rw [h1, ← Measure.map_apply hmeasT hm_set, hν.2, ih]
  have hdisj : Pairwise fun a b : ℕ => Disjoint (shiftMap^[a] ⁻¹' {z}) (shiftMap^[b] ⁻¹' {z}) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro y hya hyb
    simp only [Set.mem_preimage, mem_singleton_iff] at hya hyb
    rcases lt_trichotomy a b with h | rfl | h
    · have hper : shiftMap^[b - a] z = z := by
        calc shiftMap^[b - a] z = shiftMap^[b - a] (shiftMap^[a] y) := by rw [hya]
          _ = shiftMap^[b] y := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
          _ = z := hyb
      exact subshift_not_periodic z (Nat.sub_pos_of_lt h) hper
    · exact hab rfl
    · have hper : shiftMap^[a - b] z = z := by
        calc shiftMap^[a - b] z = shiftMap^[a - b] (shiftMap^[b] y) := by rw [hyb]
          _ = shiftMap^[a] y := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
          _ = z := hya
      exact subshift_not_periodic z (Nat.sub_pos_of_lt h) hper
  have hsum_le : ∀ M : ℕ, (M : ENNReal) * ν {z} ≤ 1 := by
    intro M
    have h1 : ∑ n ∈ Finset.range M, ν (shiftMap^[n] ⁻¹' {z}) =
        ν (⋃ n ∈ Finset.range M, shiftMap^[n] ⁻¹' {z}) :=
      (measure_biUnion_finset (fun a _ b _ hab => hdisj hab)
        (fun n _ => (measurableSet_singleton z).preimage (hmeasT.iterate n))).symm
    calc (M : ENNReal) * ν {z} = ∑ n ∈ Finset.range M, ν (shiftMap^[n] ⁻¹' {z}) := by
          simp [hpre_eq]
      _ = ν (⋃ n ∈ Finset.range M, shiftMap^[n] ⁻¹' {z}) := h1
      _ ≤ ν univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  by_contra hne
  have hpos : 0 < (ν {z}).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top ν {z})
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (ν {z}).toReal)
  have hle_real : (M : ℝ) * (ν {z}).toReal ≤ 1 := by
    have h0 := ENNReal.toReal_mono ENNReal.one_ne_top (hsum_le M)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h0
  have hgt : 1 < (M : ℝ) * (ν {z}).toReal := by
    have := mul_lt_mul_of_pos_right hM hpos
    rwa [one_div_mul_cancel hpos.ne'] at this
  linarith

/-- The generic set `genericPoints shiftMap mu` is countably infinite, `F_sigma`, not `G_delta`,
and of measure zero for every shift-invariant Borel probability measure (hence `mu` is not
ergodic). -/
theorem genericPoints_mu_fsigma_not_gdelta :
    IsFSigma (genericPoints shiftMap mu) ∧
    ¬ IsGδ (genericPoints shiftMap mu) ∧
    (genericPoints shiftMap mu).Countable ∧
    (genericPoints shiftMap mu).Infinite ∧
    (∀ ν : Measure Subshift, IsInvariantProb shiftMap ν → ν (genericPoints shiftMap mu) = 0) ∧
    ¬ Ergodic shiftMap mu := by
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let _ : MetricSpace Subshift := @Subtype.metricSpace (ℕ → Bool) subshiftSet ms0
  have _ : CompactSpace Subshift := subshift_compactSpace
  have h3 := genericPoints_mu_exact.2.2.1
  have hcnt : (genericPoints shiftMap mu).Countable := by
    rw [h3]
    exact ((countable_range _).union (countable_range _)).union (countable_range _)
  have hinf : (genericPoints shiftMap mu).Infinite :=
    (infinite_range_of_injective genericPoints_mu_exact.2.2.2.2.2.2.1).mono
      (by rw [h3]; exact subset_union_of_subset_left subset_union_left _)
  have hne : (genericPoints shiftMap mu).Nonempty := ⟨omegaPoint, omegaPoint_mem_genericPoints_mu⟩
  obtain ⟨enum, henum⟩ := hcnt.exists_eq_range hne
  have hF : IsFSigma (genericPoints shiftMap mu) :=
    ⟨fun n => {enum n}, fun _ => isClosed_singleton, by
      rw [henum]; ext x; simp [eq_comm]⟩
  have hnotG : ¬ IsGδ (genericPoints shiftMap mu) := by
    intro hG
    rcases (genericPoints_isGDelta_iff shiftMap_continuous shiftMap_isMinimal mu).mp hG with he | hu
    · exact hne.ne_empty he
    · have hA_one := convexMix_invariant_and_oneObs.2.2.2.2.1
      have hMu_one := convexMix_invariant_and_oneObs.2.2.2.2.2.2.1
      have heq : muA = mu :=
        (genericPoints_low_borel_and_uniqueErgodicity shiftMap_continuous shiftMap_isMinimal
          convexMix_invariant_and_oneObs.2.2.1).2.2.mp hu ⟨omegaPoint⟩ muA
          convexMix_invariant_and_oneObs.1
      rw [heq, hMu_one] at hA_one
      linarith [alphaInf_properties.2.2.2]
  have hnull : ∀ ν : Measure Subshift, IsInvariantProb shiftMap ν →
      ν (genericPoints shiftMap mu) = 0 := fun ν hν =>
    by rw [henum, ← Set.iUnion_singleton_eq_range]; exact measure_iUnion_null fun n =>
      invariant_measure_singleton_zero hν (enum n)
  have hnotErg : ¬ Ergodic shiftMap mu := fun herg => by
    have _ : IsProbabilityMeasure mu := convexMix_invariant_and_oneObs.2.2.1.1
    have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
    have h1 := (ergodic_ae_mem_genericPoints shiftMap_continuous mu herg).2
    rw [hnull mu convexMix_invariant_and_oneObs.2.2.1] at h1
    exact zero_ne_one h1
  exact ⟨hF, hnotG, hcnt, hinf, hnull, hnotErg⟩

/-- Main theorem (affirmative resolution of MathOverflow 481312): there exists a minimal compact
metric dynamical system `(X, T)` with a `T`-invariant Borel probability measure `mu` such that
`genericPoints T mu` is `F_sigma` and not `G_delta`. -/
theorem exists_minimal_genericPoints_isFSigma_not_isGDelta :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X → X) (μ : Measure X),
        Continuous T ∧ IsMinimalSystem T ∧ IsProbabilityMeasure μ ∧ μ.map T = μ ∧
        IsFSigma (genericPoints T μ) ∧ ¬ IsGδ (genericPoints T μ) := by
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let ms : MetricSpace Subshift := @Subtype.metricSpace (ℕ → Bool) subshiftSet ms0
  refine ⟨Subshift, ms, subshift_compactSpace, inferInstance, Subtype.borelSpace subshiftSet,
    shiftMap, mu, shiftMap_continuous, shiftMap_isMinimal,
    convexMix_invariant_and_oneObs.2.2.1.1, convexMix_invariant_and_oneObs.2.2.1.2,
    genericPoints_mu_fsigma_not_gdelta.1, genericPoints_mu_fsigma_not_gdelta.2.1⟩

end GrandOrbitProof

section ChoquetAndSpectrum

open scoped ENNReal
open Filter Finset MeasureTheory Set Topology

private theorem alphaSeq_mono : Monotone alphaSeq := fun a b hab => by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hrec := alphaSeq_rec m
    have hmp : (0 : ℝ) < (multParam m : ℝ) := Nat.cast_pos.mpr (multParam_pos m)
    have hb := (alphaSeq_bounds m).2.1
    generalize (multParam m : ℝ) = M at hrec hmp
    have hpos : 0 < 1 - 2 * alphaSeq m := by linarith
    have hm : 0 < 3 / (2 * M) := div_pos (by norm_num) (mul_pos (by norm_num) hmp)
    have hlt : (1 - 3 / (2 * M)) * (1 - 2 * alphaSeq m) < 1 * (1 - 2 * alphaSeq m) :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    linarith

private theorem alphaSeq_step_le (r : ℕ) :
    alphaSeq (r + 1) - alphaSeq r ≤ 3 / (4 * (multParam r : ℝ)) := by
  have hrec := alphaSeq_rec r
  have h0 := (alphaSeq_bounds r).1
  have hmp : (0 : ℝ) < (multParam r : ℝ) := Nat.cast_pos.mpr (multParam_pos r)
  generalize (multParam r : ℝ) = M at hrec hmp ⊢
  have h1 : 2 * (alphaSeq (r + 1) - alphaSeq r) = (3 / (2 * M)) * (1 - 2 * alphaSeq r) := by
    linarith
  have h2 : (3 / (2 * M)) * (1 - 2 * alphaSeq r) ≤ (3 / (2 * M)) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) (by linarith))
  have h3 : (3 / (2 * M)) * 1 = 2 * (3 / (4 * M)) := by ring
  linarith

private theorem alphaSeq_approx_alphaInf (k : ℕ) :
    alphaSeq k ≤ alphaInf ∧ alphaInf - alphaSeq k ≤ 1 / (multParam k : ℝ) := by
  have hle : alphaSeq k ≤ alphaInf := by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp alphaInf_properties.1
      (alphaSeq k - alphaInf) (sub_pos.mpr hlt)
    have h0 := hN (max k N) (le_max_right k N)
    rw [Real.dist_eq, abs_lt] at h0
    linarith [alphaSeq_mono (le_max_left k N), h0.2]
  have hpow : ∀ s : ℕ, 3 / (4 * (multParam (k + s) : ℝ)) =
      (3 / (4 * (multParam k : ℝ))) * (1 / 4 : ℝ) ^ s := fun s => by
    have hnat : multParam (k + s) = multParam k * 4 ^ s := by
      unfold multParam; rw [show k + s + 2 = (k + 2) + s by omega, pow_add]
    have hcast : (multParam (k + s) : ℝ) = (multParam k : ℝ) * (4 : ℝ) ^ s := by
      rw [hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcast, one_div_pow]
    generalize (multParam k : ℝ) = M; ring
  have hbound : ∀ n : ℕ, alphaSeq (k + n) - alphaSeq k ≤ 1 / (multParam k : ℝ) := fun n => by
    have hstep : ∀ m : ℕ, alphaSeq (k + m) - alphaSeq k ≤
        (3 / (4 * (multParam k : ℝ))) * (1 - (1 / 4 : ℝ) ^ m) * (4 / 3) := by
      intro m; induction m with
      | zero => simp
      | succ s ih =>
        have hinc := alphaSeq_step_le (k + s)
        rw [hpow s] at hinc
        rw [← Nat.add_assoc]
        have hpos : (0 : ℝ) ≤ (multParam k : ℝ) := Nat.cast_nonneg _
        generalize (multParam k : ℝ) = M at ih hinc hpos ⊢
        have hnext : (3 / (4 * M)) * (1 - (1 / 4 : ℝ) ^ s) * (4 / 3) +
            (3 / (4 * M)) * (1 / 4 : ℝ) ^ s =
            (3 / (4 * M)) * (1 - (1 / 4 : ℝ) ^ (s + 1)) * (4 / 3) := by
          rw [pow_succ]; ring
        linarith
    have hs := hstep n
    have hp0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := pow_nonneg (by norm_num) n
    have hM0 : (0 : ℝ) ≤ (multParam k : ℝ) := Nat.cast_nonneg _
    generalize (multParam k : ℝ) = M at hs hM0 ⊢
    have hc : (0 : ℝ) ≤ 1 / M := div_nonneg (by norm_num) hM0
    have hrw : (3 / (4 * M)) * (1 - (1 / 4 : ℝ) ^ n) * (4 / 3) =
        (1 / M) - (1 / M) * (1 / 4 : ℝ) ^ n := by ring
    nlinarith
  refine ⟨hle, ?_⟩
  by_contra hgt; rw [not_le] at hgt
  have hpos : 0 < (alphaInf - alphaSeq k) - 1 / (multParam k : ℝ) := sub_pos.mpr hgt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp alphaInf_properties.1 _ hpos
  have h1 := hN (k + N) (Nat.le_add_left N k)
  have h2 := hbound N
  generalize (multParam k : ℝ) = M at h1 h2 hpos
  rw [Real.dist_eq, abs_lt] at h1
  linarith

private theorem wordCount_cells_bound (L : ℕ) (u : Fin L → Bool) (f : ℕ → Bool)
    (k : ℕ) (tg : BlockTag) (rem0 R : ℕ) (badSet : Finset ℕ) (hsub : badSet ⊆ range R)
    (hLk : L ≤ blockLen k)
    (hgood : ∀ s < R, s ∉ badSet → ∀ i < blockLen k, f (rem0 + s * blockLen k + i) =
      blockSym k tg i) :
    |(wordCount L u f rem0 (R * blockLen k) : ℝ) -
      (R : ℝ) * (blockLen k : ℝ) * blockFreq L u k tg| ≤
      (badSet.card : ℝ) * (blockLen k : ℝ) + (R : ℝ) * (L : ℝ) := by
  let p := blockLen k
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
  have hdec : ∀ m : ℕ, m ≤ R →
      |(wordCount L u f rem0 (m * p) : ℝ) - (m : ℝ) * (p : ℝ) * blockFreq L u k tg| ≤
        ((badSet.filter (· < m)).card : ℝ) * (p : ℝ) + (m : ℝ) * (L : ℝ) := by
    intro m; induction m with
    | zero => intro _; simp [wordCount]
    | succ s ihs =>
      intro hs
      have hih := ihs (Nat.le_of_succ_le hs)
      have hsp : wordCount L u f rem0 ((s + 1) * p) =
          wordCount L u f rem0 (s * p) + wordCount L u f (rem0 + s * p) p := by
        rw [show (s + 1) * p = s * p + p by ring, wordCount_add]
      have hfilt : ((badSet.filter (· < s + 1)).card : ℝ) =
          ((badSet.filter (· < s)).card : ℝ) + (if s ∈ badSet then (1 : ℝ) else 0) := by
        have heq : badSet.filter (· < s + 1) =
            if s ∈ badSet then insert s (badSet.filter (· < s)) else badSet.filter (· < s) := by
          ext j; by_cases hsb : s ∈ badSet <;>
            simp only [hsb, ↓reduceIte, mem_filter, Finset.mem_insert]
          · exact ⟨fun ⟨hj, hlt⟩ => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt)).elim
              (fun h => Or.inr ⟨hj, h⟩) Or.inl,
              fun h => h.elim (fun hjs => by rw [hjs]; exact ⟨hsb, Nat.lt_succ_self s⟩)
                fun ⟨hj, hlt⟩ => ⟨hj, lt_trans hlt (Nat.lt_succ_self s)⟩⟩
          · exact ⟨fun ⟨hj, hlt⟩ => ⟨hj, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt)
              fun h => hsb (h ▸ hj)⟩, fun ⟨hj, hlt⟩ => ⟨hj, lt_trans hlt (Nat.lt_succ_self s)⟩⟩
        rw [heq]; by_cases hsb : s ∈ badSet
        · have hnm : s ∉ badSet.filter (· < s) := fun h => (lt_irrefl s) (mem_filter.mp h).2
          rw [if_pos hsb, if_pos hsb, card_insert_of_notMem hnm, Nat.cast_succ]
        · rw [if_neg hsb, if_neg hsb, add_zero]
      have hone : |(wordCount L u f (rem0 + s * p) p : ℝ) - (p : ℝ) * blockFreq L u k tg| ≤
          (if s ∈ badSet then (1 : ℝ) else 0) * (p : ℝ) + (L : ℝ) := by
        by_cases hsb : s ∈ badSet
        · rw [if_pos hsb, one_mul, abs_le]
          have hw0 : (0 : ℝ) ≤ (wordCount L u f (rem0 + s * p) p : ℝ) := Nat.cast_nonneg _
          have hw2 : (wordCount L u f (rem0 + s * p) p : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast wordCount_le L u f _ p
          have hbf := blockFreq_in_Icc L u k tg
          have hb0 : 0 ≤ (p : ℝ) * blockFreq L u k tg := mul_nonneg hp.le hbf.1
          have hb2 : (p : ℝ) * blockFreq L u k tg ≤ (p : ℝ) :=
            (mul_le_mul_of_nonneg_left hbf.2 hp.le).trans_eq (mul_one _)
          have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          exact ⟨by linarith, by linarith⟩
        · rw [if_neg hsb, zero_mul, zero_add]
          have hwsp : wordCount L u f (rem0 + s * p) p =
              wordCount L u f (rem0 + s * p) (p - L) +
              wordCount L u f (rem0 + s * p + (p - L)) L := by
            have h0 := wordCount_add L u f (rem0 + s * p) (p - L) L
            rwa [Nat.sub_add_cancel hLk] at h0
          have hmain : wordCount L u f (rem0 + s * p) (p - L) =
              wordCount L u (blockSym k tg) 0 (p - L) :=
            wordCount_congr L u fun i hi => by
              rw [zero_add, hgood s hs hsb i (by omega)]
          have hpf : (p : ℝ) * blockFreq L u k tg =
              (wordCount L u (blockSym k tg) 0 (p - L) : ℝ) := by
            unfold blockFreq; exact mul_div_cancel₀ _ hp.ne'
          rw [hwsp, hmain, hpf, Nat.cast_add, add_sub_cancel_left,
            abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast wordCount_le L u f _ L
      rw [hsp, Nat.cast_add, Nat.cast_succ, hfilt]
      set e1 := (wordCount L u f rem0 (s * p) : ℝ) - (s : ℝ) * (p : ℝ) * blockFreq L u k tg
      set e2 := (wordCount L u f (rem0 + s * p) p : ℝ) - (p : ℝ) * blockFreq L u k tg
      rw [show (wordCount L u f rem0 (s * p) : ℝ) + (wordCount L u f (rem0 + s * p) p : ℝ) -
        ((s : ℝ) + 1) * (p : ℝ) * blockFreq L u k tg = e1 + e2 by dsimp [e1, e2]; ring]
      linarith [abs_add_le e1 e2]
  have hR := hdec R le_rfl
  rwa [filter_true_of_mem fun j hj => mem_range.mp (hsub hj)] at hR

private theorem extreme_badSet_bound (isB : Bool) (k rem0 R N : ℕ) (x : Subshift) (η : ℝ)
    (hη : 0 < η) (hη32 : η ≤ 1 / 32) (hmk_lt : 1 / (multParam k : ℝ) < η)
    (hN_split : N = rem0 + R * blockLen k + (N - rem0) % blockLen k)
    (hRp1 : (N : ℝ) - 2 * (blockLen k : ℝ) ≤ (R : ℝ) * (blockLen k : ℝ))
    (hpN : (blockLen k : ℝ) < η * (N : ℝ)) (hNreal : (0 : ℝ) < (N : ℝ))
    (hba : if isB then 1 - alphaInf - η < birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x
      else birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x < alphaInf + η)
    (badSet : Finset ℕ) (hsub : badSet ⊆ range R)
    (htile : ∀ j ∈ range R, ∃ t : BlockTag,
      onesIn x.1 (rem0 + j * blockLen k) (blockLen k) = blockOnes k t ∧
      (j ∈ badSet ↔ t ≠ if isB then BlockTag.B else BlockTag.A)) :
    (badSet.card : ℝ) * (blockLen k : ℝ) ≤ 9 * η * (N : ℝ) := by
  set p : ℕ := blockLen k
  let tg : BlockTag := if isB then BlockTag.B else BlockTag.A
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
  let score : ℕ → ℝ := fun o => if isB then (p : ℝ) - (o : ℝ) else (o : ℝ)
  obtain ⟨hAB, hC, hD⟩ := blockOnes_symm_and_half k
  have hABr : (blockOnes k BlockTag.A : ℝ) + (blockOnes k BlockTag.B : ℝ) = (p : ℝ) := by
    exact_mod_cast hAB
  have hCr : 2 * (blockOnes k BlockTag.C : ℝ) = (p : ℝ) := by exact_mod_cast hC
  have hDr : 2 * (blockOnes k BlockTag.D : ℝ) = (p : ℝ) := by exact_mod_cast hD
  have hAeq : (blockOnes k BlockTag.A : ℝ) = alphaSeq k * (p : ℝ) := by
    unfold alphaSeq; exact (div_mul_cancel₀ _ hp_real.ne').symm
  have hAle : (blockOnes k BlockTag.A : ℝ) ≤ (p : ℝ) / 16 := by
    linarith [mul_lt_mul_of_pos_right (alphaSeq_bounds k).2.1 hp_real]
  have hsubα : alphaInf - alphaSeq k < η := lt_of_le_of_lt (alphaSeq_approx_alphaInf k).2 hmk_lt
  have hαlt : alphaInf < 1 / 16 := alphaInf_properties.2.2.2
  have hcell_sc : ∀ j ∈ range R,
      (alphaInf - η) * (p : ℝ) + (if j ∈ badSet then (1 / 3 : ℝ) * (p : ℝ) else 0) ≤
        score (onesIn x.1 (rem0 + j * p) p) := fun j hj => by
    obtain ⟨t, heq, hbt⟩ := htile j hj; rw [heq]
    by_cases hb : j ∈ badSet
    · rw [if_pos hb]; have hne : t ≠ tg := hbt.mp hb
      have hhalf : (p : ℝ) / 2 ≤ score (blockOnes k t) := by
        cases isB <;> cases ht : t <;>
          simp only [tg, score, ↓reduceIte, Bool.false_eq_true] at hne ⊢ <;>
          first | exact False.elim (hne ht) | linarith
      linarith [mul_le_mul_of_nonneg_right
        (show alphaInf - η + 1 / 3 ≤ 1 / 2 by linarith) hp_real.le]
    · rw [if_neg hb, add_zero]
      have heqt : t = tg := by by_contra hne; exact hb (hbt.mpr hne)
      have hsc_val : score (blockOnes k tg) = alphaSeq k * (p : ℝ) := by
        cases isB <;> simp only [score, tg, Bool.false_eq_true, ↓reduceIte] <;> linarith
      rw [heqt, hsc_val]; exact mul_le_mul_of_nonneg_right (by linarith) hp_real.le
  have hsp : onesIn x.1 0 N = onesIn x.1 0 rem0 + onesIn x.1 rem0 (R * p) +
      onesIn x.1 (rem0 + R * p) ((N - rem0) % p) := by
    conv_lhs => rw [hN_split]
    rw [Nat.add_assoc rem0, onesIn_add, onesIn_add, zero_add, ← Nat.add_assoc]
  have hsum_sc : ∑ j ∈ range R, score (onesIn x.1 (rem0 + j * p) p) <
      (alphaInf + η) * (N : ℝ) := by
    have hslot : (∑ j ∈ range R, (onesIn x.1 (rem0 + j * p) p : ℝ)) =
        (onesIn x.1 rem0 (R * p) : ℝ) := by rw [onesIn_slots, Nat.cast_sum]
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, birkhoffAverage_oneObs_eq,
        div_lt_iff₀ hNreal] at hba
      have hle : (onesIn x.1 rem0 (R * p) : ℝ) ≤ (onesIn x.1 0 N : ℝ) := by
        exact_mod_cast (by omega : onesIn x.1 rem0 (R * p) ≤ onesIn x.1 0 N)
      simp only [score, Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [↓reduceIte, birkhoffAverage_oneObs_eq, lt_div_iff₀ hNreal] at hba
      have h1 := onesIn_le x.1 0 rem0
      have h2 := onesIn_le x.1 (rem0 + R * p) ((N - rem0) % p)
      have hc : (onesIn x.1 0 N : ℝ) + (R : ℝ) * (p : ℝ) ≤
          (onesIn x.1 rem0 (R * p) : ℝ) + (N : ℝ) := by
        exact_mod_cast (by omega : onesIn x.1 0 N + R * p ≤ onesIn x.1 rem0 (R * p) + N)
      simp only [score, ↓reduceIte, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; linarith
  have hsum_lb := sum_le_sum hcell_sc
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter, filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hsub, sum_const, nsmul_eq_mul] at hsum_lb
  have hnn : 0 ≤ alphaInf - η := by linarith [alphaInf_properties.2.2.1]
  have h1 := mul_le_mul_of_nonneg_right hRp1 hnn
  have h2 := mul_le_mul_of_nonneg_left (show alphaInf - η ≤ 1 / 16 by linarith) hp_real.le
  linarith

private theorem extreme_wordCount_tot (L : ℕ) (u : Fin L → Bool) (f : ℕ → Bool)
    (tg : BlockTag) (htg : tg = BlockTag.A ∨ tg = BlockTag.B) (k rem0 R N : ℕ) (η : ℝ)
    (hη : 0 < η) (hLk : L ≤ blockLen k) (hrem0 : rem0 ≤ blockLen k)
    (hmk_lt : 1 / (multParam k : ℝ) < η) (hLp : (L : ℝ) ≤ η * (blockLen k : ℝ))
    (hpN : (blockLen k : ℝ) < η * (N : ℝ)) (hNreal : (0 : ℝ) < (N : ℝ))
    (hN_split : N = rem0 + R * blockLen k + (N - rem0) % blockLen k)
    (hRp1 : (N : ℝ) - 2 * (blockLen k : ℝ) ≤ (R : ℝ) * (blockLen k : ℝ))
    (hRp2 : (R : ℝ) * (blockLen k : ℝ) ≤ (N : ℝ)) (badCard : ℝ)
    (hbad : badCard * (blockLen k : ℝ) ≤ 9 * η * (N : ℝ))
    (hcells : |(wordCount L u f rem0 (R * blockLen k) : ℝ) -
      (R : ℝ) * (blockLen k : ℝ) * blockFreq L u k tg| ≤
      badCard * (blockLen k : ℝ) + (R : ℝ) * (L : ℝ)) :
    |(wordCount L u f 0 N : ℝ) - (N : ℝ) * limitFreq L u tg| < 20 * η * (N : ℝ) := by
  set p : ℕ := blockLen k
  set rem1 : ℕ := (N - rem0) % p
  have hsp : wordCount L u f 0 N = wordCount L u f 0 rem0 + wordCount L u f rem0 (R * p) +
      wordCount L u f (rem0 + R * p) rem1 := by
    conv_lhs => rw [hN_split]
    rw [Nat.add_assoc rem0, wordCount_add, wordCount_add, zero_add, ← Nat.add_assoc]
  have hbd0 : (wordCount L u f 0 rem0 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast le_trans (wordCount_le L u f 0 rem0) hrem0
  have hbd1 : (wordCount L u f (rem0 + R * p) rem1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast le_trans (wordCount_le L u f _ rem1) (Nat.mod_lt _ (blockLen_pos k)).le
  have hbf_lim := (limitFreq_AB L u htg).2 k hLk
  have hbf01 := blockFreq_in_Icc L u k tg
  have hRL : (R : ℝ) * (L : ℝ) ≤ η * (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg R)).trans
      (by rw [show (R : ℝ) * (η * (p : ℝ)) = η * ((R : ℝ) * (p : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hRp2 hη.le)
  have hdiff1 : |(wordCount L u f 0 N : ℝ) - (R : ℝ) * (p : ℝ) * blockFreq L u k tg| ≤
      12 * η * (N : ℝ) := by
    rw [hsp, Nat.cast_add, Nat.cast_add]
    set e0 := (wordCount L u f rem0 (R * p) : ℝ) - (R : ℝ) * (p : ℝ) * blockFreq L u k tg
    set er := (wordCount L u f 0 rem0 : ℝ) + (wordCount L u f (rem0 + R * p) rem1 : ℝ)
    have htri := abs_add_le e0 er
    rw [abs_of_nonneg (show 0 ≤ er from add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at htri
    rw [show (wordCount L u f 0 rem0 : ℝ) + (wordCount L u f rem0 (R * p) : ℝ) +
      (wordCount L u f (rem0 + R * p) rem1 : ℝ) - (R : ℝ) * (p : ℝ) * blockFreq L u k tg =
      e0 + er by dsimp [e0, er]; ring]
    linarith
  have hdiff2 : |(R : ℝ) * (p : ℝ) * blockFreq L u k tg - (N : ℝ) * blockFreq L u k tg| ≤
      2 * (p : ℝ) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hbf01.1]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hbf01.2 hbf01.1
      (mul_nonneg (by norm_num) (Nat.cast_nonneg p))).trans_eq (mul_one _)
  have hdiff3 : |(N : ℝ) * blockFreq L u k tg - (N : ℝ) * limitFreq L u tg| <
      6 * η * (N : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos hNreal]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (blockLen_pos k)
    have hLp' : (L : ℝ) / (p : ℝ) ≤ η := (div_le_iff₀ hp_pos).mpr hLp
    generalize (multParam k : ℝ) = Mk at hmk_lt hbf_lim
    have hlt6 : 2 / Mk + 4 * (L : ℝ) / (p : ℝ) < 6 * η := by
      rw [show 2 / Mk = 2 * (1 / Mk) by ring,
        show 4 * (L : ℝ) / (p : ℝ) = 4 * ((L : ℝ) / (p : ℝ)) by ring]; linarith
    exact (mul_lt_mul_of_pos_left (hbf_lim.trans_lt hlt6) hNreal).trans_eq (mul_comm _ _)
  have htri1 := (abs_sub_le ((wordCount L u f 0 N : ℝ))
    ((R : ℝ) * (p : ℝ) * blockFreq L u k tg) ((N : ℝ) * limitFreq L u tg)).trans
    (add_le_add_right (abs_sub_le _ ((N : ℝ) * blockFreq L u k tg) _) _)
  linarith

private theorem extreme_density_mem_genericPoints (isB : Bool) {x : Subshift}
    (hbd : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
      if isB then 1 - alphaInf - η < birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x
      else birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x < alphaInf + η) :
    x ∈ genericPoints shiftMap (if isB then muB else muA) := by
  let tg : BlockTag := if isB then BlockTag.B else BlockTag.A
  have htg : tg = BlockTag.A ∨ tg = BlockTag.B := by cases isB <;> simp [tg]
  have _ : IsProbabilityMeasure (if isB then muB else muA) := by
    cases isB
    · exact convexMix_invariant_and_oneObs.1.1
    · exact convexMix_invariant_and_oneObs.2.1.1
  refine mem_genericPoints_of_cylInd fun L u => ?_
  have hlim_eq : ∫ y, cylInd L u y ∂(if isB then muB else muA) = limitFreq L u tg := by
    cases isB
    · exact muA_spec.2 L u
    · exact muB_spec.2 L u
  rw [hlim_eq, Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 20) (1 / 32)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  obtain ⟨K₀, hK₀⟩ := hbd η hη
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / η)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt ((L : ℝ) / η)
  let k : ℕ := max L (max K₁ K₂)
  set p : ℕ := blockLen k
  have hp_pos : 0 < p := blockLen_pos k
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hLk : L ≤ p := le_trans (le_max_left _ _) (lt_blockLen k).le
  have hmk_pos : (0 : ℝ) < (multParam k : ℝ) := Nat.cast_pos.mpr (multParam_pos k)
  have hmk_lt : 1 / (multParam k : ℝ) < η := by
    have hk1 : (K₁ : ℝ) ≤ (multParam k : ℝ) := Nat.cast_le.mpr
      (le_trans (le_trans (le_max_left K₁ K₂) (le_max_right L _))
        (by
          have h1 : k < 2 ^ k := Nat.lt_two_pow_self
          have h2 : 2 ^ k ≤ 4 ^ (k + 2) :=
            (Nat.pow_le_pow_left (by omega : 2 ≤ 4) k).trans
              (Nat.pow_le_pow_right (by omega : 1 ≤ 4) (by omega))
          exact (h1.trans_le h2).le))
    exact (div_lt_iff₀ hmk_pos).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hη).mp (hK₁.trans_le hk1))
  have hLp_le : (L : ℝ) ≤ η * (p : ℝ) := by
    have hk2 : (K₂ : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr
      (le_trans (le_trans (le_max_right K₁ K₂) (le_max_right L _)) (lt_blockLen k).le)
    exact ((div_lt_iff₀ hη).mp (hK₂.trans_le hk2)).le.trans_eq (mul_comm _ _)
  refine ⟨max (max K₀ 1) (blockLen (k + 1)), fun N hN => ?_⟩
  have hNK : K₀ ≤ N := le_trans (le_trans (le_max_left K₀ 1) (le_max_left _ _)) hN
  have hNreal : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (le_trans (le_max_right K₀ 1) (le_max_left _ _)) hN)
  have hNp1 : blockLen (k + 1) ≤ N := le_trans (le_max_right _ _) hN
  have hpN' : (p : ℝ) < η * (N : ℝ) := by
    have h1 : (multParam k : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
      have hle : multParam k * p ≤ 2 * multParam k * p :=
        Nat.mul_le_mul_right p (by omega)
      exact_mod_cast hle.trans hNp1
    have h2 : (1 : ℝ) < η * (multParam k : ℝ) := (div_lt_iff₀ hmk_pos).mp hmk_lt
    calc (p : ℝ) = 1 * (p : ℝ) := (one_mul _).symm
      _ < (η * (multParam k : ℝ)) * (p : ℝ) := mul_lt_mul_of_pos_right h2 hp_real
      _ = η * ((multParam k : ℝ) * (p : ℝ)) := mul_assoc _ _ _
      _ ≤ η * (N : ℝ) := mul_le_mul_of_nonneg_left h1 hη.le
  have hNp_ge : 2 * p ≤ N :=
    le_trans (Nat.mul_le_mul_right p (by have := multParam_ge k; omega) :
      2 * p ≤ 2 * multParam k * p) hNp1
  obtain ⟨pos, hpos⟩ := (mem_subshiftSet_iff x.1).mp x.2 N
  let q0 : ℕ := pos / p + 1
  let rem0 : ℕ := p - pos % p
  have hpos_add : pos + rem0 = q0 * p := by
    have := Nat.div_add_mod pos p; have := Nat.mod_lt pos hp_pos
    have : q0 * p = p * (pos / p) + p := by dsimp [q0]; ring
    change pos + (p - pos % p) = q0 * p; omega
  let R : ℕ := (N - rem0) / p
  have hN_split : N = rem0 + R * p + (N - rem0) % p := by
    have h1 : p * R + (N - rem0) % p = N - rem0 := Nat.div_add_mod (N - rem0) p
    have h2 : R * p = p * R := mul_comm R p
    have : rem0 ≤ p := Nat.sub_le _ _
    omega
  have hRp_bounds :
      (N : ℝ) - 2 * (p : ℝ) ≤ (R : ℝ) * (p : ℝ) ∧ (R : ℝ) * (p : ℝ) ≤ (N : ℝ) := by
    have := Nat.mod_lt (N - rem0) hp_pos; have : rem0 ≤ p := Nat.sub_le _ _
    have hc1 : (N : ℝ) ≤ (R : ℝ) * (p : ℝ) + 2 * (p : ℝ) := by
      exact_mod_cast (by omega : N ≤ R * p + 2 * p)
    exact ⟨by linarith, by exact_mod_cast (by omega : R * p ≤ N)⟩
  have cellMatch : ∀ j < R, ∀ i < p, x.1 (rem0 + j * p + i) =
      blockSym k (omegaTile k (q0 + j)) i := fun j hj i hi => by
    have hlt : rem0 + j * p + i < N := by
      have : (j + 1) * p ≤ R * p := Nat.mul_le_mul_right p hj
      have : j * p + p = (j + 1) * p := by ring
      omega
    rw [hpos _ hlt, show pos + (rem0 + j * p + i) = (q0 + j) * p + i by
      rw [← add_assoc, ← add_assoc, hpos_add]; ring]
    exact omegaStar_tile k (q0 + j) hi
  let isBad : BlockTag → Bool := fun t =>
    match isB, t with
    | false, BlockTag.A => false
    | true, BlockTag.B => false
    | _, _ => true
  let badSet : Finset ℕ := (range R).filter (fun j => isBad (omegaTile k (q0 + j)) = true)
  have hmem_bad : ∀ j ∈ range R, j ∈ badSet ↔ omegaTile k (q0 + j) ≠ tg := fun j hj => by
    simp only [badSet, mem_filter, hj, true_and]
    cases isB <;> cases omegaTile k (q0 + j) <;> simp [isBad, tg]
  have hbad_bound : (badSet.card : ℝ) * (p : ℝ) ≤ 9 * η * (N : ℝ) :=
    extreme_badSet_bound isB k rem0 R N x η hη (min_le_right _ _) hmk_lt hN_split hRp_bounds.1
      hpN' hNreal (hK₀ N hNK) badSet (filter_subset _ _) fun j hj =>
        ⟨omegaTile k (q0 + j),
          onesIn_congr fun i hi => by rw [zero_add]; exact cellMatch j (mem_range.mp hj) i hi,
          hmem_bad j hj⟩
  have hwc_cells : |(wordCount L u x.1 rem0 (R * p) : ℝ) -
      (R : ℝ) * (p : ℝ) * blockFreq L u k tg| ≤
      (badSet.card : ℝ) * (p : ℝ) + (R : ℝ) * (L : ℝ) :=
    wordCount_cells_bound L u x.1 k tg rem0 R badSet (filter_subset _ _) hLk fun s hs hsb i hi => by
      have hT : omegaTile k (q0 + s) = tg := by
        by_contra hne; exact hsb ((hmem_bad s (mem_range.mpr hs)).mpr hne)
      rw [cellMatch s hs i hi, hT]
  have hwc_tot := extreme_wordCount_tot L u x.1 tg htg k rem0 R N η hη hLk (Nat.sub_le _ _)
    hmk_lt hLp_le hpN' hNreal hN_split hRp_bounds.1 hRp_bounds.2 badSet.card hbad_bound hwc_cells
  rw [Real.dist_eq, birkhoffAverage_cylInd_eq,
    show (wordCount L u x.1 0 N : ℝ) / (N : ℝ) - limitFreq L u tg =
      ((wordCount L u x.1 0 N : ℝ) - (N : ℝ) * limitFreq L u tg) / (N : ℝ) by
        rw [sub_div, mul_div_cancel_left₀ _ hNreal.ne'],
    abs_div, abs_of_pos hNreal, div_lt_iff₀ hNreal]
  exact hwc_tot.trans_le (mul_le_mul_of_nonneg_right
    (by linarith [show η ≤ ε / 20 from min_le_left _ _]) hNreal.le)

private theorem low_density_mem_genericPoints_muA {x : Subshift}
    (hlow : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
      birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x < alphaInf + η) :
    x ∈ genericPoints shiftMap muA :=
  extreme_density_mem_genericPoints false hlow

private theorem high_density_mem_genericPoints_muB {x : Subshift}
    (hhigh : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
      1 - alphaInf - η < birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x) :
    x ∈ genericPoints shiftMap muB :=
  extreme_density_mem_genericPoints true hhigh

private theorem suffix_ones_AB_alphaInf (isB : Bool) (m : ℕ) {r : ℕ}
    (hr : r < blockLen (m + 1)) :
    if isB then (1 - alphaInf) * ((blockLen (m + 1) - r : ℕ) : ℝ) - 3 * (blockLen m : ℝ) ≤
      (onesIn (blockSym (m + 1) BlockTag.B) r (blockLen (m + 1) - r) : ℝ)
    else (onesIn (blockSym (m + 1) BlockTag.A) r (blockLen (m + 1) - r) : ℝ) ≤
      alphaInf * ((blockLen (m + 1) - r : ℕ) : ℝ) + 3 * (blockLen m : ℝ) := by
  let p := blockLen m; let Q := 2 * multParam m
  have hp : 0 < p := blockLen_pos m
  have hpr : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  let d := r / p
  have hd_lt : d + 1 ≤ Q := Nat.succ_le_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr))
  let rem := p - r % p
  have hsplit : blockLen (m + 1) - r = rem + (Q - (d + 1)) * p := by
    have hdiv : p * d + r % p = r := Nat.div_add_mod r p
    have hrm : r % p < p := Nat.mod_lt r hp
    have hmul : (Q - (d + 1)) * p + p * d + p = blockLen (m + 1) := by
      calc (Q - (d + 1)) * p + p * d + p = (Q - (d + 1) + (d + 1)) * p := by ring
        _ = Q * p := by rw [Nat.sub_add_cancel hd_lt]
    change blockLen (m + 1) - r = p - r % p + (Q - (d + 1)) * p; omega
  have hstart : r + rem = (d + 1) * p := by
    have hdiv : p * d + r % p = r := Nat.div_add_mod r p
    have hrm : r % p < p := Nat.mod_lt r hp
    have h1 : (d + 1) * p = p * d + p := by ring
    change r + (p - r % p) = (d + 1) * p; omega
  have hαle : (blockOnes m BlockTag.A : ℝ) ≤ alphaInf * (p : ℝ) :=
    (div_le_iff₀ hpr).mp (alphaSeq_approx_alphaInf m).1
  have hα01 : 0 ≤ alphaInf ∧ alphaInf ≤ 1 :=
    ⟨by linarith [alphaInf_properties.2.2.1], by linarith [alphaInf_properties.2.2.2]⟩
  have h2slots : ∑ j ∈ range (Q - (d + 1)),
      (if d + 1 + j = multParam m ∨ d + 1 + j = multParam m + 1 then (p : ℝ) else 0) ≤
      2 * (p : ℝ) := by
    let S := (range (Q - (d + 1))).filter
      (fun j => d + 1 + j = multParam m ∨ d + 1 + j = multParam m + 1)
    have hsub : S ⊆ {multParam m - (d + 1), multParam m + 1 - (d + 1)} := fun j hj => by
      simp only [S, mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj ⊢; omega
    have hcard : (S.card : ℝ) ≤ 2 := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_le_two
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hpr.le
  let tg : BlockTag := if isB then BlockTag.B else BlockTag.A
  have hsp : (onesIn (blockSym (m + 1) tg) r (blockLen (m + 1) - r) : ℝ) =
      (onesIn (blockSym (m + 1) tg) r rem : ℝ) +
      ∑ j ∈ range (Q - (d + 1)), (blockOnes m (childTag tg m (d + 1 + j)) : ℝ) := by
    conv_lhs => rw [hsplit]
    rw [onesIn_add, onesIn_slots, Nat.cast_add, Nat.cast_sum]
    congr 1; refine sum_congr rfl fun j _ => congrArg Nat.cast (onesIn_congr fun i hi => ?_)
    rw [hstart, zero_add, show (d + 1) * p + j * p + i = (d + 1 + j) * p + i by ring]
    exact blockSym_slot m tg (d + 1 + j) hi
  have hct : ∀ j, ¬ (d + 1 + j = multParam m ∨ d + 1 + j = multParam m + 1) →
      childTag tg m (d + 1 + j) = tg := fun j hmid => by
    have h1 : d + 1 + j ≠ multParam m := fun h => hmid (Or.inl h)
    have h2 : d + 1 + j ≠ multParam m + 1 := fun h => hmid (Or.inr h)
    cases isB <;> by_cases hl : d + 1 + j < multParam m <;> simp [tg, childTag, hl, h1, h2]
  cases isB
  · simp only [Bool.false_eq_true, ↓reduceIte, tg] at hsp hct ⊢
    have hsum : ∑ j ∈ range (Q - (d + 1)), (blockOnes m (childTag BlockTag.A m (d + 1 + j)) : ℝ) ≤
        ((Q - (d + 1) : ℕ) : ℝ) * (alphaInf * (p : ℝ)) + 2 * (p : ℝ) := by
      refine (sum_le_sum (g := fun j => alphaInf * (p : ℝ) +
        if d + 1 + j = multParam m ∨ d + 1 + j = multParam m + 1 then (p : ℝ) else 0)
        fun j _ => ?_).trans
        (by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; linarith)
      split_ifs with hmid
      · have : (blockOnes m (childTag BlockTag.A m (d + 1 + j)) : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast onesIn_le _ 0 p
        nlinarith
      · rw [hct j hmid, add_zero]; exact hαle
    have hrem : (onesIn (blockSym (m + 1) BlockTag.A) r rem : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (onesIn_le _ r rem) (Nat.sub_le p _)
    have htl : ((Q - (d + 1) : ℕ) : ℝ) * (p : ℝ) ≤ ((blockLen (m + 1) - r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (Q - (d + 1)) * p ≤ blockLen (m + 1) - r)
    nlinarith
  · simp only [↓reduceIte, tg] at hsp hct ⊢
    have hAB : (blockOnes m BlockTag.A : ℝ) + (blockOnes m BlockTag.B : ℝ) = (p : ℝ) := by
      exact_mod_cast (blockOnes_symm_and_half m).1
    have hsum : ((Q - (d + 1) : ℕ) : ℝ) * ((1 - alphaInf) * (p : ℝ)) - 2 * (p : ℝ) ≤
        ∑ j ∈ range (Q - (d + 1)), (blockOnes m (childTag BlockTag.B m (d + 1 + j)) : ℝ) := by
      have hlb : ((Q - (d + 1) : ℕ) : ℝ) * ((1 - alphaInf) * (p : ℝ)) - 2 * (p : ℝ) ≤
          ∑ j ∈ range (Q - (d + 1)), ((1 - alphaInf) * (p : ℝ) -
            if d + 1 + j = multParam m ∨ d + 1 + j = multParam m + 1 then (p : ℝ) else 0) := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; linarith
      refine hlb.trans (sum_le_sum fun j _ => ?_)
      split_ifs with hmid
      · have : (0 : ℝ) ≤ (blockOnes m (childTag BlockTag.B m (d + 1 + j)) : ℝ) :=
          Nat.cast_nonneg _
        nlinarith
      · rw [hct j hmid, sub_zero]; linarith
    have htl : ((blockLen (m + 1) - r : ℕ) : ℝ) ≤
        (p : ℝ) + ((Q - (d + 1) : ℕ) : ℝ) * (p : ℝ) := by
      exact_mod_cast (by omega : blockLen (m + 1) - r ≤ p + (Q - (d + 1)) * p)
    have : (0 : ℝ) ≤ (onesIn (blockSym (m + 1) BlockTag.B) r rem : ℝ) := Nat.cast_nonneg _
    nlinarith

private theorem not_tendsto_oneObs_gap (isUp : Bool) (x : Subshift) {lam : ℝ}
    (hgap : if isUp then 3 / 5 ≤ lam ∧ lam < 1 - alphaInf else alphaInf < lam ∧ lam ≤ 2 / 5) :
    ¬ Tendsto (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
        atTop (𝓝 lam) := fun htend => by
  obtain ⟨al⟩ := exists_alignment x
  let gap : ℝ := if isUp then (1 - alphaInf) - lam else lam - alphaInf
  have hgap_pos : 0 < gap := by
    cases isUp <;> simp only [↓reduceIte, Bool.false_eq_true, gap] at hgap ⊢ <;> linarith
  let η : ℝ := min (gap / 4) (1 / 40)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ gap / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 40 := min_le_right _ _
  have hαlt : alphaInf < 1 / 16 := alphaInf_properties.2.2.2
  have hαgt : (3 / 64 : ℝ) < alphaInf := alphaInf_properties.2.2.1
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend η hη
  have hwin : ∀ N : ℕ, max K₀ 1 ≤ N →
      (lam - η) * (N : ℝ) < (onesIn x.1 0 N : ℝ) ∧
      (onesIn x.1 0 N : ℝ) < (lam + η) * (N : ℝ) := fun N hN => by
    have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (le_max_right K₀ 1) hN)
    have h0 := hK₀ N (le_trans (le_max_left K₀ 1) hN)
    rw [Real.dist_eq, birkhoffAverage_oneObs_eq, abs_lt] at h0
    exact ⟨(lt_div_iff₀ hpos).mp (by linarith [h0.1]), (div_lt_iff₀ hpos).mp (by linarith [h0.2])⟩
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (6 / η ^ 2)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 * ((max K₀ 1 : ℕ) : ℝ) / η)
  let m : ℕ := max M₁ M₂
  have hnot_ABC : ∀ j : ℕ, m ≤ j →
      al.t0 (j + 1) ≠ BlockTag.A ∧ al.t0 (j + 1) ≠ BlockTag.B ∧ al.t0 (j + 1) ≠ BlockTag.C := by
    intro j hj
    let p := blockLen (j + 1); let pm := blockLen j; let s := p - al.r (j + 1)
    have hr_lt : al.r (j + 1) < p := al.r_lt (j + 1)
    have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (blockLen_pos (j + 1))
    have hpm_real : (0 : ℝ) < (pm : ℝ) := Nat.cast_pos.mpr (blockLen_pos j)
    have hmj_gt : 6 / η ^ 2 < (multParam j : ℝ) := by
      have hpow : ∀ n : ℕ, n < 4 ^ n := fun n => by
        induction n with
        | zero => omega
        | succ r _ => have := Nat.one_le_pow r 4 (by omega); change r + 1 < 4 ^ r * 4; omega
      have : (j : ℝ) < (multParam j : ℝ) :=
        Nat.cast_lt.mpr (lt_trans (by omega : j < j + 2) (hpow (j + 2)))
      linarith [hM₁, (Nat.cast_le.mpr (le_max_left M₁ M₂) : (M₁ : ℝ) ≤ m),
        (Nat.cast_le.mpr hj : (m : ℝ) ≤ j)]
    have hp_gt : 2 * ((max K₀ 1 : ℕ) : ℝ) / η < (p : ℝ) :=
      lt_trans hM₂ (Nat.cast_lt.mpr (lt_of_le_of_lt (le_max_right M₁ M₂)
        (lt_of_le_of_lt (le_trans hj (Nat.le_succ j)) (lt_blockLen (j + 1)))))
    have hpm_small : 3 * (pm : ℝ) < (η ^ 2 / 2) * (p : ℝ) := by
      have hp_eq : (p : ℝ) = 2 * (multParam j : ℝ) * (pm : ℝ) := by
        change (blockLen (j + 1) : ℝ) = _; simp [blockLen, pm, mul_assoc]
      rw [hp_eq]; nlinarith [(div_lt_iff₀ (sq_pos_of_pos hη)).mp hmj_gt]
    have hseg0 : onesIn x.1 0 s = onesIn (blockSym (j + 1) (al.t0 (j + 1))) (al.r (j + 1)) s :=
      onesIn_congr fun i hi => by simpa using al.seg0 (j + 1) i hi
    have hseg1 : onesIn x.1 s p = blockOnes (j + 1) (al.t1 (j + 1)) :=
      onesIn_congr fun i hi => by rw [zero_add]; exact al.seg1 (j + 1) i hi
    have hno_short : ¬ (s : ℝ) < (η / 2) * (p : ℝ) := fun hshort => by
      have hKp : max K₀ 1 < p := by
        exact_mod_cast (show ((max K₀ 1 : ℕ) : ℝ) < (p : ℝ) by
          nlinarith [(div_lt_iff₀ hη).mp hp_gt])
      obtain ⟨hw1, hw2⟩ := hwin (s + p) (by omega)
      rw [onesIn_add, zero_add, hseg1, Nat.cast_add, Nat.cast_add] at hw1 hw2
      have hs0 : (0 : ℝ) ≤ (onesIn x.1 0 s : ℝ) := Nat.cast_nonneg _
      have hs1 : (onesIn x.1 0 s : ℝ) ≤ (s : ℝ) := by exact_mod_cast onesIn_le x.1 0 s
      obtain ⟨hAB, hC, hD⟩ := blockOnes_symm_and_half (j + 1)
      have hA_le : (blockOnes (j + 1) BlockTag.A : ℝ) ≤ alphaInf * (p : ℝ) :=
        (div_le_iff₀ hp_real).mp (alphaSeq_approx_alphaInf (j + 1)).1
      have hABr : (blockOnes (j + 1) BlockTag.A : ℝ) + (blockOnes (j + 1) BlockTag.B : ℝ) =
          (p : ℝ) := by exact_mod_cast hAB
      have hCr : 2 * (blockOnes (j + 1) BlockTag.C : ℝ) = (p : ℝ) := by exact_mod_cast hC
      have hDr : 2 * (blockOnes (j + 1) BlockTag.D : ℝ) = (p : ℝ) := by exact_mod_cast hD
      have hsr : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hηp : 0 < η * (p : ℝ) := mul_pos hη hp_real
      have hs80 : (s : ℝ) ≤ (1 / 80 : ℝ) * (p : ℝ) :=
        hshort.le.trans (mul_le_mul_of_nonneg_right (by linarith) hp_real.le)
      have hAp : alphaInf * (p : ℝ) ≤ (1 / 16 : ℝ) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right hαlt.le hp_real.le
      cases isUp <;> simp only [↓reduceIte, Bool.false_eq_true, gap] at hgap hη1
      · have hlb : (alphaInf + 3 * η) * (p : ℝ) ≤ (lam - η) * ((s : ℝ) + (p : ℝ)) :=
          (mul_le_mul_of_nonneg_right (by linarith) hp_real.le).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        have hub : (lam + η) * ((s : ℝ) + (p : ℝ)) ≤ (19 / 40 : ℝ) * ((s : ℝ) + (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        cases ht : al.t1 (j + 1) <;> rw [ht] at hw1 hw2 <;> linarith
      · have hub : (lam + η) * ((s : ℝ) + (p : ℝ)) ≤
            (1 - alphaInf - 3 * η) * (p : ℝ) + (s : ℝ) := by
          have h1 : (lam + η) * (p : ℝ) ≤ (1 - alphaInf - 3 * η) * (p : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hp_real.le
          have h2 : (lam + η) * (s : ℝ) ≤ 1 * (s : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hsr
          linarith
        have hlb : (21 / 40 : ℝ) * (p : ℝ) ≤ (lam - η) * ((s : ℝ) + (p : ℝ)) :=
          (mul_le_mul_of_nonneg_right (by linarith) hp_real.le).trans
            (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        cases ht : al.t1 (j + 1) <;> rw [ht] at hw1 hw2 <;> linarith
    have hlong : (η / 2) * (p : ℝ) ≤ (s : ℝ) := le_of_not_gt hno_short
    have hsK : max K₀ 1 ≤ s := (Nat.cast_lt (α := ℝ).mp (by
      have hK0 : (0 : ℝ) ≤ ((max K₀ 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [(div_lt_iff₀ hη).mp hp_gt])).le
    obtain ⟨hw1, hw2⟩ := hwin s hsK
    have hpm_s : 3 * (pm : ℝ) < η * (s : ℝ) :=
      lt_of_lt_of_le hpm_small (by linarith [mul_le_mul_of_nonneg_left hlong hη.le])
    have hspos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (mul_pos (half_pos hη) hp_real) hlong
    have hηs : 0 < η * (s : ℝ) := mul_pos hη hspos
    have hηs40 : η * (s : ℝ) ≤ (1 / 40 : ℝ) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right hη2 hspos.le
    have hαs : alphaInf * (s : ℝ) ≤ (1 / 16 : ℝ) * (s : ℝ) :=
      mul_le_mul_of_nonneg_right hαlt.le hspos.le
    refine ⟨fun hA => ?_, fun hB => ?_, fun hC => ?_⟩
    · have hsuf : (onesIn (blockSym (j + 1) BlockTag.A) (al.r (j + 1)) s : ℝ) ≤
          alphaInf * (s : ℝ) + 3 * (pm : ℝ) := suffix_ones_AB_alphaInf false j hr_lt
      rw [hseg0, hA] at hw1
      cases isUp <;> simp only [↓reduceIte, Bool.false_eq_true, gap] at hgap hη1
      · linarith [mul_le_mul_of_nonneg_right (show alphaInf + 3 * η ≤ lam - η by linarith)
          hspos.le]
      · have hle : (21 / 40 : ℝ) ≤ lam - η := by linarith
        linarith [mul_le_mul_of_nonneg_right hle hspos.le]
    · have hsuf : (1 - alphaInf) * (s : ℝ) - 3 * (pm : ℝ) ≤
          (onesIn (blockSym (j + 1) BlockTag.B) (al.r (j + 1)) s : ℝ) :=
        suffix_ones_AB_alphaInf true j hr_lt
      rw [hseg0, hB] at hw2
      cases isUp <;> simp only [↓reduceIte, Bool.false_eq_true, gap] at hgap hη1
      · have hle : lam + η ≤ 19 / 40 := by linarith
        linarith [mul_le_mul_of_nonneg_right hle hspos.le]
      · linarith [mul_le_mul_of_nonneg_right (show lam + η ≤ 1 - alphaInf - 3 * η by linarith)
          hspos.le]
    · rw [hseg0, hC] at hw1 hw2
      obtain ⟨hc1, hc2⟩ := suffix_ones_C_bounds j hr_lt
      have hcr1 : (s : ℝ) ≤
          2 * (onesIn (blockSym (j + 1) BlockTag.C) (al.r (j + 1)) s : ℝ) + (pm : ℝ) := by
        exact_mod_cast hc1
      have hcr2 : 2 * (onesIn (blockSym (j + 1) BlockTag.C) (al.r (j + 1)) s : ℝ) ≤
          (s : ℝ) + (pm : ℝ) := by exact_mod_cast hc2
      cases isUp <;> simp only [↓reduceIte, Bool.false_eq_true, gap] at hgap hη1
      · have hle : lam + η ≤ 19 / 40 := by linarith
        linarith [mul_le_mul_of_nonneg_right hle hspos.le]
      · have hle : (21 / 40 : ℝ) ≤ lam - η := by linarith
        linarith [mul_le_mul_of_nonneg_right hle hspos.le]
  obtain ⟨hnA1, hnB1, hnC1⟩ := hnot_ABC (m + 1) (Nat.le_succ m)
  obtain ⟨hnA0, hnB0, _⟩ := hnot_ABC m le_rfl
  have hD : al.t0 (m + 2) = BlockTag.D := by
    cases ht : al.t0 (m + 2) <;>
      [exact False.elim (hnA1 ht); exact False.elim (hnB1 ht); exact False.elim (hnC1 ht); rfl]
  have hpar : al.t0 (m + 1) =
      childTag (al.t0 (m + 2)) (m + 1) (al.r (m + 2) / blockLen (m + 1)) := al.t0_parent (m + 1)
  rw [hD] at hpar
  by_cases he : (al.r (m + 2) / blockLen (m + 1)) % 2 = 0 <;>
    simp only [childTag, he, ↓reduceIte] at hpar
  · exact hnA0 hpar
  · exact hnB0 hpar

private theorem not_tendsto_oneObs_lower_gap (x : Subshift) {lam : ℝ}
    (hlo : alphaInf < lam) (hhi : lam ≤ 2 / 5) :
    ¬ Tendsto (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x) atTop (𝓝 lam) :=
  not_tendsto_oneObs_gap false x ⟨hlo, hhi⟩

private theorem not_tendsto_oneObs_upper_gap (x : Subshift) {lam : ℝ}
    (hlo : 3 / 5 ≤ lam) (hhi : lam < 1 - alphaInf) :
    ¬ Tendsto (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x) atTop (𝓝 lam) :=
  not_tendsto_oneObs_gap true x ⟨hlo, hhi⟩

/-- Single-observable characterization of `genericPoints` for `muA`, `muB`, and `mu`, together
with the exact three-point Birkhoff limit spectrum `{alphaInf, 1 / 2, 1 - alphaInf}` of `oneObs`
on `Subshift`. -/
theorem birkhoff_oneObs_spectrum_and_genericPoints :
    genericPoints shiftMap muA =
      {x : Subshift | Tendsto
        (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
        atTop (𝓝 alphaInf)} ∧
    genericPoints shiftMap muB =
      {x : Subshift | Tendsto
        (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
        atTop (𝓝 (1 - alphaInf))} ∧
    genericPoints shiftMap mu =
      {x : Subshift | Tendsto
        (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
        atTop (𝓝 (1 / 2))} ∧
    {c : ℝ | ∃ x : Subshift, Tendsto
      (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x) atTop (𝓝 c)} =
      {alphaInf, 1 / 2, 1 - alphaInf} ∧
    Disjoint (genericPoints shiftMap muA) (genericPoints shiftMap mu) ∧
    Disjoint (genericPoints shiftMap muB) (genericPoints shiftMap mu) ∧
    Disjoint (genericPoints shiftMap muA) (genericPoints shiftMap muB) := by
  have hintA := convexMix_invariant_and_oneObs.2.2.2.2.1
  have hintB := convexMix_invariant_and_oneObs.2.2.2.2.2.1
  have hintM := convexMix_invariant_and_oneObs.2.2.2.2.2.2.1
  have hαlt := alphaInf_properties.2.2.2
  have hA_eq : genericPoints shiftMap muA =
      {x : Subshift | Tendsto
        (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
        atTop (𝓝 alphaInf)} := by
    ext x; constructor
    · intro hx; simpa [hintA] using hx oneObs
    · intro hx
      refine low_density_mem_genericPoints_muA fun η hη => ?_
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hx η hη
      exact ⟨K, fun N hN => by
        have h0 := hK N hN; rw [Real.dist_eq, abs_lt] at h0; linarith [h0.2]⟩
  have hB_eq : genericPoints shiftMap muB =
      {x : Subshift | Tendsto
        (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
        atTop (𝓝 (1 - alphaInf))} := by
    ext x; constructor
    · intro hx; simpa [hintB] using hx oneObs
    · intro hx
      refine high_density_mem_genericPoints_muB fun η hη => ?_
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hx η hη
      exact ⟨K, fun N hN => by
        have h0 := hK N hN; rw [Real.dist_eq, abs_lt] at h0; linarith [h0.1]⟩
  have hM_eq : genericPoints shiftMap mu =
      {x : Subshift | Tendsto
        (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
        atTop (𝓝 (1 / 2))} := by
    ext x; constructor
    · intro hx; simpa [hintM] using hx oneObs
    · intro hx
      rw [genericPoints_mu_exact.2.1]
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hx (1 / 20) (by norm_num)
      exact ⟨K, fun N hN => by
        have h0 := hK N hN; rw [Real.dist_eq, abs_lt] at h0
        exact ⟨by linarith [h0.1], by linarith [h0.2]⟩⟩
  have hclassify : ∀ (x : Subshift) (c : ℝ),
      Tendsto (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x) atTop (𝓝 c) →
      c = alphaInf ∨ c = 1 / 2 ∨ c = 1 - alphaInf := by
    intro x c hc
    by_cases h1 : c ≤ alphaInf
    · left
      have hxA : x ∈ genericPoints shiftMap muA :=
        low_density_mem_genericPoints_muA fun η hη => by
          obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc η hη
          exact ⟨K, fun N hN => by
            have h0 := hK N hN; rw [Real.dist_eq, abs_lt] at h0; linarith [h0.2]⟩
      have hcA : Tendsto (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
          atTop (𝓝 alphaInf) := by simpa [hintA] using hxA oneObs
      exact tendsto_nhds_unique hc hcA
    · by_cases h2 : c ≤ 2 / 5
      · exact False.elim (not_tendsto_oneObs_lower_gap x (lt_of_not_ge h1) h2 hc)
      · by_cases h3 : c < 3 / 5
        · right; left
          have hlo : (2 / 5 : ℝ) < c := lt_of_not_ge h2
          let δ : ℝ := min (c - 2 / 5) (3 / 5 - c)
          obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc δ (lt_min (by linarith) (by linarith))
          have hxM : x ∈ genericPoints shiftMap mu := by
            rw [genericPoints_mu_exact.2.1]
            refine ⟨K, fun N hN => ?_⟩
            have h0 := hK N hN; rw [Real.dist_eq, abs_lt] at h0
            have hd1 : δ ≤ c - 2 / 5 := min_le_left _ _
            have hd2 : δ ≤ 3 / 5 - c := min_le_right _ _
            exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
          have hcM : Tendsto (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
              atTop (𝓝 (1 / 2)) := by simpa [hintM] using hxM oneObs
          exact tendsto_nhds_unique hc hcM
        · by_cases h4 : c < 1 - alphaInf
          · exact False.elim (not_tendsto_oneObs_upper_gap x (le_of_not_gt h3) h4 hc)
          · right; right
            have hge : 1 - alphaInf ≤ c := le_of_not_gt h4
            have hxB : x ∈ genericPoints shiftMap muB :=
              high_density_mem_genericPoints_muB fun η hη => by
                obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc η hη
                exact ⟨K, fun N hN => by
                  have h0 := hK N hN; rw [Real.dist_eq, abs_lt] at h0; linarith [h0.1]⟩
            have hcB : Tendsto (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x)
                atTop (𝓝 (1 - alphaInf)) := by simpa [hintB] using hxB oneObs
            exact tendsto_nhds_unique hc hcB
  have hexA : (genericPoints shiftMap muA).Nonempty := by
    have _ : IsProbabilityMeasure muA := convexMix_invariant_and_oneObs.1.1
    have hae := birkhoff_pointwise_bounded shiftMap_continuous.measurable inferInstance
      convexMix_invariant_and_oneObs.1.2 oneObs.continuous.measurable (B := 1) (by norm_num)
      (fun y => by change |if y.1 0 = true then (1 : ℝ) else 0| ≤ 1; split_ifs <;> norm_num)
    by_contra hempty
    have hA0 : muA (genericPoints shiftMap muA) = 0 := by
      rw [not_nonempty_iff_eq_empty.mp hempty, measure_empty]
    have hM0 : muA (genericPoints shiftMap mu) = 0 :=
      genericPoints_mu_fsigma_not_gdelta.2.2.2.2.1 muA convexMix_invariant_and_oneObs.1
    have haeB : ∀ᵐ y ∂muA, y ∈ genericPoints shiftMap muB := by
      filter_upwards [hae, compl_mem_ae_iff.mpr hA0, compl_mem_ae_iff.mpr hM0] with y ⟨c, hc⟩ hnA
          hnM
      rcases hclassify y c hc with rfl | rfl | rfl
      · exact False.elim (hnA (hA_eq.symm ▸ hc))
      · exact False.elim (hnM (hM_eq.symm ▸ hc))
      · exact hB_eq.symm ▸ hc
    have hlim := bounded_ae_tendsto_integral muA (g := fun _ => 1 - alphaInf) 1 (by norm_num)
      (fun n => (continuous_birkhoffAverage shiftMap_continuous oneObs (n + 1)).measurable)
      measurable_const
      (fun n y => by
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [birkhoffAverage_oneObs_eq, abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast onesIn_le y.1 0 (n + 1))
      (fun _ => by
        rw [abs_of_nonneg (by linarith)]; linarith [alphaInf_properties.2.2.1])
      (haeB.mono fun y hy => by
        have h0 : Tendsto (fun N => birkhoffAverage ℝ shiftMap (fun z => oneObs z) N y)
            atTop (𝓝 (1 - alphaInf)) := by simpa [hintB] using hy oneObs
        exact h0.comp (tendsto_add_atTop_nat 1))
    have hint_n : ∀ n, ∫ y, birkhoffAverage ℝ shiftMap (fun z => oneObs z) (n + 1) y ∂muA =
        alphaInf := fun n => by
      have _ : CompactSpace Subshift := subshift_compactSpace
      have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
      have hiter : ∀ j, ∫ y, oneObs (shiftMap^[j] y) ∂muA = alphaInf := by
        intro j; induction j with
        | zero => simpa using hintA
        | succ s ih =>
          have hfm : Continuous (fun y => oneObs (shiftMap^[s] y)) :=
            oneObs.continuous.comp (shiftMap_continuous.iterate s)
          have hm := integral_map (μ := muA) shiftMap_continuous.measurable.aemeasurable
            hfm.aestronglyMeasurable
          rw [convexMix_invariant_and_oneObs.1.2] at hm
          exact hm.symm.trans ih
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      have hsi : ∀ j ∈ range (n + 1), Integrable (fun y => oneObs (shiftMap^[j] y)) muA :=
        fun j _ => (oneObs.continuous.comp (shiftMap_continuous.iterate
            j)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace (fun y => oneObs (shiftMap^[j] y)))
      rw [integral_const_mul, integral_finsetSum _ hsi]
      simp_rw [hiter, sum_const, card_range, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by positivity) _
    simp_rw [hint_n] at hlim
    have hrhs : ∫ _ : Subshift, (1 - alphaInf) ∂muA = 1 - alphaInf := by simp [probReal_univ]
    rw [hrhs] at hlim
    have heq := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith
  have hexB : (genericPoints shiftMap muB).Nonempty := by
    have _ : IsProbabilityMeasure muB := convexMix_invariant_and_oneObs.2.1.1
    have hae := birkhoff_pointwise_bounded shiftMap_continuous.measurable inferInstance
      convexMix_invariant_and_oneObs.2.1.2 oneObs.continuous.measurable (B := 1) (by norm_num)
      (fun y => by change |if y.1 0 = true then (1 : ℝ) else 0| ≤ 1; split_ifs <;> norm_num)
    by_contra hempty
    have hB0 : muB (genericPoints shiftMap muB) = 0 := by
      rw [not_nonempty_iff_eq_empty.mp hempty, measure_empty]
    have hM0 : muB (genericPoints shiftMap mu) = 0 :=
      genericPoints_mu_fsigma_not_gdelta.2.2.2.2.1 muB convexMix_invariant_and_oneObs.2.1
    have haeA : ∀ᵐ y ∂muB, y ∈ genericPoints shiftMap muA := by
      filter_upwards [hae, compl_mem_ae_iff.mpr hB0, compl_mem_ae_iff.mpr hM0] with y ⟨c, hc⟩ hnB
          hnM
      rcases hclassify y c hc with rfl | rfl | rfl
      · exact hA_eq.symm ▸ hc
      · exact False.elim (hnM (hM_eq.symm ▸ hc))
      · exact False.elim (hnB (hB_eq.symm ▸ hc))
    have hlim := bounded_ae_tendsto_integral muB (g := fun _ => alphaInf) 1 (by norm_num)
      (fun n => (continuous_birkhoffAverage shiftMap_continuous oneObs (n + 1)).measurable)
      measurable_const
      (fun n y => by
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [birkhoffAverage_oneObs_eq, abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast onesIn_le y.1 0 (n + 1))
      (fun _ => by
        rw [abs_of_nonneg (lt_trans (by norm_num) alphaInf_properties.2.2.1).le]; linarith)
      (haeA.mono fun y hy => by
        have h0 : Tendsto (fun N => birkhoffAverage ℝ shiftMap (fun z => oneObs z) N y)
            atTop (𝓝 alphaInf) := by simpa [hintA] using hy oneObs
        exact h0.comp (tendsto_add_atTop_nat 1))
    have hint_n : ∀ n, ∫ y, birkhoffAverage ℝ shiftMap (fun z => oneObs z) (n + 1) y ∂muB =
        1 - alphaInf := fun n => by
      have _ : CompactSpace Subshift := subshift_compactSpace
      have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
      have hiter : ∀ j, ∫ y, oneObs (shiftMap^[j] y) ∂muB = 1 - alphaInf := by
        intro j; induction j with
        | zero => simpa using hintB
        | succ s ih =>
          have hfm : Continuous (fun y => oneObs (shiftMap^[s] y)) :=
            oneObs.continuous.comp (shiftMap_continuous.iterate s)
          have hm := integral_map (μ := muB) shiftMap_continuous.measurable.aemeasurable
            hfm.aestronglyMeasurable
          rw [convexMix_invariant_and_oneObs.2.1.2] at hm
          exact hm.symm.trans ih
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      have hsi : ∀ j ∈ range (n + 1), Integrable (fun y => oneObs (shiftMap^[j] y)) muB :=
        fun j _ => (oneObs.continuous.comp (shiftMap_continuous.iterate
            j)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace (fun y => oneObs (shiftMap^[j] y)))
      rw [integral_const_mul, integral_finsetSum _ hsi]
      simp_rw [hiter, sum_const, card_range, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by positivity) _
    simp_rw [hint_n] at hlim
    have hrhs : ∫ _ : Subshift, alphaInf ∂muB = alphaInf := by simp [probReal_univ]
    rw [hrhs] at hlim
    have heq := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith
  have hspec : {c : ℝ | ∃ x : Subshift, Tendsto
      (fun N : ℕ => birkhoffAverage ℝ shiftMap (fun y => oneObs y) N x) atTop (𝓝 c)} =
      {alphaInf, 1 / 2, 1 - alphaInf} := by
    ext c; simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx⟩; exact hclassify x c hx
    · rintro (rfl | rfl | rfl)
      · obtain ⟨x, hx⟩ := hexA; exact ⟨x, by simpa [hintA] using hx oneObs⟩
      · exact ⟨omegaPoint, by simpa [hintM] using omegaPoint_mem_genericPoints_mu oneObs⟩
      · obtain ⟨x, hx⟩ := hexB; exact ⟨x, by simpa [hintB] using hx oneObs⟩
  have hdAM : Disjoint (genericPoints shiftMap muA) (genericPoints shiftMap mu) := by
    rw [Set.disjoint_left]; intro x hxA hxM
    have h := tendsto_nhds_unique (hxA oneObs) (hxM oneObs)
    rw [hintA, hintM] at h; linarith
  have hdBM : Disjoint (genericPoints shiftMap muB) (genericPoints shiftMap mu) := by
    rw [Set.disjoint_left]; intro x hxB hxM
    have h := tendsto_nhds_unique (hxB oneObs) (hxM oneObs)
    rw [hintB, hintM] at h; linarith
  have hdAB : Disjoint (genericPoints shiftMap muA) (genericPoints shiftMap muB) := by
    rw [Set.disjoint_left]; intro x hxA hxB
    have h := tendsto_nhds_unique (hxA oneObs) (hxB oneObs)
    rw [hintA, hintB] at h; linarith
  exact ⟨hA_eq, hB_eq, hM_eq, hspec, hdAM, hdBM, hdAB⟩

private theorem measurableSet_genericPoints_subshift (ν : Measure Subshift)
    [IsProbabilityMeasure ν] :
    MeasurableSet (genericPoints shiftMap ν) := by
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let _ : MetricSpace Subshift := @Subtype.metricSpace (ℕ → Bool) subshiftSet ms0
  have _ : CompactSpace Subshift := subshift_compactSpace
  obtain ⟨G, hGF, hGeq⟩ := genericPoints_isFSigmaDelta shiftMap_continuous ν
  rw [hGeq]
  refine MeasurableSet.iInter fun n => ?_
  obtain ⟨Fn, hFcl, hFneq⟩ := hGF n
  rw [hFneq]
  exact MeasurableSet.iUnion fun m => (hFcl m).measurableSet

private theorem invariant_eq_convexMix {ν : Measure Subshift} (hν : IsInvariantProb shiftMap ν) :
    ∃! t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ ν = convexMix t := by
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let _ : MetricSpace Subshift := @Subtype.metricSpace (ℕ → Bool) subshiftSet ms0
  have _ : CompactSpace Subshift := subshift_compactSpace
  have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
  have _ : IsProbabilityMeasure ν := hν.1
  have _ : IsProbabilityMeasure muA := convexMix_invariant_and_oneObs.1.1
  have _ : IsProbabilityMeasure muB := convexMix_invariant_and_oneObs.2.1.1
  obtain ⟨hA_eq, hB_eq, hM_eq, hspec, _, _, hdAB⟩ := birkhoff_oneObs_spectrum_and_genericPoints
  have hmA := measurableSet_genericPoints_subshift muA
  have hmB := measurableSet_genericPoints_subshift muB
  have hae1 := birkhoff_pointwise_bounded shiftMap_continuous.measurable hν.1 hν.2
    oneObs.continuous.measurable (B := 1) (by norm_num)
    (fun y => by change |if y.1 0 = true then (1 : ℝ) else 0| ≤ 1; split_ifs <;> norm_num)
  have hM0 : ν (genericPoints shiftMap mu) = 0 :=
    genericPoints_mu_fsigma_not_gdelta.2.2.2.2.1 ν hν
  have haeAB : ∀ᵐ x ∂ν, x ∈ genericPoints shiftMap muA ∪ genericPoints shiftMap muB := by
    filter_upwards [hae1, compl_mem_ae_iff.mpr hM0] with x ⟨c, hc⟩ hnM
    have hmem : c ∈ ({alphaInf, 1 / 2, 1 - alphaInf} : Set ℝ) := hspec ▸ ⟨x, hc⟩
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl (hA_eq.symm ▸ hc)
    · exact False.elim (hnM (hM_eq.symm ▸ hc))
    · exact Or.inr (hB_eq.symm ▸ hc)
  let t : ℝ := ν.real (genericPoints shiftMap muB)
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have ht1 : t ≤ 1 := by
    have hle : ν (genericPoints shiftMap muB) ≤ 1 :=
      (measure_mono (subset_univ (genericPoints shiftMap muB))).trans_eq measure_univ
    simpa [t, Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hA_real : ν.real (genericPoints shiftMap muA) = 1 - t := by
    have huniv : ν (genericPoints shiftMap muA ∪ genericPoints shiftMap muB) = 1 :=
      (prob_compl_eq_zero_iff (hmA.union hmB)).mp (ae_iff.mp haeAB)
    have hadd : ν (genericPoints shiftMap muA) + ν (genericPoints shiftMap muB) = 1 := by
      rw [← measure_union hdAB hmB, huniv]
    have hr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
    change ν.real (genericPoints shiftMap muA) + t = 1 at hr
    linarith
  have hν_eq : ν = convexMix t := by
    have _ : IsProbabilityMeasure (convexMix t) :=
      (convexMix_invariant_and_oneObs.2.2.2.1 t ht0 ht1).1
    refine probMeasure_eq_of_integral_eq fun f => ?_
    obtain ⟨B, hB0, hfB⟩ := continuousMap_abs_bound f
    let limFn : Subshift → ℝ := fun x =>
      (genericPoints shiftMap muA).indicator (fun _ => ∫ y, f y ∂muA) x +
      (genericPoints shiftMap muB).indicator (fun _ => ∫ y, f y ∂muB) x
    have hcA_bd : |∫ y, f y ∂muA| ≤ B := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hfi : Integrable (fun y => f y) muA :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      have hle := integral_mono hfi.norm (integrable_const B)
        (fun y => (Real.norm_eq_abs _).trans_le (hfB y))
      simpa [probReal_univ] using hle
    have hcB_bd : |∫ y, f y ∂muB| ≤ B := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hfi : Integrable (fun y => f y) muB :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      have hle := integral_mono hfi.norm (integrable_const B)
        (fun y => (Real.norm_eq_abs _).trans_le (hfB y))
      simpa [probReal_univ] using hle
    have hlim := bounded_ae_tendsto_integral ν (g := limFn) B hB0
      (fun n => (continuous_birkhoffAverage shiftMap_continuous f (n + 1)).measurable)
      ((measurable_const.indicator hmA).add (measurable_const.indicator hmB))
      (fun n x => by
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        change |((n + 1 : ℕ) : ℝ)⁻¹ • birkhoffSum shiftMap (fun y => f y) (n + 1) x| ≤ B
        rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn, inv_mul_le_iff₀ hn]
        calc |birkhoffSum shiftMap (fun y => f y) (n + 1) x|
            ≤ ∑ j ∈ range (n + 1), |f (shiftMap^[j] x)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ range (n + 1), B := sum_le_sum fun j _ => hfB _
          _ = ((n + 1 : ℕ) : ℝ) * B := by simp)
      (fun x => by
        by_cases hxA : x ∈ genericPoints shiftMap muA
        · have hxB : x ∉ genericPoints shiftMap muB := Set.disjoint_left.mp hdAB hxA
          have hv : limFn x = ∫ y, f y ∂muA := by
            simp only [limFn, Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB, add_zero]
          rw [hv]; exact hcA_bd
        · by_cases hxB : x ∈ genericPoints shiftMap muB
          · have hv : limFn x = ∫ y, f y ∂muB := by
              simp only [limFn, Set.indicator_of_notMem hxA, Set.indicator_of_mem hxB, zero_add]
            rw [hv]; exact hcB_bd
          · have hv : limFn x = 0 := by
              simp only [limFn, Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxB, add_zero]
            rw [hv, abs_zero]; exact hB0)
      (haeAB.mono fun x hx => by
        rcases hx with hxA | hxB
        · have hxnB : x ∉ genericPoints shiftMap muB := Set.disjoint_left.mp hdAB hxA
          have hv : limFn x = ∫ y, f y ∂muA := by
            simp only [limFn, Set.indicator_of_mem hxA, Set.indicator_of_notMem hxnB, add_zero]
          rw [hv]; exact (hxA f).comp (tendsto_add_atTop_nat 1)
        · have hxnA : x ∉ genericPoints shiftMap muA := Set.disjoint_right.mp hdAB hxB
          have hv : limFn x = ∫ y, f y ∂muB := by
            simp only [limFn, Set.indicator_of_notMem hxnA, Set.indicator_of_mem hxB, zero_add]
          rw [hv]; exact (hxB f).comp (tendsto_add_atTop_nat 1))
    have hint_n : ∀ n, ∫ y, birkhoffAverage ℝ shiftMap (fun z => f z) (n + 1) y ∂ν =
        ∫ y, f y ∂ν := fun n => by
      have hiter : ∀ j, ∫ y, f (shiftMap^[j] y) ∂ν = ∫ y, f y ∂ν := by
        intro j; induction j with
        | zero => simp
        | succ s ih =>
          have hfm : Continuous (fun y => f (shiftMap^[s] y)) :=
            f.continuous.comp (shiftMap_continuous.iterate s)
          have hm := integral_map (μ := ν) shiftMap_continuous.measurable.aemeasurable
            hfm.aestronglyMeasurable
          rw [hν.2] at hm
          exact hm.symm.trans ih
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      have hsi : ∀ j ∈ range (n + 1), Integrable (fun y => f (shiftMap^[j] y)) ν :=
        fun j _ => (f.continuous.comp (shiftMap_continuous.iterate
            j)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace (fun y => f (shiftMap^[j] y)))
      rw [integral_const_mul, integral_finsetSum _ hsi]
      simp_rw [hiter, sum_const, card_range, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by positivity) _
    have hint_lim : ∫ x, limFn x ∂ν =
        (1 - t) * ∫ y, f y ∂muA + t * ∫ y, f y ∂muB := by
      rw [integral_add ((integrable_const _).indicator hmA) ((integrable_const _).indicator hmB),
        integral_indicator_const _ hmA, integral_indicator_const _ hmB, smul_eq_mul, smul_eq_mul,
        hA_real]
    have hint_mix : ∫ y, f y ∂(convexMix t) =
        (1 - t) * ∫ y, f y ∂muA + t * ∫ y, f y ∂muB := by
      unfold convexMix
      have hfA : Integrable (fun y => f y) muA :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      have hfB' : Integrable (fun y => f y) muB :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
      rw [integral_add_measure (hfA.smul_measure ENNReal.ofReal_ne_top)
          (hfB'.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
        smul_eq_mul, smul_eq_mul]
    simp_rw [hint_n] at hlim
    rw [hint_lim] at hlim
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).trans hint_mix.symm
  refine ⟨t, ⟨⟨ht0, ht1⟩, hν_eq⟩, fun s ⟨⟨hs0, hs1⟩, hs_eq⟩ => ?_⟩
  have h1 := convexMix_invariant_and_oneObs.2.2.2.2.2.2.2.1 t ht0 ht1
  have h2 := convexMix_invariant_and_oneObs.2.2.2.2.2.2.2.1 s hs0 hs1
  have heq : ∫ y, oneObs y ∂(convexMix s) = ∫ y, oneObs y ∂(convexMix t) := by
    rw [← hs_eq, ← hν_eq]
  rw [h1, h2] at heq
  have hα := alphaInf_properties.2.2.2
  nlinarith

private theorem cond_measure_invariant {ν : Measure Subshift} (hν : IsInvariantProb shiftMap ν)
    {E : Set Subshift} (hE : MeasurableSet E) (hinv : shiftMap ⁻¹' E = E) (hne : ν E ≠ 0) :
    IsInvariantProb shiftMap ((ν E)⁻¹ • ν.restrict E) := by
  have _ : IsProbabilityMeasure ν := hν.1
  have hfin : ν E ≠ ⊤ := measure_ne_top ν E
  have hprob : IsProbabilityMeasure ((ν E)⁻¹ • ν.restrict E) := by
    refine ⟨?_⟩
    simp [ENNReal.inv_mul_cancel hne hfin]
  have hmap : ((ν E)⁻¹ • ν.restrict E).map shiftMap = (ν E)⁻¹ • ν.restrict E := by
    ext S hS
    rw [Measure.map_apply shiftMap_continuous.measurable hS, Measure.smul_apply,
      Measure.smul_apply, Measure.restrict_apply (hS.preimage shiftMap_continuous.measurable),
      Measure.restrict_apply hS, smul_eq_mul, smul_eq_mul]
    congr 1
    have hpre : shiftMap ⁻¹' S ∩ E = shiftMap ⁻¹' (S ∩ E) := by
      rw [preimage_inter, hinv]
    rw [hpre, ← Measure.map_apply shiftMap_continuous.measurable (hS.inter hE), hν.2]
  exact ⟨hprob, hmap⟩

/-- Complete description of the Choquet simplex of `shiftMap`-invariant Borel probability measures
on `Subshift`, its two ergodic extreme points `{muA, muB}`, and the generic-point phase transition
across `convexMix t` for `t in [0, 1]`. -/
theorem choquet_simplex_and_genericPoints_dichotomy :
    {ν : Measure Subshift | IsInvariantProb shiftMap ν} =
      {ν : Measure Subshift | ∃ t ∈ Icc (0 : ℝ) 1, ν = convexMix t} ∧
    (∀ ν : Measure Subshift, IsInvariantProb shiftMap ν →
      ∃! t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ ν = convexMix t) ∧
    Ergodic shiftMap muA ∧ Ergodic shiftMap muB ∧
    {ν : Measure Subshift | IsProbabilityMeasure ν ∧ Ergodic shiftMap ν} = {muA, muB} ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, t ≠ 1 / 2 → genericPoints shiftMap (convexMix t) = ∅) ∧
    muA (genericPoints shiftMap muA) = 1 ∧
    muB (genericPoints shiftMap muB) = 1 ∧
    muB (genericPoints shiftMap muA) = 0 ∧
    muA (genericPoints shiftMap muB) = 0 ∧
    ¬ (genericPoints shiftMap muA).Countable ∧
    ¬ (genericPoints shiftMap muB).Countable ∧
    ¬ IsGδ (genericPoints shiftMap muA) ∧
    ¬ IsGδ (genericPoints shiftMap muB) ∧
    ¬ (univ : Set Subshift).Countable := by
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let _ : MetricSpace Subshift := @Subtype.metricSpace (ℕ → Bool) subshiftSet ms0
  have _ : CompactSpace Subshift := subshift_compactSpace
  have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
  have hinvA := convexMix_invariant_and_oneObs.1
  have hinvB := convexMix_invariant_and_oneObs.2.1
  have hmix := convexMix_invariant_and_oneObs.2.2.2.1
  have hmix1 := convexMix_invariant_and_oneObs.2.2.2.2.2.2.2.1
  have hα := alphaInf_properties.2.2.2
  have hsimplex : {ν : Measure Subshift | IsInvariantProb shiftMap ν} =
      {ν : Measure Subshift | ∃ t ∈ Icc (0 : ℝ) 1, ν = convexMix t} := by
    ext ν; constructor
    · intro hν; obtain ⟨t, ht, _⟩ := invariant_eq_convexMix hν; exact ⟨t, ht.1, ht.2⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact hmix t ht0 ht1
  have hergA : Ergodic shiftMap muA := by
    have _ : IsProbabilityMeasure muA := hinvA.1
    refine { measurable := shiftMap_continuous.measurable, map_eq := hinvA.2,
             aeconst_set := ?_ }
    intro E hE hEinv
    rw [eventuallyEmptyOrUniv_iff']
    by_cases h0 : muA E = 0
    · exact Or.inl (ae_eq_empty.mpr h0)
    · right
      rw [ae_eq_univ]
      by_contra hc0
      have hcond1 := cond_measure_invariant hinvA hE hEinv h0
      have hcond2 := cond_measure_invariant hinvA hE.compl
        (by rw [Set.preimage_compl, hEinv]) hc0
      obtain ⟨t1, ⟨⟨ht10, ht11⟩, heq1⟩, _⟩ := invariant_eq_convexMix hcond1
      obtain ⟨t2, ⟨⟨ht20, ht21⟩, heq2⟩, _⟩ := invariant_eq_convexMix hcond2
      let p : ℝ := muA.real E
      have hp0 : 0 < p := ENNReal.toReal_pos h0 (measure_ne_top muA E)
      have hpc0 : 0 < muA.real Eᶜ := ENNReal.toReal_pos hc0 (measure_ne_top muA Eᶜ)
      have hpsum : p + muA.real Eᶜ = 1 := by
        have hadd : muA E + muA Eᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hE.compl, union_compl_self, measure_univ]
        have hr := congrArg ENNReal.toReal hadd
        rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
      have hdecomp : muA = muA E • ((muA E)⁻¹ • muA.restrict E) +
          muA Eᶜ • ((muA Eᶜ)⁻¹ • muA.restrict Eᶜ) := by
        rw [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top muA E), one_smul,
          smul_smul, ENNReal.mul_inv_cancel hc0 (measure_ne_top muA Eᶜ), one_smul,
          Measure.restrict_add_restrict_compl hE]
      exact False.elim (hc0 (by
        have h1 : ∫ y, oneObs y ∂muA =
            p * ∫ y, oneObs y ∂(convexMix t1) +
            muA.real Eᶜ * ∫ y, oneObs y ∂(convexMix t2) := by
          have hf1 : Integrable (fun y => oneObs y) (convexMix t1) :=
            let _ := hcond1.1
            heq1 ▸ oneObs.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace oneObs)
          have hf2 : Integrable (fun y => oneObs y) (convexMix t2) :=
            let _ := hcond2.1
            heq2 ▸ oneObs.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace oneObs)
          conv_lhs => rw [hdecomp, heq1, heq2]
          rw [integral_add_measure (hf1.smul_measure (measure_ne_top _ _))
              (hf2.smul_measure (measure_ne_top _ _)),
            integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
          rfl
        rw [convexMix_invariant_and_oneObs.2.2.2.2.1, hmix1 t1 ht10 ht11,
          hmix1 t2 ht20 ht21] at h1
        have ht1_zero : t1 = 0 := by
          have hlin : (p * t1 + muA.real Eᶜ * t2) * (1 - 2 * alphaInf) = 0 := by
            calc (p * t1 + muA.real Eᶜ * t2) * (1 - 2 * alphaInf)
                = (p * ((1 - t1) * alphaInf + t1 * (1 - alphaInf)) +
                    muA.real Eᶜ * ((1 - t2) * alphaInf + t2 * (1 - alphaInf))) -
                  (p + muA.real Eᶜ) * alphaInf := by ring
              _ = alphaInf - 1 * alphaInf := by rw [← h1, hpsum]
              _ = 0 := by ring
          have hsum0 : p * t1 + muA.real Eᶜ * t2 = 0 :=
            (mul_eq_zero.mp hlin).resolve_right (by linarith)
          have hpt0 : p * t1 = 0 := le_antisymm
            (by linarith [mul_nonneg hpc0.le ht20]) (mul_nonneg hp0.le ht10)
          exact (mul_eq_zero.mp hpt0).resolve_left hp0.ne'
        rw [ht1_zero, show convexMix 0 = muA by simp [convexMix]] at heq1
        have heval := congrArg (fun ν : Measure Subshift => ν E) heq1
        rw [Measure.smul_apply, Measure.restrict_apply hE, Set.inter_self, smul_eq_mul,
          ENNReal.inv_mul_cancel h0 (measure_ne_top muA E)] at heval
        exact (prob_compl_eq_zero_iff hE).mpr heval.symm))
  have hergB : Ergodic shiftMap muB := by
    have _ : IsProbabilityMeasure muB := hinvB.1
    refine { measurable := shiftMap_continuous.measurable, map_eq := hinvB.2,
             aeconst_set := ?_ }
    intro E hE hEinv
    rw [eventuallyEmptyOrUniv_iff']
    by_cases h0 : muB E = 0
    · exact Or.inl (ae_eq_empty.mpr h0)
    · right
      rw [ae_eq_univ]
      by_contra hc0
      have hcond1 := cond_measure_invariant hinvB hE hEinv h0
      have hcond2 := cond_measure_invariant hinvB hE.compl
        (by rw [Set.preimage_compl, hEinv]) hc0
      obtain ⟨t1, ⟨⟨ht10, ht11⟩, heq1⟩, _⟩ := invariant_eq_convexMix hcond1
      obtain ⟨t2, ⟨⟨ht20, ht21⟩, heq2⟩, _⟩ := invariant_eq_convexMix hcond2
      let p : ℝ := muB.real E
      have hp0 : 0 < p := ENNReal.toReal_pos h0 (measure_ne_top muB E)
      have hpc0 : 0 < muB.real Eᶜ := ENNReal.toReal_pos hc0 (measure_ne_top muB Eᶜ)
      have hpsum : p + muB.real Eᶜ = 1 := by
        have hadd : muB E + muB Eᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hE.compl, union_compl_self, measure_univ]
        have hr := congrArg ENNReal.toReal hadd
        rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
      have hdecomp : muB = muB E • ((muB E)⁻¹ • muB.restrict E) +
          muB Eᶜ • ((muB Eᶜ)⁻¹ • muB.restrict Eᶜ) := by
        rw [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top muB E), one_smul,
          smul_smul, ENNReal.mul_inv_cancel hc0 (measure_ne_top muB Eᶜ), one_smul,
          Measure.restrict_add_restrict_compl hE]
      have h1 : ∫ y, oneObs y ∂muB =
          p * ∫ y, oneObs y ∂(convexMix t1) +
          muB.real Eᶜ * ∫ y, oneObs y ∂(convexMix t2) := by
        have hf1 : Integrable (fun y => oneObs y) (convexMix t1) :=
          let _ := hcond1.1
          heq1 ▸ oneObs.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace oneObs)
        have hf2 : Integrable (fun y => oneObs y) (convexMix t2) :=
          let _ := hcond2.1
          heq2 ▸ oneObs.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace oneObs)
        conv_lhs => rw [hdecomp, heq1, heq2]
        rw [integral_add_measure (hf1.smul_measure (measure_ne_top _ _))
            (hf2.smul_measure (measure_ne_top _ _)),
          integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
        rfl
      rw [convexMix_invariant_and_oneObs.2.2.2.2.2.1, hmix1 t1 ht10 ht11,
        hmix1 t2 ht20 ht21] at h1
      have ht1_one : t1 = 1 := by
        have hlin : (p * (1 - t1) + muB.real Eᶜ * (1 - t2)) * (1 - 2 * alphaInf) = 0 := by
          calc (p * (1 - t1) + muB.real Eᶜ * (1 - t2)) * (1 - 2 * alphaInf)
              = (p + muB.real Eᶜ) * (1 - alphaInf) -
                (p * ((1 - t1) * alphaInf + t1 * (1 - alphaInf)) +
                  muB.real Eᶜ * ((1 - t2) * alphaInf + t2 * (1 - alphaInf))) := by ring
            _ = 1 * (1 - alphaInf) - (1 - alphaInf) := by rw [hpsum, ← h1]
            _ = 0 := by ring
        have hsum0 : p * (1 - t1) + muB.real Eᶜ * (1 - t2) = 0 :=
          (mul_eq_zero.mp hlin).resolve_right (by linarith)
        have hpt0 : p * (1 - t1) = 0 := le_antisymm
          (by linarith [mul_nonneg hpc0.le (sub_nonneg.mpr ht21)])
          (mul_nonneg hp0.le (sub_nonneg.mpr ht11))
        linarith [(mul_eq_zero.mp hpt0).resolve_left hp0.ne']
      rw [ht1_one, show convexMix 1 = muB by simp [convexMix]] at heq1
      have heval := congrArg (fun ν : Measure Subshift => ν E) heq1
      rw [Measure.smul_apply, Measure.restrict_apply hE, Set.inter_self, smul_eq_mul,
        ENNReal.inv_mul_cancel h0 (measure_ne_top muB E)] at heval
      exact hc0 ((prob_compl_eq_zero_iff hE).mpr heval.symm)
  have hempty_other : ∀ t ∈ Ioo (0 : ℝ) 1, t ≠ 1 / 2 →
      genericPoints shiftMap (convexMix t) = ∅ := by
    rintro t ⟨ht0, ht1⟩ hne
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hc := hx oneObs
    rw [hmix1 t ht0.le ht1.le] at hc
    have hmem : (1 - t) * alphaInf + t * (1 - alphaInf) ∈
        ({alphaInf, 1 / 2, 1 - alphaInf} : Set ℝ) :=
      birkhoff_oneObs_spectrum_and_genericPoints.2.2.2.1 ▸ ⟨x, hc⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · nlinarith
    · apply hne; nlinarith
    · nlinarith
  have hextreme : {ν : Measure Subshift | IsProbabilityMeasure ν ∧ Ergodic shiftMap ν} =
      {muA, muB} := by
    ext ν; simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hp, herg⟩
      have _ : IsProbabilityMeasure ν := hp
      obtain ⟨t, ⟨⟨ht0, ht1⟩, rfl⟩, _⟩ := invariant_eq_convexMix ⟨hp, herg.map_eq⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · left; simp [convexMix]
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · right; simp [convexMix]
        · by_cases hhalf : t = 1 / 2
          · rw [hhalf] at herg
            exact False.elim (genericPoints_mu_fsigma_not_gdelta.2.2.2.2.2 herg)
          · have h1 := (ergodic_ae_mem_genericPoints shiftMap_continuous (convexMix t) herg).2
            rw [hempty_other t ⟨ht0', ht1'⟩ hhalf, measure_empty] at h1
            exact False.elim (zero_ne_one h1)
    · rintro (rfl | rfl)
      · exact ⟨hinvA.1, hergA⟩
      · exact ⟨hinvB.1, hergB⟩
  have hA1 : muA (genericPoints shiftMap muA) = 1 :=
    let _ := hinvA.1
    (ergodic_ae_mem_genericPoints shiftMap_continuous muA hergA).2
  have hB1 : muB (genericPoints shiftMap muB) = 1 :=
    let _ := hinvB.1
    (ergodic_ae_mem_genericPoints shiftMap_continuous muB hergB).2
  have hdAB := birkhoff_oneObs_spectrum_and_genericPoints.2.2.2.2.2.2
  have hBA0 : muB (genericPoints shiftMap muA) = 0 := by
    have _ := hinvB.1
    have hsub : genericPoints shiftMap muA ⊆ (genericPoints shiftMap muB)ᶜ :=
      fun x hxA hxB => Set.disjoint_left.mp hdAB hxA hxB
    exact measure_mono_null hsub ((prob_compl_eq_zero_iff
      (measurableSet_genericPoints_subshift muB)).mpr hB1)
  have hAB0 : muA (genericPoints shiftMap muB) = 0 := by
    have _ := hinvA.1
    have hsub : genericPoints shiftMap muB ⊆ (genericPoints shiftMap muA)ᶜ :=
      fun x hxB hxA => Set.disjoint_left.mp hdAB hxA hxB
    exact measure_mono_null hsub ((prob_compl_eq_zero_iff
      (measurableSet_genericPoints_subshift muA)).mpr hA1)
  have hcnt_zero : ∀ {ν : Measure Subshift}, IsInvariantProb shiftMap ν →
      ∀ {S : Set Subshift}, S.Countable → ν S = 0 := by
    intro ν hν S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact measure_empty
    · obtain ⟨e, rfl⟩ := hS.exists_eq_range hne
      rw [← iUnion_singleton_eq_range]
      exact measure_iUnion_null fun n => invariant_measure_singleton_zero hν (e n)
  have huncA : ¬ (genericPoints shiftMap muA).Countable := fun hc =>
    one_ne_zero (hA1.symm.trans (hcnt_zero hinvA hc))
  have huncB : ¬ (genericPoints shiftMap muB).Countable := fun hc =>
    one_ne_zero (hB1.symm.trans (hcnt_zero hinvB hc))
  have huncU : ¬ (univ : Set Subshift).Countable := fun hc => huncA (hc.mono (subset_univ _))
  have hnotGA : ¬ IsGδ (genericPoints shiftMap muA) := fun hG => by
    rcases (genericPoints_isGDelta_iff shiftMap_continuous shiftMap_isMinimal muA).mp hG with he |
      hu
    · rw [he, measure_empty] at hA1; exact zero_ne_one hA1
    · have : omegaPoint ∈ genericPoints shiftMap muA := hu ▸ mem_univ _
      exact Set.disjoint_left.mp birkhoff_oneObs_spectrum_and_genericPoints.2.2.2.2.1
        this omegaPoint_mem_genericPoints_mu
  have hnotGB : ¬ IsGδ (genericPoints shiftMap muB) := fun hG => by
    rcases (genericPoints_isGDelta_iff shiftMap_continuous shiftMap_isMinimal muB).mp hG with he |
      hu
    · rw [he, measure_empty] at hB1; exact zero_ne_one hB1
    · have : omegaPoint ∈ genericPoints shiftMap muB := hu ▸ mem_univ _
      exact Set.disjoint_left.mp birkhoff_oneObs_spectrum_and_genericPoints.2.2.2.2.2.1
        this omegaPoint_mem_genericPoints_mu
  exact ⟨hsimplex, fun _ hν => invariant_eq_convexMix hν, hergA, hergB, hextreme, hempty_other,
    hA1, hB1, hBA0, hAB0, huncA, huncB, hnotGA, hnotGB, huncU⟩

end ChoquetAndSpectrum

/-- The natural two-sided inverse-limit subshift in `Int -> Bool` associated with `subshiftSet`. -/
def twoSidedSet : Set (ℤ → Bool) :=
  {y : ℤ → Bool | ∀ k : ℤ, (fun n : ℕ => y (k + (n : ℤ))) ∈ subshiftSet}

/-- The compact metric space of two-sided configurations of the four-block minimal subshift. -/
abbrev TwoSidedSubshift : Type := ↑twoSidedSet

/-- Left-shift invariance of `twoSidedSet`. -/
theorem twoSidedShift_mem {y : ℤ → Bool} (hy : y ∈ twoSidedSet) :
    (fun k : ℤ => y (k + 1)) ∈ twoSidedSet := by
  intro k
  have h0 := hy (k + 1)
  have heq : (fun n : ℕ => y (k + (n : ℤ) + 1)) = (fun n : ℕ => y (k + 1 + (n : ℤ))) :=
    funext fun n => congrArg y (by ring)
  rwa [heq]

/-- Right-shift invariance of `twoSidedSet`. -/
theorem twoSidedUnshift_mem {y : ℤ → Bool} (hy : y ∈ twoSidedSet) :
    (fun k : ℤ => y (k - 1)) ∈ twoSidedSet := by
  intro k
  have h0 := hy (k - 1)
  have heq : (fun n : ℕ => y (k + (n : ℤ) - 1)) = (fun n : ℕ => y (k - 1 + (n : ℤ))) :=
    funext fun n => congrArg y (by ring)
  rwa [heq]

/-- The invertible shift homeomorphism on `TwoSidedSubshift`. -/
def twoSidedShift : TwoSidedSubshift ≃ₜ TwoSidedSubshift where
  toFun y := ⟨fun k => y.1 (k + 1), twoSidedShift_mem y.2⟩
  invFun y := ⟨fun k => y.1 (k - 1), twoSidedUnshift_mem y.2⟩
  left_inv y := Subtype.ext (funext fun k => congrArg y.1 (sub_add_cancel k 1))
  right_inv y := Subtype.ext (funext fun k => congrArg y.1 (add_sub_cancel_right k 1))
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun k : ℤ =>
    (continuous_apply (k + 1)).comp
      (continuous_subtype_val : Continuous (Subtype.val : TwoSidedSubshift → ℤ → Bool))) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun k : ℤ =>
    (continuous_apply (k - 1)).comp
      (continuous_subtype_val : Continuous (Subtype.val : TwoSidedSubshift → ℤ → Bool))) _

/-- Restriction to nonnegative coordinates maps `twoSidedSet` into `subshiftSet`. -/
theorem projPlus_mem (y : TwoSidedSubshift) : (fun n : ℕ => y.1 (n : ℤ)) ∈ subshiftSet := by
  simpa using y.2 0

/-- The natural factor projection `TwoSidedSubshift -> Subshift` restricting to `Nat`. -/
def projPlus (y : TwoSidedSubshift) : Subshift := ⟨fun n => y.1 (n : ℤ), projPlus_mem y⟩

/-- The bilateral `Int`-orbit map of `twoSidedShift` starting at `y`. -/
def biOrbit (y : TwoSidedSubshift) (k : ℤ) : TwoSidedSubshift :=
  if 0 ≤ k then (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[k.toNat] y
  else (twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[(-k).toNat] y

/-- The `A`-extended bilateral generic sequence agreeing with `omegaStar` on nonnegative integers
and with the `A`-branch backward ray on negative integers. -/
def biSeqA (z : ℤ) : Bool :=
  if 0 ≤ z then omegaStar z.toNat else branchSeqA (-z).toNat 0

/-- The `B`-extended bilateral generic sequence agreeing with `omegaStar` on nonnegative integers
and with the `B`-branch backward ray on negative integers. -/
def biSeqB (z : ℤ) : Bool :=
  if 0 ≤ z then omegaStar z.toNat else branchSeqB (-z).toNat 0

private theorem biSeq_mem_aux (br : ℕ → Subshift)
    (hsh : ∀ s, shiftMap (br (s + 1)) = br s)
    (h0 : ∀ s n, ¬ n < s → (br s).1 n = omegaStar (n - s)) :
    (fun z : ℤ => if 0 ≤ z then omegaStar z.toNat else (br (-z).toNat).1 0) ∈ twoSidedSet := by
  have haux : ∀ m t : ℕ, m ≤ t → shiftMap^[m] (br t) = br (t - m) := by
    intro m; induction m with
    | zero => intro t _; simp
    | succ r ih =>
      intro t hrt; obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      rw [Function.iterate_succ_apply, hsh, ih u (by omega)]; congr 1; omega
  intro k; by_cases hk : 0 ≤ k
  · have heq : (fun n : ℕ => if 0 ≤ k + (n : ℤ) then omegaStar (k + (n : ℤ)).toNat
        else (br (-(k + (n : ℤ))).toNat).1 0) =
        (shiftMap^[k.toNat] omegaPoint).1 := funext fun n => by
      simp [show 0 ≤ k + (n : ℤ) by omega, show (k + (n : ℤ)).toNat = k.toNat + n by omega,
        shiftMap_iterate_val, rawShift_iterate_apply, omegaPoint]
    rw [heq]; exact (shiftMap^[k.toNat] omegaPoint).2
  · have heq : (fun n : ℕ => if 0 ≤ k + (n : ℤ) then omegaStar (k + (n : ℤ)).toNat
        else (br (-(k + (n : ℤ))).toNat).1 0) = (br (-k).toNat).1 := funext fun n => by
      by_cases hn : n < (-k).toNat
      · rw [if_neg (by omega : ¬ 0 ≤ k + (n : ℤ))]
        have hi := congrFun (congrArg Subtype.val (haux n (-k).toNat hn.le)) 0
        simp only [shiftMap_iterate_val, rawShift_iterate_apply, add_zero] at hi
        rw [hi]; exact congrArg (fun t => (br t).1 0) (by omega)
      · rw [if_pos (by omega : 0 ≤ k + (n : ℤ)), h0 _ _ hn]; congr 1; omega
    rw [heq]; exact (br (-k).toNat).2

/-- Proof that `biSeqA` lies in `twoSidedSet`. -/
theorem biSeqA_mem_twoSidedSet : biSeqA ∈ twoSidedSet := by
  exact biSeq_mem_aux branchPointA branchPointA_shift fun s n hn => by
    change branchSeqA s n = _; unfold branchSeqA; rw [if_neg hn]

/-- Proof that `biSeqB` lies in `twoSidedSet`. -/
theorem biSeqB_mem_twoSidedSet : biSeqB ∈ twoSidedSet := by
  exact biSeq_mem_aux branchPointB branchPointB_shift fun s n hn => by
    change branchSeqB s n = _; unfold branchSeqB; rw [if_neg hn]

/-- The `A`-extended bilateral generic point in `TwoSidedSubshift`. -/
def biOmegaA : TwoSidedSubshift := ⟨biSeqA, biSeqA_mem_twoSidedSet⟩

/-- The `B`-extended bilateral generic point in `TwoSidedSubshift`. -/
def biOmegaB : TwoSidedSubshift := ⟨biSeqB, biSeqB_mem_twoSidedSet⟩

/-- Balanced empirical Borel probability measure on `TwoSidedSubshift` averaging `A_k` and `B_k`. -/
noncomputable def empTwoSided (k : ℕ) : MeasureTheory.Measure TwoSidedSubshift :=
  ((2 * blockLen k : ℕ) : ENNReal)⁻¹ •
    ∑ j ∈ Finset.range (2 * blockLen k),
      MeasureTheory.Measure.dirac
        ((twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[blockLen (k + 1) + j] biOmegaA)

/-- Proof that `empTwoSided k` is a Borel probability measure on `TwoSidedSubshift`. -/
theorem empTwoSided_isProb (k : ℕ) : MeasureTheory.IsProbabilityMeasure (empTwoSided k) := by
  refine ⟨?_⟩
  have hne : ((2 * blockLen k : ℕ) : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (blockLen_pos k)).ne'
  rw [empTwoSided, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.coe_finsetSum,
    Finset.sum_apply]
  simp only [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)

/-- The lifted symmetric shift-invariant Borel probability measure on `TwoSidedSubshift`. -/
noncomputable def muTwoSided : MeasureTheory.Measure TwoSidedSubshift :=
  (@Filter.limUnder (MeasureTheory.ProbabilityMeasure TwoSidedSubshift)
    MeasureTheory.ProbabilityMeasure.instTopologicalSpace
    ℕ ⟨⟨empTwoSided 0, empTwoSided_isProb 0⟩⟩ Filter.atTop
    (fun k : ℕ => ⟨empTwoSided k, empTwoSided_isProb k⟩)).toMeasure

section TwoSidedSystem

open scoped ENNReal
open Filter Finset MeasureTheory Set Topology

private def natToIntBij : ℕ ≃ ℤ := Equiv.intEquivNat.symm

private def twoSidedEncSet : Set (ℕ → Bool) :=
  {w | (fun z : ℤ => w (natToIntBij.symm z)) ∈ twoSidedSet}

private def twoSidedHomeo : TwoSidedSubshift ≃ₜ ↑twoSidedEncSet where
  toFun y := ⟨fun n => y.1 (natToIntBij n), by simp [twoSidedEncSet, y.2]⟩
  invFun w := ⟨fun z => w.1 (natToIntBij.symm z), w.2⟩
  left_inv y := Subtype.ext (funext fun z => by simp)
  right_inv w := Subtype.ext (funext fun n => by simp)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun n : ℕ =>
    (continuous_apply (natToIntBij n)).comp
      (continuous_subtype_val : Continuous (Subtype.val : TwoSidedSubshift → ℤ → Bool)))
    fun y => by simp [twoSidedEncSet, y.2]
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun z : ℤ =>
    (continuous_apply (natToIntBij.symm z)).comp
      (continuous_subtype_val : Continuous (Subtype.val : ↑twoSidedEncSet → ℕ → Bool))) _

private theorem isClosed_twoSidedSet : IsClosed twoSidedSet := by
  have heq : twoSidedSet =
      ⋂ k : ℤ, (fun y : ℤ → Bool => fun n : ℕ => y (k + (n : ℤ))) ⁻¹' subshiftSet := by
    ext y; simp [twoSidedSet]
  rw [heq]
  exact isClosed_iInter fun k => (isClosed_closure : IsClosed subshiftSet).preimage
    (continuous_pi fun n : ℕ => continuous_apply (k + (n : ℤ)))

private theorem twoSided_compactSpace : CompactSpace TwoSidedSubshift :=
  isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset isCompact_univ isClosed_twoSidedSet
    (subset_univ _))

private theorem projPlus_continuous : Continuous projPlus :=
  Continuous.subtype_mk (continuous_pi fun n : ℕ =>
    (continuous_apply (n : ℤ)).comp
      (continuous_subtype_val : Continuous (Subtype.val : TwoSidedSubshift → ℤ → Bool))) _

private theorem twoSidedShift_iterate_val (n : ℕ) (y : TwoSidedSubshift) (k : ℤ) :
    ((twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[n] y).1 k = y.1 (k + (n : ℤ)) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 : (twoSidedShift ((twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[m] y)).1 k =
        ((twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[m] y).1 (k + 1) := by
      simp [twoSidedShift]
    rw [h1, ih (k + 1)]; exact congrArg y.1 (by push_cast; ring)

private theorem twoSidedUnshift_iterate_val (n : ℕ) (y : TwoSidedSubshift) (k : ℤ) :
    ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[n] y).1 k = y.1 (k - (n : ℤ)) := by
  induction n generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have h1 : (twoSidedShift.symm
        ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[m] y)).1 k =
        ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[m] y).1 (k - 1) := by
      simp [twoSidedShift]
    rw [h1, ih (k - 1)]; exact congrArg y.1 (by push_cast; ring)

private theorem biOrbit_val (y : TwoSidedSubshift) (m k : ℤ) :
    (biOrbit y m).1 k = y.1 (k + m) := by
  unfold biOrbit
  by_cases hm : 0 ≤ m
  · rw [if_pos hm, twoSidedShift_iterate_val, Int.toNat_of_nonneg hm]
  · have hnm : 0 ≤ -m := by omega
    rw [if_neg hm, twoSidedUnshift_iterate_val, Int.toNat_of_nonneg hnm]
    exact congrArg y.1 (by ring)

private theorem biOrbit_add (y : TwoSidedSubshift) (a b : ℤ) :
    biOrbit (biOrbit y a) b = biOrbit y (a + b) :=
  Subtype.ext (funext fun k => by
    rw [biOrbit_val, biOrbit_val, biOrbit_val]; exact congrArg y.1 (by ring))

private theorem projPlus_iterate (n : ℕ) (y : TwoSidedSubshift) :
    projPlus ((twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[n] y) =
      shiftMap^[n] (projPlus y) := by
  apply Subtype.ext; funext i
  change ((twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[n] y).1 (i : ℤ) = _
  rw [twoSidedShift_iterate_val, shiftMap_iterate_val, rawShift_iterate_apply]
  change y.1 ((i : ℤ) + (n : ℤ)) = y.1 (((n + i : ℕ) : ℤ))
  exact congrArg y.1 (by push_cast; ring)

private theorem twoSidedShift_isMinimal :
    IsMinimalSystem (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) := by
  intro A hAcl ⟨y, hyA⟩ hTA
  have hiter : ∀ n : ℕ, (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[n] y ∈ A := by
    intro n; induction n with
    | zero => exact hyA
    | succ m ih => rw [Function.iterate_succ_apply']; exact hTA ⟨_, ih, rfl⟩
  refine eq_univ_of_forall fun w => hAcl.closure_eq ▸ mem_closure_iff_nhds.mpr fun U hU => ?_
  rw [nhds_subtype_eq_comap] at hU
  rw [mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, t, htn, hsub⟩ := hV
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ k ∈ I, -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ) := by
    refine ⟨I.sup (fun k => k.natAbs), fun k hk => ?_⟩
    have hle : k.natAbs ≤ I.sup (fun j => j.natAbs) := Finset.le_sup hk
    omega
  let w' : Subshift := projPlus ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] w)
  let W : Set Subshift := {x : Subshift | ∀ i : Fin (2 * M + 1), x.1 i.1 = w'.1 i.1}
  have hWopen : IsOpen W := by
    have heq : W = ⋂ i : Fin (2 * M + 1), {x : Subshift | x.1 i.1 = !(w'.1 i.1)}ᶜ := by
      ext x
      change (∀ i : Fin (2 * M + 1), x.1 i.1 = w'.1 i.1) ↔ _
      simp only [Set.mem_iInter, Set.mem_compl_iff]
      exact forall_congr' fun i => by
        change x.1 i.1 = w'.1 i.1 ↔ ¬ x.1 i.1 = !(w'.1 i.1)
        cases w'.1 i.1 <;> cases x.1 i.1 <;> simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      (isClosed_eq ((continuous_apply i.1).comp continuous_subtype_val)
        continuous_const).isOpen_compl
  obtain ⟨_, hxW, ⟨m, rfl⟩⟩ :=
    (isMinimal_orbit_dense shiftMap_continuous shiftMap_isMinimal (projPlus y)).inter_open_nonempty
      W hWopen ⟨w', fun _ => rfl⟩
  have hmem : (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[m + M] y ∈ U := by
    apply hVU; apply hsub
    intro k hk
    obtain ⟨hk1, hk2⟩ := hM k hk
    let idx : ℕ := (k + (M : ℤ)).toNat
    have hidx : idx < 2 * M + 1 := by omega
    have hmatch := hxW ⟨idx, hidx⟩
    rw [shiftMap_iterate_val, rawShift_iterate_apply] at hmatch
    change y.1 (((m + idx : ℕ) : ℤ)) =
      ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] w).1 (idx : ℤ) at hmatch
    rw [twoSidedUnshift_iterate_val] at hmatch
    have heq : ((twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[m + M] y).1 k = w.1 k := by
      rw [twoSidedShift_iterate_val]
      have h1 : k + ((m + M : ℕ) : ℤ) = ((m + idx : ℕ) : ℤ) := by omega
      have h2 : (idx : ℤ) - (M : ℤ) = k := by omega
      rw [h1, hmatch, h2]
    rw [heq]; exact mem_of_mem_nhds (htn k)
  exact ⟨_, hmem, hiter (m + M)⟩

private theorem twoSidedShift_not_periodic (y : TwoSidedSubshift) {p : ℕ} (hp : 0 < p) :
    (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[p] y ≠ y := fun h =>
  subshift_not_periodic (projPlus y) hp (by rw [← projPlus_iterate, h])

private theorem biOrbit_injective (y : TwoSidedSubshift) : Function.Injective (biOrbit y) := by
  intro a b hab
  rcases lt_trichotomy a b with h | rfl | h
  · exfalso
    let p : ℕ := (b - a).toNat
    have hp : 0 < p := by omega
    have hper : (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[p] (biOrbit y a) =
        biOrbit y a := by
      have h1 : (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[p] (biOrbit y a) =
          biOrbit (biOrbit y a) (p : ℤ) := by simp [biOrbit]
      rw [h1, biOrbit_add, show a + (p : ℤ) = b by omega, hab]
    exact twoSidedShift_not_periodic (biOrbit y a) hp hper
  · rfl
  · exfalso
    let p : ℕ := (a - b).toNat
    have hp : 0 < p := by omega
    have hper : (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[p] (biOrbit y b) =
        biOrbit y b := by
      have h1 : (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[p] (biOrbit y b) =
          biOrbit (biOrbit y b) (p : ℤ) := by simp [biOrbit]
      rw [h1, biOrbit_add, show b + (p : ℤ) = a by omega, hab]
    exact twoSidedShift_not_periodic (biOrbit y b) hp hper

private noncomputable def twoSidedCyl (M L : ℕ) (u : Fin L → Bool) : C(TwoSidedSubshift, ℝ) :=
  (cylInd L u).comp ⟨fun y =>
    projPlus ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] y),
    projPlus_continuous.comp (twoSidedShift.symm.continuous.iterate M)⟩

private theorem twoSided_uniform_approx (g : C(TwoSidedSubshift, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M L : ℕ) (coef : (Fin L → Bool) → ℝ),
      ∀ y : TwoSidedSubshift,
        |g y - ∑ u : Fin L → Bool, coef u * twoSidedCyl M L u y| < ε := by
  have _ : CompactSpace TwoSidedSubshift := twoSided_compactSpace
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let msE : MetricSpace ↑twoSidedEncSet := @Subtype.metricSpace (ℕ → Bool) twoSidedEncSet ms0
  have _ : CompactSpace ↑twoSidedEncSet := twoSidedHomeo.compactSpace
  let _ : MetricSpace ↑twoSidedEncSet := msE
  have huc : @UniformContinuous ↑twoSidedEncSet ℝ msE.toUniformSpace _
      (fun w : ↑twoSidedEncSet => g (twoSidedHomeo.symm w)) :=
    @CompactSpace.uniformContinuous_of_continuous ↑twoSidedEncSet ℝ msE.toUniformSpace _
      twoSidedHomeo.compactSpace _ (g.continuous.comp twoSidedHomeo.symm.continuous)
  obtain ⟨δ, hδ, hclose⟩ := (@Metric.uniformContinuous_iff ↑twoSidedEncSet ℝ
    msE.toPseudoMetricSpace _ _).mp huc ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let fn : ℕ → ℕ := fun n => (natToIntBij n).natAbs
  let M : ℕ := (range (K + 1)).sup fn
  let L : ℕ := 2 * M + 1
  have hclose_cyl : ∀ y z : TwoSidedSubshift,
      (∀ i : Fin L,
        (projPlus ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] y)).1 i.1 =
        (projPlus ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] z)).1 i.1) →
      |g y - g z| < ε := by
    intro y z hmatch
    have hcyl : (twoSidedHomeo y).1 ∈ PiNat.cylinder (twoSidedHomeo z).1 (K + 1) := by
      refine PiNat.mem_cylinder_iff.mpr fun n hn => ?_
      have habs : (natToIntBij n).natAbs ≤ M :=
        Finset.le_sup (f := fn) (Finset.mem_range.mpr hn)
      let idx : ℕ := (natToIntBij n + (M : ℤ)).toNat
      have hidx : idx < L := by omega
      have hm := hmatch ⟨idx, hidx⟩
      change ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] y).1 (idx : ℤ) =
        ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] z).1 (idx : ℤ) at hm
      rw [twoSidedUnshift_iterate_val, twoSidedUnshift_iterate_val,
        show (idx : ℤ) - (M : ℤ) = natToIntBij n by omega] at hm
      simpa [twoSidedHomeo] using hm
    have hd : dist (twoSidedHomeo y) (twoSidedHomeo z) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
      (PiNat.mem_cylinder_iff_dist_le (x := (twoSidedHomeo z).1)
        (y := (twoSidedHomeo y).1) (n := K + 1)).mp hcyl
    have hlt : dist (twoSidedHomeo y) (twoSidedHomeo z) < δ :=
      lt_of_le_of_lt hd (lt_trans
        (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self K)) hK)
    simpa [Real.dist_eq] using hclose hlt
  have hcoef : ∀ u : Fin L → Bool, ∃ c : ℝ, ∀ y : TwoSidedSubshift,
      (∀ i : Fin L,
        (projPlus ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] y)).1 i.1 = u i) →
      |g y - c| < ε := fun u => by
    by_cases hex : ∃ z : TwoSidedSubshift, ∀ i : Fin L,
        (projPlus ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] z)).1 i.1 = u i
    · obtain ⟨z, hz⟩ := hex
      exact ⟨g z, fun y hy => hclose_cyl y z fun i => (hy i).trans (hz i).symm⟩
    · exact ⟨0, fun y hy => False.elim (hex ⟨y, hy⟩)⟩
  choose coef hcc using hcoef
  refine ⟨M, L, coef, fun y => ?_⟩
  let uy : Fin L → Bool := fun i =>
    (projPlus ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] y)).1 i.1
  have hsum : ∑ u : Fin L → Bool, coef u * twoSidedCyl M L u y = coef uy := by
    rw [Finset.sum_eq_single uy]
    · have ht : twoSidedCyl M L uy y = 1 := if_pos fun _ => rfl
      rw [ht, mul_one]
    · intro u _ hne
      have hf : twoSidedCyl M L u y = 0 := if_neg fun hall => hne (funext fun i => (hall i).symm)
      rw [hf, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ uy))
  rw [hsum]
  exact hcc uy y fun _ => rfl

private theorem muTwoSided_spec :
    IsInvariantProb (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided ∧
    muTwoSided.map projPlus = mu ∧
    (∀ (M L : ℕ) (u : Fin L → Bool),
      ∫ y, twoSidedCyl M L u y ∂muTwoSided = ∫ x, cylInd L u x ∂mu) ∧
    (∀ y : TwoSidedSubshift,
      y ∈ genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided ↔
        projPlus y ∈ genericPoints shiftMap mu) := by
  have _ : CompactSpace TwoSidedSubshift := twoSided_compactSpace
  have _ : CompactSpace Subshift := subshift_compactSpace
  have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
  have hborel2 : BorelSpace TwoSidedSubshift := Subtype.borelSpace twoSidedSet
  have _ : BorelSpace TwoSidedSubshift := hborel2
  have hmu_inv := convexMix_invariant_and_oneObs.2.2.1
  have _ : IsProbabilityMeasure mu := hmu_inv.1
  let T2 : TwoSidedSubshift → TwoSidedSubshift := twoSidedShift
  have hT2 : Continuous T2 := twoSidedShift.continuous
  have hproj_biA : projPlus biOmegaA = omegaPoint :=
    Subtype.ext (funext fun n => by simp [projPlus, biOmegaA, biSeqA, omegaPoint])
  have hemp_int : ∀ k (g : C(TwoSidedSubshift, ℝ)),
      ∫ y, g y ∂(empTwoSided k) =
        (∑ j ∈ range (2 * blockLen k), g (T2^[blockLen (k + 1) + j] biOmegaA)) /
          ((2 * blockLen k : ℕ) : ℝ) := fun k g => by
    simp only [empTwoSided, integral_smul_measure,
      integral_finsetSum_measure (fun _ _ =>
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)),
      integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul, T2]
  have hemp_shift : ∀ k (M : ℕ) (g : C(TwoSidedSubshift, ℝ)) {B : ℝ},
      (∀ y, |g y| ≤ B) →
      |∫ y, g (T2^[M] y) ∂(empTwoSided k) - ∫ y, g y ∂(empTwoSided k)| ≤
        (2 * (M : ℝ) * B) / ((2 * blockLen k : ℕ) : ℝ) := by
    intro k M g B hB
    have hpos : (0 : ℝ) < ((2 * blockLen k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (blockLen_pos k))
    let gM : C(TwoSidedSubshift, ℝ) := g.comp ⟨T2^[M], hT2.iterate M⟩
    change |∫ y, gM y ∂(empTwoSided k) - ∫ y, g y ∂(empTwoSided k)| ≤ _
    rw [hemp_int, hemp_int, ← sub_div, abs_div, abs_of_pos hpos]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have hstep : ∀ m : ℕ,
        |(∑ j ∈ range (2 * blockLen k), g (T2^[m] (T2^[blockLen (k + 1) + j] biOmegaA))) -
          (∑ j ∈ range (2 * blockLen k), g (T2^[blockLen (k + 1) + j] biOmegaA))| ≤
        2 * (m : ℝ) * B := by
      intro m; induction m with
      | zero => simp
      | succ s ih =>
        have hone : |(∑ j ∈ range (2 * blockLen k),
              g (T2^[s + 1] (T2^[blockLen (k + 1) + j] biOmegaA))) -
            (∑ j ∈ range (2 * blockLen k),
              g (T2^[s] (T2^[blockLen (k + 1) + j] biOmegaA)))| ≤ 2 * B := by
          let seq : ℕ → ℝ := fun j => g (T2^[s + (blockLen (k + 1) + j)] biOmegaA)
          have h1 : ∀ j, g (T2^[s + 1] (T2^[blockLen (k + 1) + j] biOmegaA)) = seq (j + 1) :=
            fun j => by
              simp only [seq, ← Function.iterate_add_apply]
              congr 2; omega
          have h2 : ∀ j, g (T2^[s] (T2^[blockLen (k + 1) + j] biOmegaA)) = seq j :=
            fun j => by simp only [seq, ← Function.iterate_add_apply]
          simp_rw [h1, h2]
          have hs1 := sum_range_succ seq (2 * blockLen k)
          have hs2 := sum_range_succ' seq (2 * blockLen k)
          have htel : (∑ j ∈ range (2 * blockLen k), seq (j + 1)) -
              (∑ j ∈ range (2 * blockLen k), seq j) = seq (2 * blockLen k) - seq 0 := by linarith
          rw [htel]
          linarith [abs_sub (seq (2 * blockLen k)) (seq 0),
            hB (T2^[s + (blockLen (k + 1) + 2 * blockLen k)] biOmegaA),
            hB (T2^[s + (blockLen (k + 1) + 0)] biOmegaA)]
        have htri := abs_sub_le
          (∑ j ∈ range (2 * blockLen k), g (T2^[s + 1] (T2^[blockLen (k + 1) + j] biOmegaA)))
          (∑ j ∈ range (2 * blockLen k), g (T2^[s] (T2^[blockLen (k + 1) + j] biOmegaA)))
          (∑ j ∈ range (2 * blockLen k), g (T2^[blockLen (k + 1) + j] biOmegaA))
        rw [Nat.cast_succ]; linarith
    exact hstep M
  have hmu_int : ∀ g : C(Subshift, ℝ),
      ∫ x, g x ∂mu = (∫ x, g x ∂muA + ∫ x, g x ∂muB) / 2 := fun g => by
    have _ : IsProbabilityMeasure muA := convexMix_invariant_and_oneObs.1.1
    have _ : IsProbabilityMeasure muB := convexMix_invariant_and_oneObs.2.1.1
    have hgA : Integrable (fun x => g x) muA :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    have hgB : Integrable (fun x => g x) muB :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    change ∫ x, g x ∂(convexMix (1 / 2)) = _
    unfold convexMix
    rw [integral_add_measure (hgA.smul_measure ENNReal.ofReal_ne_top)
        (hgB.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨_, _, hAtend⟩ := empProb_converges (fun k => blockLen (k + 1)) BlockTag.A (Or.inl rfl)
    (fun k _ hi => omegaStar_embed_A k hi) empMeasureA empMeasureA_isProb (fun _ => rfl)
  obtain ⟨_, _, hBtend⟩ := empProb_converges (fun k => blockLen (k + 1) + blockLen k) BlockTag.B
    (Or.inr rfl) (fun k _ hi => omegaStar_embed_B k hi) empMeasureB empMeasureB_isProb
    (fun _ => rfl)
  have hcyl_tend : ∀ (M L : ℕ) (u : Fin L → Bool),
      Tendsto (fun k => ∫ y, twoSidedCyl M L u y ∂(empTwoSided k))
        atTop (𝓝 (∫ x, cylInd L u x ∂mu)) := by
    intro M L u
    have hbase : ∀ k,
        ∫ y, twoSidedCyl M L u (T2^[M] y) ∂(empTwoSided k) =
          (∫ x, cylInd L u x ∂(empMeasureA k) + ∫ x, cylInd L u x ∂(empMeasureB k)) / 2 := by
      intro k
      have hcan : ∀ y, twoSidedCyl M L u (T2^[M] y) = cylInd L u (projPlus y) := fun y => by
        have hinv :
            (twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] (T2^[M] y) = y := by
          induction M with
          | zero => rfl
          | succ s ih =>
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
              twoSidedShift.symm_apply_apply, ih]
        change cylInd L u (projPlus ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M]
          (T2^[M] y))) = _
        rw [hinv]
      let f0 : C(TwoSidedSubshift, ℝ) := (cylInd L u).comp ⟨projPlus, projPlus_continuous⟩
      have hfeq : (fun y => twoSidedCyl M L u (T2^[M] y)) = fun y => f0 y := funext hcan
      rw [hfeq]
      have heq_f : ∀ j, f0 (T2^[blockLen (k + 1) + j] biOmegaA) =
          cylInd L u (shiftMap^[blockLen (k + 1) + j] omegaPoint) := fun j => by
        change cylInd L u (projPlus (T2^[blockLen (k + 1) + j] biOmegaA)) = _
        rw [projPlus_iterate, hproj_biA]
      rw [hemp_int, empMeasureA, empMeasureB, empMeasure_integral, empMeasure_integral]
      simp_rw [heq_f]
      have hsp : ∑ j ∈ range (2 * blockLen k),
          cylInd L u (shiftMap^[blockLen (k + 1) + j] omegaPoint) =
          (∑ j ∈ range (blockLen k), cylInd L u (shiftMap^[blockLen (k + 1) + j] omegaPoint)) +
          (∑ j ∈ range (blockLen k),
            cylInd L u (shiftMap^[blockLen (k + 1) + blockLen k + j] omegaPoint)) := by
        rw [two_mul, sum_range_add]
        congr 1
        exact sum_congr rfl fun j _ => by rw [Nat.add_assoc]
      have hpne : (blockLen k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos k).ne'
      rw [hsp, Nat.cast_mul, Nat.cast_ofNat]; field_simp
    have hbase_tend : Tendsto (fun k => ∫ y, twoSidedCyl M L u (T2^[M] y) ∂(empTwoSided k))
        atTop (𝓝 (∫ x, cylInd L u x ∂mu)) := by
      simp_rw [hbase, hmu_int (cylInd L u)]
      exact ((hAtend (cylInd L u)).add (hBtend (cylInd L u))).div_const 2
    have hdiff : Tendsto (fun k => ∫ y, twoSidedCyl M L u y ∂(empTwoSided k) -
        ∫ y, twoSidedCyl M L u (T2^[M] y) ∂(empTwoSided k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_)
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp blockLen_strictMono.tendsto_atTop) :
          Tendsto (fun k : ℕ => (M : ℝ) / (blockLen k : ℝ)) atTop (𝓝 0)))
      rw [Real.norm_eq_abs, abs_sub_comm]
      have hb := hemp_shift k M (twoSidedCyl M L u) (B := 1) fun y => by
        change |if _ then (1 : ℝ) else 0| ≤ 1; split_ifs <;> norm_num
      have hsimp : (2 * (M : ℝ) * 1) / ((2 * blockLen k : ℕ) : ℝ) =
          (M : ℝ) / (blockLen k : ℝ) := by
        have hpne : (blockLen k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos k).ne'
        rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp
      rwa [hsimp] at hb
    simpa using hbase_tend.add hdiff
  let seq : ℕ → ProbabilityMeasure TwoSidedSubshift := fun k =>
    ⟨empTwoSided k, empTwoSided_isProb k⟩
  have hall_cauchy : ∀ g : C(TwoSidedSubshift, ℝ),
      CauchySeq (fun k => ∫ y, g y ∂(empTwoSided k)) := fun g => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, L, coef, happrox⟩ := twoSided_uniform_approx g (show 0 < ε / 3 by linarith)
    let app : C(TwoSidedSubshift, ℝ) := ∑ u : Fin L → Bool, coef u • twoSidedCyl M L u
    have hpt : ∀ y, |g y - app y| ≤ ε / 3 := fun y => by
      have hv : app y = ∑ u : Fin L → Bool, coef u * twoSidedCyl M L u y := by simp [app]
      rw [hv]; exact (happrox y).le
    have happ_t : Tendsto (fun k => ∫ y, app y ∂(empTwoSided k))
        atTop (𝓝 (∑ u : Fin L → Bool, coef u * ∫ x, cylInd L u x ∂mu)) := by
      have heq : ∀ k, ∫ y, app y ∂(empTwoSided k) =
          ∑ u : Fin L → Bool, coef u * ∫ y, twoSidedCyl M L u y ∂(empTwoSided k) := fun k => by
        have _ := empTwoSided_isProb k
        have hfn : (fun y => app y) =
            fun y => ∑ u : Fin L → Bool, coef u * twoSidedCyl M L u y := by
          ext y; simp [app]
        rw [hfn, integral_finsetSum univ fun u _ =>
          ((twoSidedCyl M L u).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul _]
        exact sum_congr rfl fun u _ => integral_const_mul (coef u) _
      simp_rw [heq]
      exact tendsto_finsetSum univ fun u _ => (hcyl_tend M L u).const_mul (coef u)
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp happ_t.cauchySeq (ε / 3) (by linarith)
    have hdiff : ∀ k, |∫ y, g y ∂(empTwoSided k) - ∫ y, app y ∂(empTwoSided k)| ≤ ε / 3 :=
      fun k => by
        have _ := empTwoSided_isProb k
        have hgi : Integrable (fun y => g y) (empTwoSided k) :=
          g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
        have hai : Integrable (fun y => app y) (empTwoSided k) :=
          app.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace app)
        rw [← integral_sub hgi hai, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle := integral_mono (hgi.sub hai).norm (integrable_const (ε / 3))
          (fun y => (Real.norm_eq_abs _).trans_le (hpt y))
        have hrhs : ∫ _ : TwoSidedSubshift, (ε / 3) ∂(empTwoSided k) = ε / 3 := by
          simp [probReal_univ]
        exact hle.trans_eq hrhs
    refine ⟨K, fun a ha b hb => ?_⟩
    have hab : |∫ y, app y ∂(empTwoSided a) - ∫ y, app y ∂(empTwoSided b)| < ε / 3 := by
      simpa [Real.dist_eq] using hK a ha b hb
    rw [Real.dist_eq]
    have h1 := abs_sub_le (∫ y, g y ∂(empTwoSided a)) (∫ y, app y ∂(empTwoSided a))
      (∫ y, g y ∂(empTwoSided b))
    have h2 := abs_sub_le (∫ y, app y ∂(empTwoSided a)) (∫ y, app y ∂(empTwoSided b))
      (∫ y, g y ∂(empTwoSided b))
    rw [abs_sub_comm (∫ y, app y ∂(empTwoSided b)) (∫ y, g y ∂(empTwoSided b))] at h2
    linarith [hdiff a, hdiff b]
  let u0 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨plim, _, hplim⟩ := isCompact_univ.ultrafilter_le_nhds' (u0.map seq) Filter.univ_mem
  have hplim_int : ∀ g : C(TwoSidedSubshift, ℝ),
      Tendsto (fun k => ∫ y, g y ∂(empTwoSided k)) atTop (𝓝 (∫ y, g y ∂(plim : Measure _))) :=
    fun g => by
      obtain ⟨cg, hcg⟩ := cauchySeq_tendsto_of_complete (hall_cauchy g)
      obtain ⟨B, _, hB⟩ := continuousMap_abs_bound g
      have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplim
        ⟨g, 2 * B, fun x y => by
          change |g x - g y| ≤ 2 * B
          have hab : |g x - g y| ≤ |g x| + |g y| := by
            simpa using abs_sub_le (g x) 0 (g y)
          linarith [hB x, hB y]⟩
      rwa [tendsto_nhds_unique (hcg.mono_left (Ultrafilter.of_le atTop)) h2] at hcg
  have hseq_t : Tendsto seq atTop (𝓝 plim) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => hplim_int g.toContinuousMap
  have hmu2_eq : muTwoSided = (plim : Measure TwoSidedSubshift) := by
    have _ : Nonempty (ProbabilityMeasure TwoSidedSubshift) := ⟨seq 0⟩
    exact congrArg ProbabilityMeasure.toMeasure hseq_t.limUnder_eq
  have hprob2 : IsProbabilityMeasure muTwoSided := hmu2_eq ▸ plim.prop
  have _ : IsProbabilityMeasure muTwoSided := hprob2
  have hint2 : ∀ g : C(TwoSidedSubshift, ℝ),
      Tendsto (fun k => ∫ y, g y ∂(empTwoSided k)) atTop (𝓝 (∫ y, g y ∂muTwoSided)) := by
    simpa [hmu2_eq] using hplim_int
  have hcyl_eq : ∀ (M L : ℕ) (u : Fin L → Bool),
      ∫ y, twoSidedCyl M L u y ∂muTwoSided = ∫ x, cylInd L u x ∂mu :=
    fun M L u => tendsto_nhds_unique (hint2 (twoSidedCyl M L u)) (hcyl_tend M L u)
  have hinv2 : muTwoSided.map T2 = muTwoSided := by
    have _ : IsProbabilityMeasure (muTwoSided.map T2) :=
      (Measure.isProbabilityMeasure_map_iff hT2.measurable.aemeasurable).2 ‹_›
    have heq_int : ∀ g : C(TwoSidedSubshift, ℝ),
        ∫ y, g y ∂(muTwoSided.map T2) = ∫ y, g y ∂muTwoSided := fun g => by
      rw [integral_map hT2.measurable.aemeasurable g.continuous.aestronglyMeasurable]
      obtain ⟨B, _, hB⟩ := continuousMap_abs_bound g
      let gT : C(TwoSidedSubshift, ℝ) := g.comp ⟨T2, hT2⟩
      have hdiff : Tendsto (fun k => ∫ y, gT y ∂(empTwoSided k) - ∫ y, g y ∂(empTwoSided k))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => ?_)
          ((tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp blockLen_strictMono.tendsto_atTop) :
            Tendsto (fun k : ℕ => B / (blockLen k : ℝ)) atTop (𝓝 0)))
        rw [Real.norm_eq_abs]
        have hb := hemp_shift k 1 g hB
        have hs : (2 * ((1 : ℕ) : ℝ) * B) / ((2 * blockLen k : ℕ) : ℝ) =
            B / (blockLen k : ℝ) := by
          have hpne : (blockLen k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos k).ne'
          rw [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]; field_simp
        rwa [hs] at hb
      exact tendsto_nhds_unique (hint2 gT) (by simpa using (hint2 g).add hdiff)
    have hfin : (⟨muTwoSided.map T2, inferInstance⟩ : FiniteMeasure TwoSidedSubshift) =
        ⟨muTwoSided, inferInstance⟩ := by
      exact FiniteMeasure.ext_of_forall_integral_eq fun g => heq_int g.toContinuousMap
    exact congrArg (fun ν : FiniteMeasure TwoSidedSubshift => (ν : Measure TwoSidedSubshift)) hfin
  have hfactor : muTwoSided.map projPlus = mu := by
    let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    let _ : MetricSpace Subshift := @Subtype.metricSpace (ℕ → Bool) subshiftSet ms0
    have _ : IsProbabilityMeasure (muTwoSided.map projPlus) :=
      (Measure.isProbabilityMeasure_map_iff projPlus_continuous.measurable.aemeasurable).2 ‹_›
    refine probMeasure_eq_of_integral_eq fun f => ?_
    rw [integral_map projPlus_continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    let fp : C(TwoSidedSubshift, ℝ) := f.comp ⟨projPlus, projPlus_continuous⟩
    have hfp_eq : ∀ k, ∫ y, fp y ∂(empTwoSided k) =
        (∫ x, f x ∂(empMeasureA k) + ∫ x, f x ∂(empMeasureB k)) / 2 := fun k => by
      rw [hemp_int, empMeasureA, empMeasureB, empMeasure_integral, empMeasure_integral]
      have hsh : ∀ j, fp (T2^[blockLen (k + 1) + j] biOmegaA) =
          f (shiftMap^[blockLen (k + 1) + j] omegaPoint) := fun j => by
        change f (projPlus (T2^[blockLen (k + 1) + j] biOmegaA)) = _
        rw [projPlus_iterate, hproj_biA]
      simp_rw [hsh]
      rw [two_mul, sum_range_add]
      have h2 : ∑ j ∈ range (blockLen k),
          f (shiftMap^[blockLen (k + 1) + (blockLen k + j)] omegaPoint) =
          ∑ j ∈ range (blockLen k),
            f (shiftMap^[blockLen (k + 1) + blockLen k + j] omegaPoint) :=
        sum_congr rfl fun j _ => by rw [Nat.add_assoc]
      rw [h2, Nat.cast_add, ← two_mul]
      have hpne : (blockLen k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos k).ne'
      field_simp
    have ht : Tendsto (fun k => ∫ y, fp y ∂(empTwoSided k)) atTop (𝓝 (∫ x, f x ∂mu)) := by
      simp_rw [hfp_eq, hmu_int f]
      exact ((hAtend f).add (hBtend f)).div_const 2
    exact tendsto_nhds_unique (hint2 fp) ht
  have hgen_iff : ∀ y : TwoSidedSubshift,
      y ∈ genericPoints T2 muTwoSided ↔ projPlus y ∈ genericPoints shiftMap mu := fun y => by
    constructor
    · intro hy f
      let fp : C(TwoSidedSubshift, ℝ) := f.comp ⟨projPlus, projPlus_continuous⟩
      have h0 := hy fp
      have hint_eq : ∫ z, fp z ∂muTwoSided = ∫ x, f x ∂mu := by
        rw [← hfactor, integral_map projPlus_continuous.measurable.aemeasurable
          f.continuous.aestronglyMeasurable]
        rfl
      have hba_eq : ∀ N, birkhoffAverage ℝ T2 (fun z => fp z) N y =
          birkhoffAverage ℝ shiftMap (fun x => f x) N (projPlus y) := fun N => by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        congr 1; refine sum_congr rfl fun j _ => ?_
        change f (projPlus (T2^[j] y)) = _; rw [projPlus_iterate]
      simpa [hint_eq, hba_eq] using h0
    · intro hy g
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, L, coef, happrox⟩ := twoSided_uniform_approx g (show 0 < ε / 3 by linarith)
      let app : C(TwoSidedSubshift, ℝ) := ∑ u : Fin L → Bool, coef u • twoSidedCyl M L u
      have hpt : ∀ z, |g z - app z| ≤ ε / 3 := fun z => by
        have hv : app z = ∑ u : Fin L → Bool, coef u * twoSidedCyl M L u z := by simp [app]
        rw [hv]; exact (happrox z).le
      have hcyl_y : ∀ u : Fin L → Bool,
          Tendsto (fun N => birkhoffAverage ℝ T2 (fun z => twoSidedCyl M L u z) N y)
            atTop (𝓝 (∫ z, twoSidedCyl M L u z ∂muTwoSided)) := fun u => by
        let yM := (twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] y
        have hTM : T2^[M] yM = y := by
          have : ∀ m (z : TwoSidedSubshift),
              T2^[m] ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[m] z) = z := by
            intro m; induction m with
            | zero => intro z; rfl
            | succ s ih =>
              intro z
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
              dsimp only [T2]; rw [twoSidedShift.apply_symm_apply, ih]
          exact this M y
        have hyM_gen : projPlus yM ∈ genericPoints shiftMap mu := by
          have : shiftMap^[M] (projPlus yM) = projPlus y := by rw [← projPlus_iterate, hTM]
          exact (genericPoints_iterate_iff shiftMap mu M (projPlus yM)).mp (this ▸ hy)
        have hba : ∀ N, birkhoffAverage ℝ T2 (fun z => twoSidedCyl M L u z) N y =
            birkhoffAverage ℝ shiftMap (fun x => cylInd L u x) N (projPlus yM) := fun N => by
          simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
          congr 1; refine sum_congr rfl fun j _ => ?_
          have hcomm : (twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] (T2^[j] y) =
              T2^[j] yM := Subtype.ext (funext fun k => by
            rw [twoSidedUnshift_iterate_val, twoSidedShift_iterate_val,
              twoSidedShift_iterate_val, twoSidedUnshift_iterate_val]
            exact congrArg y.1 (by ring))
          change cylInd L u (projPlus
            ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[M] (T2^[j] y))) = _
          rw [hcomm, projPlus_iterate]
        simp_rw [hba, hcyl_eq M L u]
        exact hyM_gen (cylInd L u)
      have happ_int : ∫ z, app z ∂muTwoSided =
          ∑ u : Fin L → Bool, coef u * ∫ z, twoSidedCyl M L u z ∂muTwoSided := by
        have hfn : (fun z => app z) =
            fun z => ∑ u : Fin L → Bool, coef u * twoSidedCyl M L u z := by
          ext z; simp [app]
        rw [hfn, integral_finsetSum univ fun u _ =>
          ((twoSidedCyl M L u).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul _]
        exact sum_congr rfl fun u _ => integral_const_mul (coef u) _
      have happ_y : Tendsto (fun N => birkhoffAverage ℝ T2 (fun z => app z) N y)
          atTop (𝓝 (∫ z, app z ∂muTwoSided)) := by
        have hba : ∀ N, birkhoffAverage ℝ T2 (fun z => app z) N y =
            ∑ u : Fin L → Bool,
              coef u * birkhoffAverage ℝ T2 (fun z => twoSidedCyl M L u z) N y := fun N => by
          simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, app, ContinuousMap.coe_sum,
            ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply]
          rw [Finset.sum_comm, Finset.mul_sum]
          exact sum_congr rfl fun u _ => by rw [← Finset.mul_sum]; ring
        simp_rw [hba, happ_int]
        exact tendsto_finsetSum univ fun u _ => (hcyl_y u).const_mul (coef u)
      have hint_d : |∫ z, g z ∂muTwoSided - ∫ z, app z ∂muTwoSided| ≤ ε / 3 := by
        have hgi : Integrable (fun z => g z) muTwoSided :=
          g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
        have hai : Integrable (fun z => app z) muTwoSided :=
          app.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace app)
        rw [← integral_sub hgi hai, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle := integral_mono (hgi.sub hai).norm (integrable_const (ε / 3))
          (fun z => (Real.norm_eq_abs _).trans_le (hpt z))
        simpa [probReal_univ] using hle
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp happ_y (ε / 3) (by linarith)
      refine ⟨max K 1, fun N hN => ?_⟩
      have hba_d : |birkhoffAverage ℝ T2 (fun z => g z) N y -
          birkhoffAverage ℝ T2 (fun z => app z) N y| ≤ ε / 3 := by
        have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (le_max_right K 1) hN)
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_inv, abs_of_pos hNp, inv_mul_le_iff₀ hNp]
        calc |∑ j ∈ range N, (g (T2^[j] y) - app (T2^[j] y))|
            ≤ ∑ j ∈ range N, |g (T2^[j] y) - app (T2^[j] y)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ range N, (ε / 3) := sum_le_sum fun j _ => hpt _
          _ = (N : ℝ) * (ε / 3) := by simp
      have hmid : |birkhoffAverage ℝ T2 (fun z => app z) N y - ∫ z, app z ∂muTwoSided| < ε / 3 := by
        simpa [Real.dist_eq] using hK N (le_trans (le_max_left K 1) hN)
      rw [Real.dist_eq]
      have h1 := abs_sub_le (birkhoffAverage ℝ T2 (fun z => g z) N y)
        (birkhoffAverage ℝ T2 (fun z => app z) N y) (∫ z, g z ∂muTwoSided)
      have h2 := abs_sub_le (birkhoffAverage ℝ T2 (fun z => app z) N y)
        (∫ z, app z ∂muTwoSided) (∫ z, g z ∂muTwoSided)
      rw [abs_sub_comm (∫ z, app z ∂muTwoSided) (∫ z, g z ∂muTwoSided)] at h2
      linarith
  exact ⟨⟨hprob2, hinv2⟩, hfactor, hcyl_eq, hgen_iff⟩

private theorem projPlus_preimage_omegaPoint :
    projPlus ⁻¹' {omegaPoint} = {biOmegaA, biOmegaB} := by
  have hpre1 := genericPoints_mu_exact.2.2.2.2.2.2.2.2.2.1
  have hstep : ∀ (br : ℕ → Subshift), (∀ s, shiftMap (br (s + 1)) = br s) →
      (∀ s, shiftMap^[s] (br s) = omegaPoint) →
      (∀ t s, branchPointA (t + 1) = br (s + 1) → branchPointA (t + 2) = br (s + 2)) →
      (∀ t s, branchPointB (t + 1) = br (s + 1) → branchPointB (t + 2) = br (s + 2)) →
      ∀ s : ℕ, shiftMap ⁻¹' {br (s + 1)} = {br (s + 2)} :=
    fun br hsh hit hcA hcB s => Set.ext fun x =>
      ⟨fun hx => by
        simp only [Set.mem_preimage, mem_singleton_iff] at hx ⊢
        have hmem : x ∈ genericPoints shiftMap mu := genericPoints_mu_exact.1.symm ▸
          ⟨s + 2, 0, by rw [Function.iterate_succ_apply, hx, hit]; rfl⟩
        rw [genericPoints_mu_exact.2.2.1] at hmem
        have hkill : omegaPoint = br (s + 1) → False := fun h0 =>
          subshift_not_periodic omegaPoint (by omega)
            (calc shiftMap^[s + 1] omegaPoint = shiftMap^[s + 1] (br (s + 1)) := by rw [h0]
              _ = omegaPoint := hit (s + 1))
        rcases hmem with (⟨r, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
        · dsimp only at hx
          have he : shiftMap^[(s + 1) + (r + 1)] omegaPoint = omegaPoint := by
            rw [Function.iterate_add_apply, Function.iterate_succ_apply' shiftMap r, hx, hit]
          exact False.elim (subshift_not_periodic omegaPoint (by omega) he)
        · dsimp only at hx ⊢
          have h1 : branchPointA t = br (s + 1) := (branchPointA_shift t).symm.trans hx
          rcases t with _ | t'
          · exact False.elim (hkill ((Subtype.ext (funext fun n => by
              simp [branchPointA, branchSeqA, omegaPoint]) : branchPointA 0 = omegaPoint) ▸ h1))
          · exact hcA t' s h1
        · dsimp only at hx ⊢
          have h1 : branchPointB t = br (s + 1) := (branchPointB_shift t).symm.trans hx
          rcases t with _ | t'
          · exact False.elim (hkill ((Subtype.ext (funext fun n => by
              simp [branchPointB, branchSeqB, omegaPoint]) : branchPointB 0 = omegaPoint) ▸ h1))
          · exact hcB t' s h1,
      fun hx => by simp only [Set.mem_preimage, mem_singleton_iff] at hx ⊢; exact hx ▸ hsh _⟩
  have hstepA := hstep branchPointA branchPointA_shift branchPointA_iterate
    (fun t s h => by rw [genericPoints_mu_exact.2.2.2.2.2.2.2.1 h])
    (fun t s h => False.elim (Set.disjoint_right.mp genericPoints_mu_exact.2.2.2.2.2.1
      ⟨t, rfl⟩ ⟨s, h.symm⟩))
  have hstepB := hstep branchPointB branchPointB_shift branchPointB_iterate
    (fun t s h => False.elim (Set.disjoint_left.mp genericPoints_mu_exact.2.2.2.2.2.1
      ⟨t, rfl⟩ ⟨s, h.symm⟩))
    (fun t s h => by rw [genericPoints_mu_exact.2.2.2.2.2.2.2.2.1 h])
  ext y; simp only [Set.mem_preimage, mem_singleton_iff, mem_insert_iff]
  constructor
  · intro hy
    let back : ℕ → Subshift := fun s =>
      projPlus ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[s] y)
    have hback_sh : ∀ s, shiftMap (back (s + 1)) = back s := fun s => by
      have h1 := (projPlus_iterate 1
        ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[s + 1] y)).symm
      simp only [Function.iterate_one] at h1
      rw [h1]; dsimp only [back]; congr 1
      rw [Function.iterate_succ_apply', twoSidedShift.apply_symm_apply]
    have h1 : back 1 ∈ shiftMap ⁻¹' {omegaPoint} := by
      simp only [Set.mem_preimage, mem_singleton_iff, hback_sh 0]; exact hy
    rw [hpre1] at h1
    rcases h1 with hA1 | hB1
    · left
      have hall : ∀ s : ℕ, back (s + 1) = branchPointA (s + 1) := by
        intro s; induction s with
        | zero => exact hA1
        | succ m ih =>
          have hm : back (m + 2) ∈ shiftMap ⁻¹' {branchPointA (m + 1)} := by
            simp only [Set.mem_preimage, mem_singleton_iff, hback_sh (m + 1), ih]
          rwa [hstepA m, mem_singleton_iff] at hm
      apply Subtype.ext; funext z
      by_cases hz : 0 ≤ z
      · have h0 := congrFun (congrArg Subtype.val hy) z.toNat
        change y.1 ((z.toNat : ℤ)) = omegaStar z.toNat at h0
        rw [Int.toNat_of_nonneg hz] at h0
        simp [biOmegaA, biSeqA, hz, h0]
      · let s : ℕ := (-z).toNat - 1
        have hs : s + 1 = (-z).toNat := by omega
        have h0 := congrFun (congrArg Subtype.val (hall s)) 0
        change ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[s + 1] y).1 0 =
          branchSeqA (s + 1) 0 at h0
        rw [twoSidedUnshift_iterate_val, hs, show (0 : ℤ) - ((-z).toNat : ℤ) = z by omega] at h0
        simp [biOmegaA, biSeqA, hz, h0]
    · right
      have hall : ∀ s : ℕ, back (s + 1) = branchPointB (s + 1) := by
        intro s; induction s with
        | zero => exact hB1
        | succ m ih =>
          have hm : back (m + 2) ∈ shiftMap ⁻¹' {branchPointB (m + 1)} := by
            simp only [Set.mem_preimage, mem_singleton_iff, hback_sh (m + 1), ih]
          rwa [hstepB m, mem_singleton_iff] at hm
      apply Subtype.ext; funext z
      by_cases hz : 0 ≤ z
      · have h0 := congrFun (congrArg Subtype.val hy) z.toNat
        change y.1 ((z.toNat : ℤ)) = omegaStar z.toNat at h0
        rw [Int.toNat_of_nonneg hz] at h0
        simp [biOmegaB, biSeqB, hz, h0]
      · let s : ℕ := (-z).toNat - 1
        have hs : s + 1 = (-z).toNat := by omega
        have h0 := congrFun (congrArg Subtype.val (hall s)) 0
        change ((twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[s + 1] y).1 0 =
          branchSeqB (s + 1) 0 at h0
        rw [twoSidedUnshift_iterate_val, hs, show (0 : ℤ) - ((-z).toNat : ℤ) = z by omega] at h0
        simp [biOmegaB, biSeqB, hz, h0]
  · rintro (rfl | rfl)
    · exact Subtype.ext (funext fun n => by simp [projPlus, biOmegaA, biSeqA, omegaPoint])
    · exact Subtype.ext (funext fun n => by simp [projPlus, biOmegaB, biSeqB, omegaPoint])

private theorem twoSided_both :
    (IsMinimalSystem (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) ∧
      IsInvariantProb (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided ∧
      muTwoSided.map projPlus = mu ∧
      genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided =
        projPlus ⁻¹' genericPoints shiftMap mu ∧
      genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided =
        range (biOrbit biOmegaA) ∪ range (biOrbit biOmegaB) ∧
      Disjoint (range (biOrbit biOmegaA)) (range (biOrbit biOmegaB)) ∧
      Function.Injective (biOrbit biOmegaA) ∧
      Function.Injective (biOrbit biOmegaB) ∧
      IsFSigma (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided) ∧
      ¬ IsGδ (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided) ∧
      (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided).Countable ∧
      (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided).Infinite ∧
      muTwoSided
        (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided) = 0 ∧
      ¬ Ergodic (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided) ∧
    (∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X ≃ₜ X) (μ : Measure X),
        IsMinimalSystem (T : X → X) ∧ IsProbabilityMeasure μ ∧ μ.map (T : X → X) = μ ∧
        IsFSigma (genericPoints (T : X → X) μ) ∧ ¬ IsGδ (genericPoints (T : X → X) μ) ∧
        (genericPoints (T : X → X) μ).Countable ∧ (genericPoints (T : X → X) μ).Infinite) := by
  obtain ⟨hinv2, hfac, _, hgen_iff⟩ := muTwoSided_spec
  let T2 : TwoSidedSubshift → TwoSidedSubshift := twoSidedShift
  have hpre : genericPoints T2 muTwoSided = projPlus ⁻¹' genericPoints shiftMap mu :=
    Set.ext hgen_iff
  have horb : genericPoints T2 muTwoSided =
      range (biOrbit biOmegaA) ∪ range (biOrbit biOmegaB) := by
    ext y; rw [hgen_iff, genericPoints_mu_exact.1]
    constructor
    · rintro ⟨s, r, hsr⟩
      rw [← projPlus_iterate] at hsr
      let z := biOrbit (T2^[s] y) (-(r : ℤ))
      have hTz : T2^[r] z = T2^[s] y := by
        have h1 : T2^[r] z = biOrbit z (r : ℤ) := by simp [biOrbit, T2]
        rw [h1, biOrbit_add, show -(r : ℤ) + (r : ℤ) = 0 by omega]; simp [biOrbit]
      have hz_pre' : shiftMap^[r] (projPlus z) = shiftMap^[r] omegaPoint := by
        rw [← projPlus_iterate, hTz, hsr]
      have hz_mem : biOrbit y ((s : ℤ) - (r : ℤ)) ∈ projPlus ⁻¹' {omegaPoint} := by
        have hzeq : z = biOrbit y ((s : ℤ) - (r : ℤ)) := by
          have hs1 : T2^[s] y = biOrbit y (s : ℤ) := by simp [biOrbit, T2]
          dsimp only [z]; rw [hs1, biOrbit_add]; rfl
        have hpz : projPlus z ∈ genericPoints shiftMap mu := by
          rw [genericPoints_mu_exact.1]; exact ⟨r, r, hz_pre'⟩
        rw [genericPoints_mu_exact.2.2.1] at hpz
        have hzo : projPlus z = omegaPoint := by
          rcases hpz with (⟨m, hm⟩ | ⟨m, hm⟩) | ⟨m, hm⟩
          · dsimp only at hm
            rw [← hm, ← Function.iterate_add_apply] at hz_pre'
            have hrm : r + m = r := shiftMap_iterate_injective omegaPoint hz_pre'
            have hm0 : m = 0 := by omega
            simpa [hm0] using hm.symm
          · exfalso
            dsimp only at hm; rw [← hm] at hz_pre'
            rcases lt_trichotomy r (m + 1) with hlt | heq | hgt
            · have hp : shiftMap^[m + 1] omegaPoint = omegaPoint := by
                rw [show m + 1 = (m + 1 - r) + r by omega, Function.iterate_add_apply, ← hz_pre',
                  ← Function.iterate_add_apply, show m + 1 - r + r = m + 1 by omega,
                  branchPointA_iterate]
              exact subshift_not_periodic omegaPoint (by omega) hp
            · rw [heq, branchPointA_iterate] at hz_pre'
              exact subshift_not_periodic omegaPoint (by omega) hz_pre'.symm
            · have hp : shiftMap^[m + 1] omegaPoint = omegaPoint := by
                have h1 : shiftMap^[r] (branchPointA (m + 1)) =
                    shiftMap^[r - (m + 1)] omegaPoint := by
                  conv_lhs => rw [show r = (r - (m + 1)) + (m + 1) by omega]
                  rw [Function.iterate_add_apply, branchPointA_iterate]
                rw [h1] at hz_pre'
                have h2 := shiftMap_iterate_injective omegaPoint hz_pre'
                omega
              exact subshift_not_periodic omegaPoint (by omega) hp
          · exfalso
            dsimp only at hm; rw [← hm] at hz_pre'
            rcases lt_trichotomy r (m + 1) with hlt | heq | hgt
            · have hp : shiftMap^[m + 1] omegaPoint = omegaPoint := by
                rw [show m + 1 = (m + 1 - r) + r by omega, Function.iterate_add_apply, ← hz_pre',
                  ← Function.iterate_add_apply, show m + 1 - r + r = m + 1 by omega,
                  branchPointB_iterate]
              exact subshift_not_periodic omegaPoint (by omega) hp
            · rw [heq, branchPointB_iterate] at hz_pre'
              exact subshift_not_periodic omegaPoint (by omega) hz_pre'.symm
            · have h1 : shiftMap^[r] (branchPointB (m + 1)) =
                  shiftMap^[r - (m + 1)] omegaPoint := by
                conv_lhs => rw [show r = (r - (m + 1)) + (m + 1) by omega]
                rw [Function.iterate_add_apply, branchPointB_iterate]
              rw [h1] at hz_pre'
              have := shiftMap_iterate_injective omegaPoint hz_pre'
              omega
        simpa [hzeq] using hzo
      rw [projPlus_preimage_omegaPoint] at hz_mem
      have hy_rec : y = biOrbit (biOrbit y ((s : ℤ) - (r : ℤ))) ((r : ℤ) - (s : ℤ)) := by
        rw [biOrbit_add, show (s : ℤ) - (r : ℤ) + ((r : ℤ) - (s : ℤ)) = 0 by ring]
        simp [biOrbit]
      rcases hz_mem with hA | hB
      · exact Or.inl ⟨(r : ℤ) - (s : ℤ), (hy_rec.trans (by rw [hA])).symm⟩
      · exact Or.inr ⟨(r : ℤ) - (s : ℤ), (hy_rec.trans (by rw [hB])).symm⟩
    · have hmemA : biOmegaA ∈ genericPoints T2 muTwoSided := by
        rw [hgen_iff]
        have : projPlus biOmegaA = omegaPoint :=
          Subtype.ext (funext fun n => by simp [projPlus, biOmegaA, biSeqA, omegaPoint])
        rw [this]; exact omegaPoint_mem_genericPoints_mu
      have hmemB : biOmegaB ∈ genericPoints T2 muTwoSided := by
        rw [hgen_iff]
        have : projPlus biOmegaB = omegaPoint :=
          Subtype.ext (funext fun n => by simp [projPlus, biOmegaB, biSeqB, omegaPoint])
        rw [this]; exact omegaPoint_mem_genericPoints_mu
      have horb_mem : ∀ z ∈ genericPoints T2 muTwoSided, ∀ k : ℤ,
          biOrbit z k ∈ genericPoints T2 muTwoSided := fun z hz k => by
        have _ : CompactSpace TwoSidedSubshift := twoSided_compactSpace
        unfold biOrbit
        by_cases hk : 0 ≤ k
        · rw [if_pos hk]; exact (genericPoints_iterate_iff T2 muTwoSided k.toNat z).mpr hz
        · rw [if_neg hk]
          let w := (twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[(-k).toNat] z
          have hTw : T2^[(-k).toNat] w = z :=
            Subtype.ext (funext fun j => by
              rw [twoSidedShift_iterate_val, twoSidedUnshift_iterate_val]
              exact congrArg z.1 (by ring))
          exact (genericPoints_iterate_iff T2 muTwoSided (-k).toNat w).mp (hTw ▸ hz)
      rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact genericPoints_mu_exact.1 ▸ (hgen_iff _).mp (horb_mem biOmegaA hmemA k)
      · exact genericPoints_mu_exact.1 ▸ (hgen_iff _).mp (horb_mem biOmegaB hmemB k)
  have hdisj : Disjoint (range (biOrbit biOmegaA)) (range (biOrbit biOmegaB)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, heq⟩
    have hAB : biOmegaA = biOrbit biOmegaB (b - a) := by
      have h1 : biOrbit (biOrbit biOmegaB b) (-a) = biOrbit (biOrbit biOmegaA a) (-a) :=
        congrArg (fun z => biOrbit z (-a)) heq
      rw [biOrbit_add, biOrbit_add, add_neg_cancel, show b + -a = b - a by ring] at h1
      exact h1.symm.trans (by simp [biOrbit])
    rcases lt_trichotomy (b - a) 0 with hneg | h0 | hpos
    · let s : ℕ := (-(b - a)).toNat
      have hs : 1 ≤ s := by omega
      have hpr : projPlus biOmegaA = branchPointB s := by
        rw [hAB]; apply Subtype.ext; funext n
        change (biOrbit biOmegaB (b - a)).1 (n : ℤ) = branchSeqB s n
        rw [biOrbit_val, show (n : ℤ) + (b - a) = (n : ℤ) - (s : ℤ) by omega]
        by_cases hn : n < s
        · have hlt : ¬ 0 ≤ (n : ℤ) - (s : ℤ) := by omega
          unfold biOmegaB biSeqB; dsimp only; rw [if_neg hlt]
          have hsh : branchSeqB s n = branchSeqB (s - n) 0 := by
            have haux : ∀ m t, m ≤ t → shiftMap^[m] (branchPointB t) = branchPointB (t - m) := by
              intro m; induction m with
              | zero => intro t _; simp
              | succ r ihr =>
                intro t hrt
                obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
                rw [Function.iterate_succ_apply, branchPointB_shift, ihr u (by omega)]
                congr 1; omega
            simpa [branchPointB, shiftMap_iterate_val, rawShift_iterate_apply] using
              congrFun (congrArg Subtype.val (haux n s hn.le)) 0
          rw [hsh]; congr 1; omega
        · have hge : 0 ≤ (n : ℤ) - (s : ℤ) := by omega
          unfold biOmegaB biSeqB branchSeqB; dsimp only; rw [if_pos hge, if_neg hn]
          congr 1; omega
      have hpA : projPlus biOmegaA = omegaPoint :=
        Subtype.ext (funext fun n => by simp [projPlus, biOmegaA, biSeqA, omegaPoint])
      rw [hpA] at hpr
      have hper : shiftMap^[s] omegaPoint = omegaPoint := by
        calc shiftMap^[s] omegaPoint = shiftMap^[s] (branchPointB s) := by rw [hpr]
          _ = omegaPoint := branchPointB_iterate s
      exact subshift_not_periodic omegaPoint hs hper
    · rw [h0] at hAB; simp only [biOrbit, le_refl, ↓reduceIte, Int.toNat_zero,
        Function.iterate_zero_apply] at hAB
      have hm1 := congrFun (congrArg Subtype.val hAB) (-1)
      have hbA : biOmegaA.1 (-1) = false := by
        change branchSeqA 1 0 = false; unfold branchSeqA; rw [if_pos (by omega)]
        simpa using blockSym_A_last 1
      have hbB : biOmegaB.1 (-1) = true := by
        change branchSeqB 1 0 = true; unfold branchSeqB; rw [if_pos (by omega)]
        simpa using blockSym_B_last 1
      rw [hbA, hbB] at hm1; exact Bool.false_ne_true hm1
    · let r : ℕ := (b - a).toNat
      have hr : 0 < r := by omega
      have hpr : projPlus biOmegaA = shiftMap^[r] omegaPoint := by
        rw [hAB]; apply Subtype.ext; funext n
        simp only [projPlus, shiftMap_iterate_val, rawShift_iterate_apply, omegaPoint]
        rw [biOrbit_val]; unfold biOmegaB biSeqB; dsimp only
        rw [if_pos (by omega)]; congr 1; omega
      have hpA : projPlus biOmegaA = omegaPoint :=
        Subtype.ext (funext fun n => by simp [projPlus, biOmegaA, biSeqA, omegaPoint])
      rw [hpA] at hpr
      exact subshift_not_periodic omegaPoint hr hpr.symm
  have hcnt : (genericPoints T2 muTwoSided).Countable := by
    rw [horb]; exact (countable_range _).union (countable_range _)
  have hinf : (genericPoints T2 muTwoSided).Infinite :=
    (infinite_range_of_injective (biOrbit_injective biOmegaA)).mono
      (by rw [horb]; exact subset_union_left)
  have hne : (genericPoints T2 muTwoSided).Nonempty := hinf.nonempty
  obtain ⟨enum, henum⟩ := hcnt.exists_eq_range hne
  have hF : IsFSigma (genericPoints T2 muTwoSided) :=
    ⟨fun n => {enum n}, fun _ => isClosed_singleton, by rw [henum]; ext y; simp [eq_comm]⟩
  have hnull : muTwoSided (genericPoints T2 muTwoSided) = 0 := by
    have hmeas : MeasurableSet (genericPoints shiftMap mu) :=
      let _ := convexMix_invariant_and_oneObs.2.2.1.1
      measurableSet_genericPoints_subshift mu
    rw [hpre, ← Measure.map_apply projPlus_continuous.measurable hmeas, hfac]
    exact genericPoints_mu_fsigma_not_gdelta.2.2.2.2.1 mu convexMix_invariant_and_oneObs.2.2.1
  have _ : CompactSpace TwoSidedSubshift := twoSided_compactSpace
  let ms0 : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let ms : MetricSpace ↑twoSidedEncSet := @Subtype.metricSpace (ℕ → Bool) twoSidedEncSet ms0
  have _ : CompactSpace ↑twoSidedEncSet := twoSidedHomeo.compactSpace
  have _ : BorelSpace ↑twoSidedEncSet := Subtype.borelSpace twoSidedEncSet
  let Te : ↑twoSidedEncSet ≃ₜ ↑twoSidedEncSet :=
    twoSidedHomeo.symm.trans (twoSidedShift.trans twoSidedHomeo)
  let μe : Measure ↑twoSidedEncSet := muTwoSided.map twoSidedHomeo
  have _ : IsProbabilityMeasure muTwoSided := hinv2.1
  have hpe : IsProbabilityMeasure μe :=
    (Measure.isProbabilityMeasure_map_iff twoSidedHomeo.continuous.measurable.aemeasurable).2 ‹_›
  have _ : IsProbabilityMeasure μe := hpe
  have hmap_e : μe.map (Te : ↑twoSidedEncSet → ↑twoSidedEncSet) = μe := by
    rw [Measure.map_map Te.continuous.measurable twoSidedHomeo.continuous.measurable,
      show (Te : ↑twoSidedEncSet → ↑twoSidedEncSet) ∘ twoSidedHomeo = twoSidedHomeo ∘ T2 from
        funext fun y => by simp [Te, T2],
      ← Measure.map_map twoSidedHomeo.continuous.measurable twoSidedShift.continuous.measurable,
      hinv2.2]
  have hconj : ∀ n (y : TwoSidedSubshift),
      (Te : ↑twoSidedEncSet → ↑twoSidedEncSet)^[n] (twoSidedHomeo y) =
        twoSidedHomeo (T2^[n] y) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ s ih =>
      intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [Te, T2]
  have hTe_min : IsMinimalSystem (Te : ↑twoSidedEncSet → ↑twoSidedEncSet) :=
    fun A hAcl ⟨w, hw⟩ hTA => by
      have hU := twoSidedShift_isMinimal (twoSidedHomeo ⁻¹' A)
        (hAcl.preimage twoSidedHomeo.continuous) ⟨twoSidedHomeo.symm w, by simpa using hw⟩
        (by rintro _ ⟨y, hy, rfl⟩; simpa [Te, T2] using hTA ⟨twoSidedHomeo y, hy, rfl⟩)
      refine eq_univ_of_forall fun z => ?_
      have hz : twoSidedHomeo.symm z ∈ twoSidedHomeo ⁻¹' A := hU ▸ mem_univ _
      simpa using hz
  have hgen_e : genericPoints (Te : ↑twoSidedEncSet → ↑twoSidedEncSet) μe =
      twoSidedHomeo.symm ⁻¹' genericPoints T2 muTwoSided := by
    ext w; refine ⟨fun hw g => ?_, fun hw f => ?_⟩
    · let ge : C(↑twoSidedEncSet, ℝ) :=
        g.comp ⟨twoSidedHomeo.symm, twoSidedHomeo.symm.continuous⟩
      have hi : ∫ z, ge z ∂μe = ∫ y, g y ∂muTwoSided := by
        rw [integral_map twoSidedHomeo.continuous.measurable.aemeasurable
          ge.continuous.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun y => by simp [ge])
      simpa [hi] using (hw ge).congr fun N => by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        congr 1; refine sum_congr rfl fun j _ => ?_
        have hc := hconj j (twoSidedHomeo.symm w); simp only [Homeomorph.apply_symm_apply] at hc
        change ge ((Te : ↑twoSidedEncSet → ↑twoSidedEncSet)^[j] w) = _; rw [hc]; simp [ge]
    · let gf : C(TwoSidedSubshift, ℝ) := f.comp ⟨twoSidedHomeo, twoSidedHomeo.continuous⟩
      have hi : ∫ y, gf y ∂muTwoSided = ∫ z, f z ∂μe :=
        (integral_map twoSidedHomeo.continuous.measurable.aemeasurable
          f.continuous.aestronglyMeasurable).symm
      simpa [hi] using (hw gf).congr fun N => by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        congr 1; refine sum_congr rfl fun j _ => ?_
        have hc := hconj j (twoSidedHomeo.symm w); simp only [Homeomorph.apply_symm_apply] at hc
        change f (twoSidedHomeo (T2^[j] (twoSidedHomeo.symm w))) = _; rw [← hc]
  have hnull_e : μe (genericPoints (Te : ↑twoSidedEncSet → ↑twoSidedEncSet) μe) = 0 := by
    have _ : IsProbabilityMeasure mu := convexMix_invariant_and_oneObs.2.2.1.1
    have hm : MeasurableSet (genericPoints T2 muTwoSided) :=
      hpre ▸ (measurableSet_genericPoints_subshift mu).preimage projPlus_continuous.measurable
    rw [hgen_e, Measure.map_apply twoSidedHomeo.continuous.measurable
      (hm.preimage twoSidedHomeo.symm.continuous.measurable)]
    convert hnull using 2; ext y; simp
  have hnotG : ¬ IsGδ (genericPoints T2 muTwoSided) := fun hG => by
    rcases (genericPoints_isGDelta_iff Te.continuous hTe_min μe).mp
      (hgen_e ▸ hG.preimage twoSidedHomeo.symm.continuous) with he | hu
    · obtain ⟨y, hy⟩ := hne
      have hmem : twoSidedHomeo y ∈ genericPoints (Te : ↑twoSidedEncSet → ↑twoSidedEncSet) μe := by
        rw [hgen_e]; simpa using hy
      rw [he] at hmem; exact hmem
    · rw [hu, measure_univ] at hnull_e; exact one_ne_zero hnull_e
  have hnotErg : ¬ Ergodic T2 muTwoSided := fun herg => by
    have herge : Ergodic (Te : ↑twoSidedEncSet → ↑twoSidedEncSet) μe :=
      { measurable := Te.continuous.measurable
        map_eq := hmap_e
        aeconst_set := fun {E} hEm hEinv => by
          have hpi : T2 ⁻¹' (twoSidedHomeo ⁻¹' E) = twoSidedHomeo ⁻¹' E := by
            ext y; simpa [Te, T2] using Set.ext_iff.mp hEinv (twoSidedHomeo y)
          rcases eventuallyEmptyOrUniv_iff'.mp (herg.aeconst_set
            (hEm.preimage twoSidedHomeo.continuous.measurable) hpi) with h0 | h1
          · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr
              ((Measure.map_apply twoSidedHomeo.continuous.measurable hEm).trans
                (ae_eq_empty.mp h0))))
          · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inr (ae_eq_univ.mpr
              ((Measure.map_apply twoSidedHomeo.continuous.measurable hEm.compl).trans
                (ae_eq_univ.mp h1)))) }
    exact zero_ne_one (hnull_e ▸ (ergodic_ae_mem_genericPoints Te.continuous μe herge).2)
  exact ⟨⟨twoSidedShift_isMinimal, hinv2, hfac, hpre, horb, hdisj,
    biOrbit_injective biOmegaA, biOrbit_injective biOmegaB,
    hF, hnotG, hcnt, hinf, hnull, hnotErg⟩,
    ⟨↑twoSidedEncSet, ms, twoSidedHomeo.compactSpace, inferInstance,
      Subtype.borelSpace twoSidedEncSet, Te, μe, hTe_min, hpe, hmap_e,
      ⟨fun n => twoSidedHomeo.symm ⁻¹' {enum n},
        fun n => isClosed_singleton.preimage twoSidedHomeo.symm.continuous,
        by rw [hgen_e, henum]; ext w; simp [eq_comm]⟩,
      fun hGe => hnotG (by
        have h1 : genericPoints T2 muTwoSided =
            twoSidedHomeo ⁻¹' genericPoints (Te : ↑twoSidedEncSet → ↑twoSidedEncSet) μe := by
          rw [hgen_e]; ext y; simp
        rw [h1]; exact hGe.preimage twoSidedHomeo.continuous),
      by
        have h1 : genericPoints (Te : ↑twoSidedEncSet → ↑twoSidedEncSet) μe =
            twoSidedHomeo '' genericPoints T2 muTwoSided := by
          rw [hgen_e]; ext w
          exact ⟨fun hw => ⟨twoSidedHomeo.symm w, hw, by simp⟩,
            by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [h1]; exact hcnt.image twoSidedHomeo,
      (hinf.image twoSidedHomeo.injective.injOn).mono
        (by rw [hgen_e]; rintro _ ⟨y, hy, rfl⟩; simpa using hy)⟩⟩

/-- Exact structure and Borel complexity of the invertible two-sided minimal subshift
`(TwoSidedSubshift, twoSidedShift, muTwoSided)`: the generic set is the disjoint union of the two
injective bilateral `Int`-orbits of `biOmegaA` and `biOmegaB`, hence countably infinite, `F_sigma`,
and not `G_delta`. -/
theorem twoSided_invertible_minimal_fsigma_not_gdelta :
    IsMinimalSystem (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) ∧
    IsInvariantProb (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided ∧
    muTwoSided.map projPlus = mu ∧
    genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided =
      projPlus ⁻¹' genericPoints shiftMap mu ∧
    genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided =
      range (biOrbit biOmegaA) ∪ range (biOrbit biOmegaB) ∧
    Disjoint (range (biOrbit biOmegaA)) (range (biOrbit biOmegaB)) ∧
    Function.Injective (biOrbit biOmegaA) ∧
    Function.Injective (biOrbit biOmegaB) ∧
    IsFSigma (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided) ∧
    ¬ IsGδ (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided) ∧
    (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided).Countable ∧
    (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided).Infinite ∧
    muTwoSided (genericPoints (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided) =
      0 ∧
    ¬ Ergodic (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift) muTwoSided := by
  exact twoSided_both.1

/-- Invertible strengthening of the main theorem: there exists a compact metric space `X`, a
minimal homeomorphism `T` of `X`, and a `T`-invariant Borel probability measure `mu` such that
`genericPoints T mu` is countably infinite, `F_sigma`, and not `G_delta`. -/
theorem exists_minimal_homeomorph_genericPoints_isFSigma_not_isGDelta :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X ≃ₜ X) (μ : Measure X),
        IsMinimalSystem (T : X → X) ∧ IsProbabilityMeasure μ ∧ μ.map (T : X → X) = μ ∧
        IsFSigma (genericPoints (T : X → X) μ) ∧ ¬ IsGδ (genericPoints (T : X → X) μ) ∧
        (genericPoints (T : X → X) μ).Countable ∧ (genericPoints (T : X → X) μ).Infinite := by
  exact twoSided_both.2

end TwoSidedSystem

/-- The triadic odometer carrier inside `forall m : Nat, Fin (3 ^ m)` consisting of
residue-coherent sequences modulo `3 ^ m`. -/
def triadicSet : Set (∀ m : ℕ, Fin (3 ^ m)) :=
  {g | ∀ m : ℕ, (g (m + 1)).1 % 3 ^ m = (g m).1}

/-- The compact triadic odometer group `Int_3` as the subtype of `triadicSet`. -/
abbrev TriadicOdometer : Type := ↑triadicSet

/-- Strict positivity of `3 ^ m` for every level `m`. -/
theorem triadicPow_pos (m : ℕ) : 0 < 3 ^ m := by exact Nat.pow_pos (by omega)

/-- Membership of the zero residue sequence in `triadicSet`. -/
theorem triadicZero_mem :
    (fun m : ℕ => (⟨0, triadicPow_pos m⟩ : Fin (3 ^ m))) ∈ triadicSet := by
  exact fun _ => Nat.zero_mod _

/-- The zero element of `TriadicOdometer`. -/
def triadicZero : TriadicOdometer :=
  ⟨fun m => ⟨0, triadicPow_pos m⟩, triadicZero_mem⟩

/-- Closure of `triadicSet` under coordinatewise addition of `1` modulo `3 ^ m`. -/
theorem triadicSucc_mem (g : TriadicOdometer) :
    (fun m : ℕ =>
      (⟨((g.1 m).1 + 1) % 3 ^ m, Nat.mod_lt _ (triadicPow_pos m)⟩ : Fin (3 ^ m))) ∈
      triadicSet := fun m => by
  have hd : 3 ^ m ∣ 3 ^ (m + 1) := ⟨3, by rw [pow_succ]⟩
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod, g.2 m, Nat.add_mod_mod]

/-- The triadic adding-machine map `g |-> g + 1` on `TriadicOdometer`. -/
def triadicSucc (g : TriadicOdometer) : TriadicOdometer :=
  ⟨fun m => ⟨((g.1 m).1 + 1) % 3 ^ m, Nat.mod_lt _ (triadicPow_pos m)⟩, triadicSucc_mem g⟩

/-- Bound showing that `{0, 1}`-digit prefix sums in base `3` are strictly below `3 ^ m`. -/
theorem cantorToTriadic_lt (b : ℕ → Bool) (m : ℕ) :
    ∑ i ∈ Finset.range m, Bool.rec 0 1 (b i) * 3 ^ i < 3 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hb : (Bool.rec 0 1 (b k) : ℕ) ≤ 1 := by cases b k <;> simp
    have hmul : (Bool.rec 0 1 (b k) : ℕ) * 3 ^ k ≤ 1 * 3 ^ k := Nat.mul_le_mul_right _ hb
    omega

/-- Coherence of `{0, 1}`-digit base-`3` expansions, placing them in `triadicSet`. -/
theorem cantorToTriadic_mem (b : ℕ → Bool) :
    (fun m : ℕ => (⟨∑ i ∈ Finset.range m, Bool.rec 0 1 (b i) * 3 ^ i,
      cantorToTriadic_lt b m⟩ : Fin (3 ^ m))) ∈ triadicSet := fun m => by
  dsimp only
  rw [Finset.sum_range_succ, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (cantorToTriadic_lt b m)]

/-- Explicit Cantor embedding `(Nat -> Bool) -> TriadicOdometer` via `{0, 1}` triadic digits. -/
def cantorToTriadic (b : ℕ → Bool) : TriadicOdometer :=
  ⟨fun m => ⟨∑ i ∈ Finset.range m, Bool.rec 0 1 (b i) * 3 ^ i, cantorToTriadic_lt b m⟩,
    cantorToTriadic_mem b⟩

/-- Level-`m` uniform empirical Borel probability measure along the orbit of `triadicZero`. -/
noncomputable def empTriadic (m : ℕ) : MeasureTheory.Measure TriadicOdometer :=
  ((3 ^ m : ℕ) : ENNReal)⁻¹ •
    ∑ j ∈ Finset.range (3 ^ m), MeasureTheory.Measure.dirac (triadicSucc^[j] triadicZero)

/-- Proof that `empTriadic m` is a Borel probability measure on `TriadicOdometer`. -/
theorem empTriadic_isProb (m : ℕ) : MeasureTheory.IsProbabilityMeasure (empTriadic m) := by
  refine ⟨?_⟩
  have hne : ((3 ^ m : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (triadicPow_pos m).ne'
  rw [empTriadic, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.coe_finsetSum,
    Finset.sum_apply]
  simp only [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)

/-- The unique `triadicSucc`-invariant Haar Borel probability measure on `TriadicOdometer`. -/
noncomputable def haarTriadic : MeasureTheory.Measure TriadicOdometer :=
  (@Filter.limUnder (MeasureTheory.ProbabilityMeasure TriadicOdometer)
    MeasureTheory.ProbabilityMeasure.instTopologicalSpace
    ℕ ⟨⟨empTriadic 0, empTriadic_isProb 0⟩⟩ Filter.atTop
    (fun m : ℕ => ⟨empTriadic m, empTriadic_isProb m⟩)).toMeasure

/-- The product transformation `shiftMap x triadicSucc` on `Subshift x TriadicOdometer`. -/
def prodShift : Subshift × TriadicOdometer → Subshift × TriadicOdometer :=
  Prod.map shiftMap triadicSucc

/-- The product invariant Borel probability measure `mu x haarTriadic` on
`Subshift x TriadicOdometer`. -/
noncomputable def prodMu : MeasureTheory.Measure (Subshift × TriadicOdometer) :=
  mu.prod haarTriadic

section TriadicProduct

open scoped ENNReal
open Filter Finset MeasureTheory Set Topology

private theorem isClosed_triadicSet : IsClosed triadicSet := by
  have heq : triadicSet = ⋂ m : ℕ,
      {g : ∀ k : ℕ, Fin (3 ^ k) | (g (m + 1)).1 % 3 ^ m = (g m).1} := by
    ext g; simp [triadicSet]
  rw [heq]
  exact isClosed_iInter fun m => isClosed_eq
    (Continuous.comp (g := fun x : Fin (3 ^ (m + 1)) => x.1 % 3 ^ m)
      continuous_of_discreteTopology (continuous_apply (m + 1)))
    (Continuous.comp (g := fun x : Fin (3 ^ m) => x.1)
      continuous_of_discreteTopology (continuous_apply m))

private theorem triadic_compactSpace : CompactSpace TriadicOdometer :=
  isCompact_iff_compactSpace.mp
    (IsCompact.of_isClosed_subset isCompact_univ isClosed_triadicSet (subset_univ _))

private theorem triadicSucc_continuous : Continuous triadicSucc :=
  Continuous.subtype_mk (continuous_pi fun m : ℕ =>
    Continuous.comp (g := fun x : Fin (3 ^ m) =>
        (⟨(x.1 + 1) % 3 ^ m, Nat.mod_lt _ (triadicPow_pos m)⟩ : Fin (3 ^ m)))
      continuous_of_discreteTopology ((continuous_apply m).comp continuous_subtype_val)) _

private theorem triadicSucc_iterate_val (n : ℕ) (g : TriadicOdometer) (m : ℕ) :
    ((triadicSucc^[n] g).1 m).1 = ((g.1 m).1 + n) % 3 ^ m := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt (g.1 m).2]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (((triadicSucc^[k] g).1 m).1 + 1) % 3 ^ m = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

private theorem triadic_mod_le (g : TriadicOdometer) {r m : ℕ} (hrm : r ≤ m) :
    (g.1 m).1 % 3 ^ r = (g.1 r).1 := by
  induction hrm with
  | refl => exact Nat.mod_eq_of_lt (g.1 r).2
  | @step s hrs ih =>
    rw [← ih, ← g.2 s, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hrs)]

private theorem triadicSucc_surjective : Function.Surjective triadicSucc := fun g => by
  have hmem : (fun m : ℕ => (⟨((g.1 m).1 + (3 ^ m - 1)) % 3 ^ m,
      Nat.mod_lt _ (triadicPow_pos m)⟩ : Fin (3 ^ m))) ∈ triadicSet := fun m => by
    dsimp only
    have hp := triadicPow_pos m
    have hd : 3 ^ m ∣ 3 ^ (m + 1) := ⟨3, by rw [pow_succ]⟩
    have hsplit : 3 ^ (m + 1) - 1 = 3 ^ m * 2 + (3 ^ m - 1) := by rw [pow_succ]; omega
    have hrew : (g.1 (m + 1)).1 + (3 ^ m * 2 + (3 ^ m - 1)) =
        (g.1 (m + 1)).1 + (3 ^ m - 1) + 3 ^ m * 2 := by ring
    rw [Nat.mod_mod_of_dvd _ hd, hsplit, hrew,
      Nat.add_mul_mod_self_left, Nat.add_mod, g.2 m, Nat.add_mod_mod]
  refine ⟨⟨_, hmem⟩, Subtype.ext (funext fun m => Fin.ext ?_)⟩
  have hp := triadicPow_pos m
  change (((g.1 m).1 + (3 ^ m - 1)) % 3 ^ m + 1) % 3 ^ m = (g.1 m).1
  rw [Nat.mod_add_mod, show (g.1 m).1 + (3 ^ m - 1) + 1 = (g.1 m).1 + 3 ^ m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (g.1 m).2]

private theorem blockLen_is_two_pow (k : ℕ) : ∃ e : ℕ, 1 ≤ e ∧ blockLen k = 2 ^ e := by
  induction k with
  | zero => exact ⟨1, le_rfl, rfl⟩
  | succ r ih =>
    obtain ⟨e, _, hr⟩ := ih
    refine ⟨1 + 2 * (r + 2) + e, by omega, ?_⟩
    have hm : multParam r = 2 ^ (2 * (r + 2)) := by
      unfold multParam; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    calc blockLen (r + 1) = 2 * multParam r * blockLen r := rfl
      _ = 2 ^ 1 * 2 ^ (2 * (r + 2)) * 2 ^ e := by rw [pow_one, hm, hr]
      _ = 2 ^ (1 + 2 * (r + 2) + e) := by rw [← pow_add, ← pow_add]

private theorem coprime_blockLen_triadic (k m : ℕ) :
    Nat.Coprime (blockLen k) (3 ^ m) ∧ Nat.Coprime (2 * blockLen k) (3 ^ m) := by
  obtain ⟨e, _, he⟩ := blockLen_is_two_pow k
  have h23 : Nat.Coprime 2 3 := by norm_num
  exact ⟨he ▸ (h23.pow_left e).pow_right m,
    by rw [he, ← pow_succ']; exact (h23.pow_left (e + 1)).pow_right m⟩

private theorem coprime_step_residue_sum {step M : ℕ} (hcop : Nat.Coprime step M) (hM : 0 < M)
    (c : ℕ) (a : Fin M) :
    ∑ j ∈ range M, (if (c + j * step) % M = a.1 then (1 : ℝ) else 0) = 1 := by
  let φ : Fin M → Fin M := fun j => ⟨(c + j.1 * step) % M, Nat.mod_lt _ hM⟩
  have hinj : Function.Injective φ := fun j1 j2 h => by
    have hmod : (c + j1.1 * step) % M = (c + j2.1 * step) % M := congrArg Fin.val h
    have hsub : ∀ u v : Fin M, u.1 ≤ v.1 →
        (c + u.1 * step) % M = (c + v.1 * step) % M → u = v := fun u v huv hm => by
      have hdvd : M ∣ (v.1 - u.1) * step := by
        have h1 := Nat.div_add_mod (c + u.1 * step) M
        have h2 := Nat.div_add_mod (c + v.1 * step) M
        have hle_m : u.1 * step ≤ v.1 * step := Nat.mul_le_mul_right step huv
        have h3 : c + v.1 * step = (c + u.1 * step) + (v.1 - u.1) * step := by
          rw [Nat.sub_mul]; omega
        have hle_q : (c + u.1 * step) / M ≤ (c + v.1 * step) / M :=
          Nat.div_le_div_right (by omega)
        refine ⟨(c + v.1 * step) / M - (c + u.1 * step) / M, ?_⟩
        rw [Nat.mul_sub]; omega
      have hd2 : M ∣ v.1 - u.1 := hcop.symm.dvd_of_dvd_mul_right hdvd
      rcases Nat.eq_zero_or_pos (v.1 - u.1) with h0 | hpos
      · exact Fin.ext (by omega)
      · exact False.elim (Nat.not_lt.mpr (Nat.le_of_dvd hpos hd2) (by omega))
    rcases le_total j1.1 j2.1 with hle | hle
    · exact hsub j1 j2 hle hmod
    · exact (hsub j2 j1 hle hmod.symm).symm
  obtain ⟨j0, hj0⟩ := (Finite.injective_iff_bijective.mp hinj).2 a
  rw [Finset.sum_eq_single j0.1]
  · exact if_pos (congrArg Fin.val hj0)
  · intro j hjm hne
    refine if_neg fun heq => hne ?_
    have : φ ⟨j, mem_range.mp hjm⟩ = φ j0 := Fin.ext (heq.trans (congrArg Fin.val hj0).symm)
    exact congrArg Fin.val (hinj this)
  · intro hnot; exact False.elim (hnot (mem_range.mpr j0.2))

private def triadicCyl (m : ℕ) (a : Fin (3 ^ m)) : C(TriadicOdometer, ℝ) :=
  ⟨fun g => if g.1 m = a then 1 else 0,
    Continuous.comp (g := fun x : Fin (3 ^ m) => if x = a then (1 : ℝ) else 0)
      continuous_of_discreteTopology ((continuous_apply m).comp continuous_subtype_val)⟩

private theorem triadic_uniform_approx (f : C(TriadicOdometer, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (coef : Fin (3 ^ m) → ℝ), ∀ g : TriadicOdometer,
      |f g - ∑ a : Fin (3 ^ m), coef a * triadicCyl m a g| < ε := by
  let _ : MetricSpace (∀ k : ℕ, Fin (3 ^ k)) := PiNat.metricSpace
  let _ : MetricSpace TriadicOdometer := Subtype.metricSpace
  have _ : CompactSpace TriadicOdometer := triadic_compactSpace
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hcl : ∀ g h : TriadicOdometer, g.1 (m + 1) = h.1 (m + 1) → |f g - f h| < ε := by
    intro g h heq
    have hcyl : g.1 ∈ PiNat.cylinder h.1 (m + 1) :=
      PiNat.mem_cylinder_iff.mpr fun r hr => Fin.ext (by
        rw [← triadic_mod_le g (Nat.le_of_lt hr), ← triadic_mod_le h (Nat.le_of_lt hr), heq])
    have hd : dist g h ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      (PiNat.mem_cylinder_iff_dist_le (x := h.1) (y := g.1) (n := m + 1)).mp hcyl
    simpa [Real.dist_eq] using hclose (lt_of_le_of_lt hd
      (lt_trans (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num)
        (Nat.lt_succ_self m)) hm))
  have hex : ∀ a : Fin (3 ^ (m + 1)), ∃ c : ℝ, ∀ g : TriadicOdometer,
      g.1 (m + 1) = a → |f g - c| < ε := fun a => by
    by_cases h : ∃ g0 : TriadicOdometer, g0.1 (m + 1) = a
    · obtain ⟨g0, hg0⟩ := h; exact ⟨f g0, fun g hg => hcl g g0 (hg.trans hg0.symm)⟩
    · exact ⟨0, fun g hg => False.elim (h ⟨g, hg⟩)⟩
  choose coef hcc using hex
  refine ⟨m + 1, coef, fun g => ?_⟩
  have hsum : ∑ a : Fin (3 ^ (m + 1)), coef a * triadicCyl (m + 1) a g = coef (g.1 (m + 1)) := by
    rw [Finset.sum_eq_single (g.1 (m + 1))]
    · simp [triadicCyl]
    · intro a _ hne; simp [triadicCyl, Ne.symm hne]
    · intro hnot; exact False.elim (hnot (mem_univ _))
  rw [hsum]; exact hcc (g.1 (m + 1)) g rfl

private theorem haarTriadic_spec :
    IsInvariantProb triadicSucc haarTriadic ∧
    ∀ (r : ℕ) (a : Fin (3 ^ r)), ∫ g, triadicCyl r a g ∂haarTriadic = 1 / ((3 ^ r : ℕ) : ℝ) := by
  have _ : CompactSpace TriadicOdometer := triadic_compactSpace
  have hemp_int : ∀ m (f : C(TriadicOdometer, ℝ)), ∫ g, f g ∂(empTriadic m) =
      (∑ j ∈ range (3 ^ m), f (triadicSucc^[j] triadicZero)) / ((3 ^ m : ℕ) : ℝ) := fun m f => by
    simp only [empTriadic, integral_smul_measure,
      integral_finsetSum_measure (fun _ _ =>
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)),
      integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
  have hcyl_exact : ∀ (r : ℕ) (a : Fin (3 ^ r)) {m : ℕ}, r ≤ m →
      ∫ g, triadicCyl r a g ∂(empTriadic m) = 1 / ((3 ^ r : ℕ) : ℝ) := fun r a {m} hrm => by
    rw [hemp_int]
    have hsplit : 3 ^ m = 3 ^ (m - r) * 3 ^ r := by rw [← pow_add, Nat.sub_add_cancel hrm]
    have hval : ∀ j : ℕ, triadicCyl r a (triadicSucc^[j] triadicZero) =
        if j % 3 ^ r = a.1 then (1 : ℝ) else 0 := fun j => by
      simp only [triadicCyl, ContinuousMap.coe_mk, Fin.ext_iff, triadicSucc_iterate_val,
        triadicZero, zero_add]
    simp_rw [hval]
    have hblocks : ∀ Q : ℕ,
        ∑ j ∈ range (Q * 3 ^ r), (if j % 3 ^ r = a.1 then (1 : ℝ) else 0) = (Q : ℝ) := by
      intro Q; induction Q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ]
        congr 1
        have h1 : ∑ j ∈ range (3 ^ r), (if (q * 3 ^ r + j) % 3 ^ r = a.1 then (1 : ℝ) else 0) =
            ∑ j ∈ range (3 ^ r), (if j % 3 ^ r = a.1 then (1 : ℝ) else 0) :=
          sum_congr rfl fun j _ => by rw [Nat.mul_add_mod_self_right]
        rw [h1, Finset.sum_eq_single a.1]
        · exact if_pos (Nat.mod_eq_of_lt a.2)
        · intro j hj hne
          exact if_neg fun h => hne ((Nat.mod_eq_of_lt (mem_range.mp hj)).symm.trans h)
        · intro hnot; exact False.elim (hnot (mem_range.mpr a.2))
    have h1 : ((3 ^ (m - r) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (triadicPow_pos _).ne'
    rw [hsplit, hblocks (3 ^ (m - r)), Nat.cast_mul]
    simpa only [mul_one] using mul_div_mul_left (1 : ℝ) ((3 ^ r : ℕ) : ℝ) h1
  have hcyl_t : ∀ (r : ℕ) (a : Fin (3 ^ r)),
      Tendsto (fun m => ∫ g, triadicCyl r a g ∂(empTriadic m))
        atTop (𝓝 (1 / ((3 ^ r : ℕ) : ℝ))) := fun r a =>
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop r] with m hm; exact (hcyl_exact r a hm).symm)
  have hcauchy : ∀ f : C(TriadicOdometer, ℝ),
      CauchySeq (fun m => ∫ g, f g ∂(empTriadic m)) := fun f => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r, coef, happ⟩ := triadic_uniform_approx f (show 0 < ε / 3 by linarith)
    let app : C(TriadicOdometer, ℝ) := ∑ a : Fin (3 ^ r), coef a • triadicCyl r a
    have hpt : ∀ g, |f g - app g| ≤ ε / 3 := fun g => by
      have hv : app g = ∑ a : Fin (3 ^ r), coef a * triadicCyl r a g := by simp [app]
      rw [hv]; exact (happ g).le
    have hbd : ∀ m, |∫ g, f g ∂(empTriadic m) - ∫ g, app g ∂(empTriadic m)| ≤ ε / 3 := fun m => by
      have _ := empTriadic_isProb m
      calc |∫ g, f g ∂(empTriadic m) - ∫ g, app g ∂(empTriadic m)|
          = |∫ g, (f g - app g) ∂(empTriadic m)| := by
            rw [integral_sub (f.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
              (app.continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))]
        _ ≤ ∫ g, |f g - app g| ∂(empTriadic m) := abs_integral_le_integral_abs
        _ ≤ ∫ _g, (ε / 3) ∂(empTriadic m) := integral_mono_of_nonneg
            (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) (ae_of_all _ hpt)
        _ = ε / 3 := by simp
    have hconst : ∀ {m : ℕ}, r ≤ m → ∫ g, app g ∂(empTriadic m) =
        ∑ a : Fin (3 ^ r), coef a * (1 / ((3 ^ r : ℕ) : ℝ)) := fun {m} hm => by
      have _ := empTriadic_isProb m
      have hfn : (fun g => app g) = fun g => ∑ a : Fin (3 ^ r), coef a * triadicCyl r a g := by
        ext g; simp [app]
      rw [hfn, integral_finsetSum _ fun a _ =>
        ((triadicCyl r a).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _]
      exact sum_congr rfl fun a _ => by rw [integral_const_mul, hcyl_exact r a hm]
    refine ⟨r, fun m hm n hn => ?_⟩
    have hdm := hbd m; have hdn := hbd n
    set dm := ∫ g, f g ∂(empTriadic m) - ∫ g, app g ∂(empTriadic m)
    set dn := ∫ g, f g ∂(empTriadic n) - ∫ g, app g ∂(empTriadic n)
    have heq : ∫ g, f g ∂(empTriadic m) - ∫ g, f g ∂(empTriadic n) = dm - dn := by
      have hcm := hconst hm; have hcn := hconst hn; dsimp only [dm, dn]; linarith
    have hab : |dm - dn| ≤ |dm| + |dn| := by
      have h0 := abs_sub_le dm 0 dn; rwa [sub_zero, zero_sub, abs_neg] at h0
    rw [Real.dist_eq, heq]; linarith
  let seq : ℕ → ProbabilityMeasure TriadicOdometer := fun m => ⟨empTriadic m, empTriadic_isProb m⟩
  obtain ⟨plim, _, hplim⟩ := isCompact_univ.ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map seq) (by simp)
  have hplim_int : ∀ f : C(TriadicOdometer, ℝ),
      Tendsto (fun m => ∫ g, f g ∂(empTriadic m)) atTop (𝓝 (∫ g, f g ∂(plim : Measure _))) :=
    fun f => by
      obtain ⟨cf, hcf⟩ := cauchySeq_tendsto_of_complete (hcauchy f)
      obtain ⟨B, _, hB⟩ := continuousMap_abs_bound f
      have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplim
        ⟨f, 2 * B, fun x y => by
          change |f x - f y| ≤ 2 * B
          have hab : |f x - f y| ≤ |f x| + |f y| := by simpa using abs_sub_le (f x) 0 (f y)
          linarith [hB x, hB y]⟩
      rwa [tendsto_nhds_unique (hcf.mono_left (Ultrafilter.of_le atTop)) h2] at hcf
  have hseq_t : Tendsto seq atTop (𝓝 plim) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => hplim_int g.toContinuousMap
  have heq_m : haarTriadic = (plim : Measure TriadicOdometer) := by
    have _ : Nonempty (ProbabilityMeasure TriadicOdometer) := ⟨seq 0⟩
    exact congrArg ProbabilityMeasure.toMeasure hseq_t.limUnder_eq
  have hprob : IsProbabilityMeasure haarTriadic := heq_m ▸ plim.prop
  have _ : IsProbabilityMeasure haarTriadic := hprob
  have hint : ∀ f : C(TriadicOdometer, ℝ),
      Tendsto (fun m => ∫ g, f g ∂(empTriadic m)) atTop (𝓝 (∫ g, f g ∂haarTriadic)) := by
    simpa [heq_m] using hplim_int
  have hinv : haarTriadic.map triadicSucc = haarTriadic := by
    have _ : IsProbabilityMeasure (haarTriadic.map triadicSucc) :=
      (Measure.isProbabilityMeasure_map_iff triadicSucc_continuous.measurable.aemeasurable).2 ‹_›
    have hfin : (⟨haarTriadic.map triadicSucc, inferInstance⟩ : FiniteMeasure TriadicOdometer) =
        ⟨haarTriadic, inferInstance⟩ :=
      FiniteMeasure.ext_of_forall_integral_eq fun g => by
        let f : C(TriadicOdometer, ℝ) := g.toContinuousMap
        change ∫ x, f x ∂(haarTriadic.map triadicSucc) = ∫ x, f x ∂haarTriadic
        rw [integral_map triadicSucc_continuous.measurable.aemeasurable
          f.continuous.aestronglyMeasurable]
        let fT : C(TriadicOdometer, ℝ) := f.comp ⟨triadicSucc, triadicSucc_continuous⟩
        obtain ⟨B, hB0, hB⟩ := continuousMap_abs_bound f
        have hdiff : Tendsto (fun m => ∫ x, fT x ∂(empTriadic m) - ∫ x, f x ∂(empTriadic m))
            atTop (𝓝 0) := by
          have hpow_t : Tendsto (fun m : ℕ => (2 * B) / ((3 ^ m : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (by
              simpa only [Nat.cast_pow, Nat.cast_ofNat] using
                tendsto_pow_atTop_atTop_of_one_lt (r := (3 : ℝ)) (by norm_num))
          refine squeeze_zero_norm (fun m => ?_) hpow_t
          have h3p : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (triadicPow_pos m)
          rw [Real.norm_eq_abs, hemp_int, hemp_int, ← sub_div, abs_div]
          rw [show |((3 ^ m : ℕ) : ℝ)| = ((3 ^ m : ℕ) : ℝ) from abs_of_pos h3p]
          refine div_le_div_of_nonneg_right ?_ h3p.le
          have htel : ∑ j ∈ range (3 ^ m), fT (triadicSucc^[j] triadicZero) -
              ∑ j ∈ range (3 ^ m), f (triadicSucc^[j] triadicZero) =
              f (triadicSucc^[3 ^ m] triadicZero) - f triadicZero := by
            have h1 : ∀ n : ℕ, ∑ j ∈ range n, (f (triadicSucc^[j + 1] triadicZero) -
                f (triadicSucc^[j] triadicZero)) =
                f (triadicSucc^[n] triadicZero) - f triadicZero := by
              intro n; induction n with
              | zero => simp
              | succ s ih => rw [sum_range_succ, ih]; ring
            rw [← sum_sub_distrib, ← h1 (3 ^ m)]
            exact sum_congr rfl fun j _ => by simp [fT, Function.iterate_succ_apply']
          rw [htel]
          have hab : |f (triadicSucc^[3 ^ m] triadicZero) - f triadicZero| ≤
              |f (triadicSucc^[3 ^ m] triadicZero)| + |f triadicZero| := by
            simpa using abs_sub_le (f (triadicSucc^[3 ^ m] triadicZero)) 0 (f triadicZero)
          linarith [hB (triadicSucc^[3 ^ m] triadicZero), hB triadicZero, hB0]
        exact tendsto_nhds_unique (hint fT) (by simpa using (hint f).add hdiff)
    exact congrArg (fun ν : FiniteMeasure TriadicOdometer => (ν : Measure TriadicOdometer)) hfin
  exact ⟨⟨hprob, hinv⟩, fun r a => tendsto_nhds_unique (hint (triadicCyl r a)) (hcyl_t r a)⟩

private theorem prodShift_iterate (n : ℕ) (p : Subshift × TriadicOdometer) :
    prodShift^[n] p = (shiftMap^[n] p.1, triadicSucc^[n] p.2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']; rfl

private theorem prodShift_isMinimal : IsMinimalSystem prodShift := by
  intro A hAcl ⟨⟨x0, g0⟩, h0⟩ hTA
  have hiter : ∀ n : ℕ, prodShift^[n] (x0, g0) ∈ A := by
    intro n; induction n with
    | zero => exact h0
    | succ k ih => rw [Function.iterate_succ_apply']; exact hTA ⟨_, ih, rfl⟩
  refine eq_univ_of_forall fun ⟨x, g⟩ => hAcl.closure_eq ▸ mem_closure_iff_nhds.mpr fun U hU => ?_
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  obtain ⟨U1, hU1, U2, hU2, hsub⟩ := hU
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let _ : MetricSpace (∀ k : ℕ, Fin (3 ^ k)) := PiNat.metricSpace
  let ms1 : MetricSpace Subshift := Subtype.metricSpace
  let ms2 : MetricSpace TriadicOdometer := Subtype.metricSpace
  obtain ⟨δ1, hδ1, hB1⟩ := (@Metric.mem_nhds_iff Subshift ms1.toPseudoMetricSpace x U1).mp hU1
  obtain ⟨δ2, hδ2, hB2⟩ :=
    (@Metric.mem_nhds_iff TriadicOdometer ms2.toPseudoMetricSpace g U2).mp hU2
  obtain ⟨K1, hK1⟩ := exists_pow_lt_of_lt_one hδ1 (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨K2, hK2⟩ := exists_pow_lt_of_lt_one hδ2 (by norm_num : (1 / 2 : ℝ) < 1)
  let L : ℕ := K1 + 1
  let m : ℕ := K2 + 1
  obtain ⟨k0, s0, hs0, hword⟩ : ∃ k0 s0 : ℕ, s0 + L ≤ blockLen k0 ∧
      ∀ i < L, x.1 i = blockSym k0 BlockTag.C (s0 + i) := by
    have hV : (⋂ i ∈ range L, {y : ℕ → Bool | y i = x.1 i}) ∈ 𝓝 x.1 :=
      (isOpen_biInter_finset fun i _ =>
        (isOpen_discrete ({x.1 i} : Set Bool)).preimage (continuous_apply i)).mem_nhds
        (by simp)
    obtain ⟨_, hmem, ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.mp x.2 _ hV
    obtain ⟨k0, hk0⟩ := (blockLen_strictMono.tendsto_atTop.eventually_ge_atTop (n + L)).exists
    refine ⟨k0, n, hk0, fun i hi => ?_⟩
    have hmi : rawShift^[n] omegaStar i = x.1 i := mem_iInter₂.mp hmem i (mem_range.mpr hi)
    rw [rawShift_iterate_apply] at hmi
    exact hmi.symm.trans (omegaStar_eq_blockSym (by omega))
  let k1 : ℕ := max k0 m
  obtain ⟨s1, hs1, hw1⟩ : ∃ s1 : ℕ, s1 + L ≤ blockLen (k1 + 2) ∧
      ∀ i < L, x.1 i = blockSym (k1 + 2) BlockTag.D (s1 + i) := by
    obtain ⟨a, ha, hca⟩ := blockContains_C_step2 k1 BlockTag.D
    have hpref : ∀ j < blockLen k0,
        blockSym k0 BlockTag.C j = blockSym k1 BlockTag.C j := fun j hj =>
      (omegaStar_eq_blockSym hj).symm.trans
        (omegaStar_eq_blockSym (lt_of_lt_of_le hj (blockLen_mono (le_max_left k0 m))))
    have h01 : blockLen k0 ≤ blockLen k1 := blockLen_mono (le_max_left k0 m)
    exact ⟨a + s0, by omega, fun i hi => by
      rw [hword i hi, hpref (s0 + i) (by omega), ← hca (s0 + i)
        (lt_of_lt_of_le (by omega) (blockLen_mono (le_max_left k0 m))), Nat.add_assoc]⟩
  let r : ℕ := k1 + 2
  have hM_le : 3 ^ m ≤ 2 * multParam r - 1 := by
    have h34 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
    have h4 : 4 ^ m ≤ multParam r := by
      unfold multParam; exact Nat.pow_le_pow_right (by omega) (by omega)
    have := multParam_ge r; omega
  have hcyl_open :
      IsOpen (⋂ i ∈ range (blockLen (r + 1)), {z : Subshift | z.1 i = omegaStar i}) :=
    isOpen_biInter_finset fun i _ => (isOpen_discrete ({omegaStar i} : Set Bool)).preimage
      ((continuous_apply i).comp
        (continuous_subtype_val : Continuous (Subtype.val : Subshift → ℕ → Bool)))
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℕ,
      ∀ i < blockLen (r + 1), (shiftMap^[t0] x0).1 i = blockSym (r + 1) BlockTag.C i := by
    let orbCl : Set Subshift := closure (range fun n : ℕ => shiftMap^[n] x0)
    have hU2 := shiftMap_isMinimal orbCl isClosed_closure ⟨x0, subset_closure ⟨0, rfl⟩⟩
      (by
        rintro _ ⟨z, hz, rfl⟩
        refine mem_closure_iff_nhds.mpr fun W hW => ?_
        obtain ⟨_, hW', ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.mp hz _
          (shiftMap_continuous.continuousAt hW)
        exact ⟨_, hW', ⟨n + 1, Function.iterate_succ_apply' shiftMap n x0⟩⟩)
    obtain ⟨_, hmem, ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.mp (hU2 ▸ mem_univ omegaPoint) _
      (hcyl_open.mem_nhds (by simp [omegaPoint]))
    refine ⟨n, fun i hi => ?_⟩
    have hmi : (shiftMap^[n] x0).1 i = omegaStar i := mem_iInter₂.mp hmem i (mem_range.mpr hi)
    exact hmi.trans (omegaStar_eq_blockSym hi)
  have hsum1 := coprime_step_residue_sum (coprime_blockLen_triadic r m).1 (triadicPow_pos m)
    ((g0.1 m).1 + t0 + blockLen r + s1) (g.1 m)
  obtain ⟨j, hjm, hjmod⟩ : ∃ j < 3 ^ m,
      (((g0.1 m).1 + t0 + blockLen r + s1) + j * blockLen r) % 3 ^ m = (g.1 m).1 := by
    by_contra hall
    have h0 : ∑ j ∈ range (3 ^ m),
        (if (((g0.1 m).1 + t0 + blockLen r + s1) + j * blockLen r) % 3 ^ m = (g.1 m).1
          then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun j hj => if_neg fun h => hall ⟨j, mem_range.mp hj, h⟩
    linarith
  let N : ℕ := t0 + (j + 1) * blockLen r + s1
  refine ⟨prodShift^[N] (x0, g0), hsub ⟨?_, ?_⟩, hiter N⟩
  · apply hB1
    have hcyl : (shiftMap^[N] x0).1 ∈ PiNat.cylinder x.1 L :=
      PiNat.mem_cylinder_iff.mpr fun i hi => by
        rw [shiftMap_iterate_val, rawShift_iterate_apply]
        have hpos : N + i = t0 + ((j + 1) * blockLen r + (s1 + i)) := by dsimp only [N]; ring
        have hlt1 : s1 + i < blockLen r := by dsimp only [r]; omega
        have hlt2 : (j + 1) * blockLen r + (s1 + i) < blockLen (r + 1) := by
          calc (j + 1) * blockLen r + (s1 + i) < (j + 1) * blockLen r + blockLen r :=
                Nat.add_lt_add_left hlt1 _
            _ = (j + 2) * blockLen r := by ring
            _ ≤ (2 * multParam r) * blockLen r :=
                Nat.mul_le_mul_right _ (by have := multParam_ge r; omega)
            _ = blockLen (r + 1) := rfl
        have htr := ht0 ((j + 1) * blockLen r + (s1 + i)) hlt2
        rw [shiftMap_iterate_val, rawShift_iterate_apply] at htr
        rw [hpos, htr, blockSym_slot r BlockTag.C (j + 1) hlt1]
        simp only [childTag, Nat.succ_ne_zero, ↓reduceIte]
        exact (hw1 i hi).symm
    let _ : MetricSpace Subshift := ms1
    have hd : dist (shiftMap^[N] x0) x ≤ (1 / 2 : ℝ) ^ L :=
      (PiNat.mem_cylinder_iff_dist_le (x := x.1) (y := (shiftMap^[N] x0).1) (n := L)).mp hcyl
    rw [Metric.mem_ball, prodShift_iterate]
    exact lt_of_le_of_lt hd (lt_trans (pow_lt_pow_right_of_lt_one₀ (by positivity)
      (by norm_num) (Nat.lt_succ_self K1)) hK1)
  · apply hB2
    have hgm : (triadicSucc^[N] g0).1 m = g.1 m := Fin.ext (by
      rw [triadicSucc_iterate_val,
        show (g0.1 m).1 + N = ((g0.1 m).1 + t0 + blockLen r + s1) + j * blockLen r by
          dsimp only [N]; ring, hjmod])
    have hcyl : (triadicSucc^[N] g0).1 ∈ PiNat.cylinder g.1 m :=
      PiNat.mem_cylinder_iff.mpr fun t ht => Fin.ext (by
        rw [← triadic_mod_le _ (Nat.le_of_lt ht), ← triadic_mod_le g (Nat.le_of_lt ht), hgm])
    let _ : MetricSpace TriadicOdometer := ms2
    have hd : dist (triadicSucc^[N] g0) g ≤ (1 / 2 : ℝ) ^ m :=
      (PiNat.mem_cylinder_iff_dist_le (x := g.1) (y := (triadicSucc^[N] g0).1) (n := m)).mp hcyl
    rw [Metric.mem_ball, prodShift_iterate]
    exact lt_of_le_of_lt hd (lt_trans (pow_lt_pow_right_of_lt_one₀ (by positivity)
      (by norm_num) (Nat.lt_succ_self K2)) hK2)

private theorem prod_uniform_approx (F : C(Subshift × TriadicOdometer, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L m : ℕ) (coef : (Fin L → Bool) → Fin (3 ^ m) → ℝ), ∀ p : Subshift × TriadicOdometer,
      |F p - ∑ u : Fin L → Bool, ∑ a : Fin (3 ^ m),
        coef u a * (cylInd L u p.1 * triadicCyl m a p.2)| < ε := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let _ : MetricSpace (∀ k : ℕ, Fin (3 ^ k)) := PiNat.metricSpace
  let _ : MetricSpace Subshift := Subtype.metricSpace
  let _ : MetricSpace TriadicOdometer := Subtype.metricSpace
  let msPr : MetricSpace (Subshift × TriadicOdometer) := inferInstance
  have _ : CompactSpace Subshift := subshift_compactSpace
  have _ : CompactSpace TriadicOdometer := triadic_compactSpace
  have huc : @UniformContinuous (Subshift × TriadicOdometer) ℝ msPr.toUniformSpace _ F :=
    @CompactSpace.uniformContinuous_of_continuous (Subshift × TriadicOdometer) ℝ
      msPr.toUniformSpace _ instCompactSpaceProd F F.continuous
  obtain ⟨δ, hδ, hclose⟩ := (@Metric.uniformContinuous_iff (Subshift × TriadicOdometer) ℝ
    msPr.toPseudoMetricSpace _ F).mp huc ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  let m : ℕ := K + 1
  have hcl : ∀ p q : Subshift × TriadicOdometer,
      (∀ i : Fin m, p.1.1 i.1 = q.1.1 i.1) → p.2.1 m = q.2.1 m → |F p - F q| < ε := by
    intro p q h1 h2
    have hlt0 : (1 / 2 : ℝ) ^ m < δ := lt_trans
      (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self K)) hK
    have hd1 : dist p.1 q.1 < δ := lt_of_le_of_lt
      ((PiNat.mem_cylinder_iff_dist_le (x := q.1.1) (y := p.1.1) (n := m)).mp
        (PiNat.mem_cylinder_iff.mpr fun i hi => h1 ⟨i, hi⟩)) hlt0
    have hd2 : dist p.2 q.2 < δ := lt_of_le_of_lt
      ((PiNat.mem_cylinder_iff_dist_le (x := q.2.1) (y := p.2.1) (n := m)).mp
        (PiNat.mem_cylinder_iff.mpr fun t ht => Fin.ext (by
          rw [← triadic_mod_le p.2 (Nat.le_of_lt ht),
            ← triadic_mod_le q.2 (Nat.le_of_lt ht), h2]))) hlt0
    have hdp : dist p q < δ := max_lt hd1 hd2
    simpa [Real.dist_eq] using hclose hdp
  have hex : ∀ (u : Fin m → Bool) (a : Fin (3 ^ m)), ∃ c : ℝ,
      ∀ p : Subshift × TriadicOdometer,
        (∀ i : Fin m, p.1.1 i.1 = u i) → p.2.1 m = a → |F p - c| < ε := fun u a => by
    by_cases h : ∃ q : Subshift × TriadicOdometer,
        (∀ i : Fin m, q.1.1 i.1 = u i) ∧ q.2.1 m = a
    · obtain ⟨q, hq1, hq2⟩ := h
      exact ⟨F q, fun p hp1 hp2 => hcl p q (fun i => (hp1 i).trans (hq1 i).symm)
        (hp2.trans hq2.symm)⟩
    · exact ⟨0, fun p hp1 hp2 => False.elim (h ⟨p, hp1, hp2⟩)⟩
  choose coef hcc using hex
  refine ⟨m, m, coef, fun p => ?_⟩
  let up : Fin m → Bool := fun i => p.1.1 i.1
  have hsum : ∑ u : Fin m → Bool, ∑ a : Fin (3 ^ m),
      coef u a * (cylInd m u p.1 * triadicCyl m a p.2) = coef up (p.2.1 m) := by
    rw [Finset.sum_eq_single up]
    · rw [Finset.sum_eq_single (p.2.1 m)]
      · have h1 : cylInd m up p.1 = 1 := if_pos fun _ => rfl
        have h2 : triadicCyl m (p.2.1 m) p.2 = 1 := by simp [triadicCyl]
        rw [h1, h2, mul_one, mul_one]
      · intro a _ hne; have h2 : triadicCyl m a p.2 = 0 := by simp [triadicCyl, Ne.symm hne]
        rw [h2, mul_zero, mul_zero]
      · intro hnot; exact False.elim (hnot (mem_univ _))
    · intro u _ hne
      refine sum_eq_zero fun a _ => ?_
      have h1 : cylInd m u p.1 = 0 := if_neg fun hall => hne (funext fun i => (hall i).symm)
      rw [h1, zero_mul, mul_zero]
    · intro hnot; exact False.elim (hnot (mem_univ _))
  rw [hsum]; exact hcc up (p.2.1 m) p (fun _ => rfl) rfl

private theorem omegaStar_AB_run (r : ℕ) {q i : ℕ}
    (hq : q < (2 * multParam (r + 1) - 1) * multParam r) (hi : i < blockLen r) :
    omegaStar (blockLen (r + 1) + q * (2 * blockLen r) + i) = blockSym r BlockTag.A i ∧
    omegaStar (blockLen (r + 1) + q * (2 * blockLen r) + (blockLen r + i)) =
      blockSym r BlockTag.B i := by
  have hmr := multParam_pos r
  let d : ℕ := q / multParam r
  let s : ℕ := q % multParam r
  have hqeq : q = d * multParam r + s := by rw [mul_comm d, Nat.div_add_mod]
  have hs : s < multParam r := Nat.mod_lt q hmr
  have hd : d < 2 * multParam (r + 1) - 1 := (Nat.div_lt_iff_lt_mul hmr).mpr hq
  have hposA : blockLen (r + 1) + q * (2 * blockLen r) + i =
      (d + 1) * blockLen (r + 1) + ((2 * s) * blockLen r + i) := by
    rw [hqeq]; simp only [blockLen]; ring
  have hposB : blockLen (r + 1) + q * (2 * blockLen r) + (blockLen r + i) =
      (d + 1) * blockLen (r + 1) + ((2 * s + 1) * blockLen r + i) := by
    rw [hqeq]; simp only [blockLen]; ring
  have hltA : (2 * s) * blockLen r + i < blockLen (r + 1) := by
    calc (2 * s) * blockLen r + i < (2 * s) * blockLen r + blockLen r :=
          Nat.add_lt_add_left hi _
      _ = (2 * s + 1) * blockLen r := by ring
      _ ≤ (2 * multParam r) * blockLen r := Nat.mul_le_mul_right _ (by omega)
      _ = blockLen (r + 1) := rfl
  have hltB : (2 * s + 1) * blockLen r + i < blockLen (r + 1) := by
    calc (2 * s + 1) * blockLen r + i < (2 * s + 1) * blockLen r + blockLen r :=
          Nat.add_lt_add_left hi _
      _ = (2 * s + 2) * blockLen r := by ring
      _ ≤ (2 * multParam r) * blockLen r := Nat.mul_le_mul_right _ (by omega)
      _ = blockLen (r + 1) := rfl
  have htop : ∀ w < blockLen (r + 1), (d + 1) * blockLen (r + 1) + w < blockLen (r + 2) :=
    fun w hw => by
      calc (d + 1) * blockLen (r + 1) + w < (d + 1) * blockLen (r + 1) + blockLen (r + 1) :=
            Nat.add_lt_add_left hw _
        _ = (d + 2) * blockLen (r + 1) := by ring
        _ ≤ (2 * multParam (r + 1)) * blockLen (r + 1) :=
            Nat.mul_le_mul_right _ (by have := multParam_pos (r + 1); omega)
        _ = blockLen (r + 2) := rfl
  have hchC : childTag BlockTag.C (r + 1) (d + 1) = BlockTag.D := by simp [childTag]
  have hchDA : childTag BlockTag.D r (2 * s) = BlockTag.A := by simp [childTag]
  have hchDB : childTag BlockTag.D r (2 * s + 1) = BlockTag.B := by
    have hm2 : (2 * s + 1) % 2 = 1 := by rw [Nat.mul_add_mod]
    simp [childTag, hm2]
  refine ⟨?_, ?_⟩
  · rw [hposA, omegaStar_eq_blockSym (htop _ hltA), blockSym_slot (r + 1) BlockTag.C (d + 1) hltA,
      hchC, blockSym_slot r BlockTag.D (2 * s) hi, hchDA]
  · rw [hposB, omegaStar_eq_blockSym (htop _ hltB), blockSym_slot (r + 1) BlockTag.C (d + 1) hltB,
      hchC, blockSym_slot r BlockTag.D (2 * s + 1) hi, hchDB]

private theorem omegaPoint_prod_generic (g : TriadicOdometer) :
    (omegaPoint, g) ∈ genericPoints prodShift prodMu := by
  have _ : CompactSpace Subshift := subshift_compactSpace
  have _ : CompactSpace TriadicOdometer := triadic_compactSpace
  have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
  have _ : BorelSpace TriadicOdometer := Subtype.borelSpace triadicSet
  have _ : IsProbabilityMeasure mu := convexMix_invariant_and_oneObs.2.2.1.1
  have _ : IsProbabilityMeasure haarTriadic := haarTriadic_spec.1.1
  have hjoint : ∀ (L : ℕ) (u : Fin L → Bool) (m : ℕ) (a : Fin (3 ^ m)),
      Tendsto (fun N => birkhoffAverage ℝ prodShift
        (fun p => cylInd L u p.1 * triadicCyl m a p.2) N (omegaPoint, g))
        atTop (𝓝 (symFreq L u / ((3 ^ m : ℕ) : ℝ))) := fun L u m a => by
    let M : ℕ := 3 ^ m
    have hMp : 0 < M := triadicPow_pos m
    have hMpr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMp
    let target : ℝ := symFreq L u / (M : ℝ)
    have hsf01 : 0 ≤ symFreq L u ∧ symFreq L u ≤ 1 := by
      rw [← mu_integral_cylInd L u]
      exact ⟨integral_nonneg fun x => by simp only [cylInd, ContinuousMap.coe_mk]; split_ifs <;>
          norm_num,
        (integral_mono_of_nonneg (ae_of_all _ fun x => by
            simp only [cylInd, ContinuousMap.coe_mk]; split_ifs <;> norm_num)
          (integrable_const 1) (ae_of_all _ fun x => by
            simp only [cylInd, ContinuousMap.coe_mk]; split_ifs <;> norm_num)).trans (by simp)⟩
    have ht01 : 0 ≤ target ∧ target ≤ 1 :=
      ⟨div_nonneg hsf01.1 hMpr.le, (div_le_one hMpr).mpr (hsf01.2.trans
        (by exact_mod_cast (Nat.succ_le_of_lt hMp : 1 ≤ M)))⟩
    let resInd : ℕ → ℝ := fun n => if ((g.1 m).1 + n) % M = a.1 then 1 else 0
    let ψ : ℕ → ℝ := fun n => cylInd L u (shiftMap^[n] omegaPoint) * resInd n
    have hψ01 : ∀ n, 0 ≤ ψ n ∧ ψ n ≤ 1 := fun n => by
      have hc : 0 ≤ cylInd L u (shiftMap^[n] omegaPoint) ∧
          cylInd L u (shiftMap^[n] omegaPoint) ≤ 1 := by
        simp only [cylInd, ContinuousMap.coe_mk]; split_ifs <;> constructor <;> norm_num
      have hr : 0 ≤ resInd n ∧ resInd n ≤ 1 := by
        simp only [resInd]; split_ifs <;> constructor <;> norm_num
      exact ⟨mul_nonneg hc.1 hr.1, mul_le_one₀ hc.2 hr.1 hr.2⟩
    have hψ_le_res : ∀ n, ψ n ≤ resInd n := fun n => by
      have hc : cylInd L u (shiftMap^[n] omegaPoint) ≤ 1 := by
        simp only [cylInd, ContinuousMap.coe_mk]; split_ifs <;> norm_num
      have hr : 0 ≤ resInd n := by simp only [resInd]; split_ifs <;> norm_num
      simpa using mul_le_mul_of_nonneg_right hc hr
    have havg_t : Tendsto (fun r => (blockFreq L u r BlockTag.A + blockFreq L u r BlockTag.B) / 2)
        atTop (𝓝 (symFreq L u)) :=
      (((limitFreq_AB L u (Or.inl rfl)).1).add ((limitFreq_AB L u (Or.inr rfl)).1)).div_const 2
    have hLp_t : Tendsto (fun r : ℕ => (L : ℝ) / (blockLen r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp blockLen_strictMono.tendsto_atTop)
    have hMm_t : Tendsto (fun r : ℕ => (1 + 4 * (M : ℝ)) / (multParam r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (by
        have h4 : Tendsto (fun r : ℕ => (4 : ℝ) ^ (r + 2)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by norm_num)).comp
            (tendsto_add_atTop_nat 2)
        exact h4.congr fun r => by unfold multParam; push_cast; rfl)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / 9
    have hη : 0 < η := by positivity
    obtain ⟨K0, hK0⟩ := eventually_atTop.mp
      ((blockLen_strictMono.tendsto_atTop.eventually_ge_atTop L).and
        ((havg_t.eventually (Metric.ball_mem_nhds _ hη)).and
          ((hLp_t.eventually (gt_mem_nhds hη)).and (hMm_t.eventually (gt_mem_nhds hη)))))
    have hsuper : ∀ {r : ℕ}, K0 ≤ r → ∀ (off : ℕ),
        (∀ j < M, ∀ i < blockLen r,
          omegaStar (off + j * (2 * blockLen r) + i) = blockSym r BlockTag.A i ∧
          omegaStar (off + j * (2 * blockLen r) + (blockLen r + i)) = blockSym r BlockTag.B i) →
        |∑ t ∈ range (M * (2 * blockLen r)), ψ (off + t) -
          ((M * (2 * blockLen r) : ℕ) : ℝ) * target| ≤
          2 * η * ((M * (2 * blockLen r) : ℕ) : ℝ) := fun {r} hr off htile => by
      obtain ⟨hLr, hfreq, hLr_η, _⟩ := hK0 r hr
      rw [Real.dist_eq] at hfreq
      let p := blockLen r
      have hgrid : ∀ K : ℕ, ∑ t ∈ range (K * (2 * p)), ψ (off + t) =
          ∑ j ∈ range K, ∑ s ∈ range (2 * p), ψ (off + j * (2 * p) + s) := by
        intro K; induction K with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
          exact congrArg _ (sum_congr rfl fun s _ => by rw [Nat.add_assoc])
      rw [hgrid M, sum_comm]
      have hcop := (coprime_blockLen_triadic r m).2
      have hres_sum : ∀ s : ℕ, ∑ j ∈ range M, resInd (off + j * (2 * p) + s) = 1 := fun s => by
        have h1 : ∀ j, resInd (off + j * (2 * p) + s) =
            if (((g.1 m).1 + off + s) + j * (2 * p)) % M = a.1 then (1 : ℝ) else 0 := fun j => by
          simp only [resInd]; rw [show (g.1 m).1 + (off + j * (2 * p) + s) =
            ((g.1 m).1 + off + s) + j * (2 * p) by ring]
        simp_rw [h1]; exact coprime_step_residue_sum hcop hMp _ a
      let wInd : BlockTag → ℕ → ℝ := fun tg i =>
        if ∀ t : Fin L, blockSym r tg (i + t.1) = u t then 1 else 0
      have hA_eq : ∀ i < p - L, ∑ j ∈ range M, ψ (off + j * (2 * p) + i) = wInd BlockTag.A i := by
        intro i hi
        have hc : ∀ j ∈ range M, cylInd L u (shiftMap^[off + j * (2 * p) + i] omegaPoint) =
            wInd BlockTag.A i := fun j hj => by
          simp only [cylInd, ContinuousMap.coe_mk, shiftMap_iterate_val, rawShift_iterate_apply,
            omegaPoint, wInd]
          exact if_congr (forall_congr' fun t => by
            rw [Nat.add_assoc, (htile j (mem_range.mp hj) (i + t.1) (by omega)).1]) rfl rfl
        calc ∑ j ∈ range M, ψ (off + j * (2 * p) + i)
            = ∑ j ∈ range M, wInd BlockTag.A i * resInd (off + j * (2 * p) + i) :=
              sum_congr rfl fun j hj => by dsimp only [ψ]; rw [hc j hj]
          _ = wInd BlockTag.A i * ∑ j ∈ range M, resInd (off + j * (2 * p) + i) := by
              rw [← mul_sum]
          _ = wInd BlockTag.A i := by rw [hres_sum, mul_one]
      have hB_eq : ∀ i < p - L,
          ∑ j ∈ range M, ψ (off + j * (2 * p) + (p + i)) = wInd BlockTag.B i := by
        intro i hi
        have hc : ∀ j ∈ range M, cylInd L u (shiftMap^[off + j * (2 * p) + (p + i)] omegaPoint) =
            wInd BlockTag.B i := fun j hj => by
          simp only [cylInd, ContinuousMap.coe_mk, shiftMap_iterate_val, rawShift_iterate_apply,
            omegaPoint, wInd]
          exact if_congr (forall_congr' fun t => by
            rw [Nat.add_assoc (off + j * (2 * p)), Nat.add_assoc p i t.1,
              (htile j (mem_range.mp hj) (i + t.1) (by omega)).2]) rfl rfl
        calc ∑ j ∈ range M, ψ (off + j * (2 * p) + (p + i))
            = ∑ j ∈ range M, wInd BlockTag.B i * resInd (off + j * (2 * p) + (p + i)) :=
              sum_congr rfl fun j hj => by dsimp only [ψ]; rw [hc j hj]
          _ = wInd BlockTag.B i * ∑ j ∈ range M, resInd (off + j * (2 * p) + (p + i)) := by
              rw [← mul_sum]
          _ = wInd BlockTag.B i := by rw [hres_sum, mul_one]
      have hseam : ∀ s : ℕ, 0 ≤ ∑ j ∈ range M, ψ (off + j * (2 * p) + s) ∧
          ∑ j ∈ range M, ψ (off + j * (2 * p) + s) ≤ 1 := fun s =>
        ⟨sum_nonneg fun j _ => (hψ01 _).1,
          (sum_le_sum fun j _ => hψ_le_res _).trans (hres_sum s).le⟩
      have hsp2 : 2 * p = p + p := two_mul p
      have hspL : p = (p - L) + L := (Nat.sub_add_cancel hLr).symm
      let F : ℕ → ℝ := fun s => ∑ j ∈ range M, ψ (off + j * (2 * p) + s)
      change |∑ s ∈ range (2 * p), F s - _| ≤ _
      have hsplitF : ∑ s ∈ range (2 * p), F s =
          (∑ i ∈ range (p - L), wInd BlockTag.A i + ∑ i ∈ range (p - L), wInd BlockTag.B i) +
          (∑ t ∈ range L, F ((p - L) + t) + ∑ t ∈ range L, F (p + ((p - L) + t))) := by
        rw [hsp2, sum_range_add]
        have h1 : ∑ s ∈ range p, F s =
            ∑ i ∈ range (p - L), wInd BlockTag.A i + ∑ t ∈ range L, F ((p - L) + t) := by
          conv_lhs => rw [hspL]
          rw [sum_range_add]; congr 1; exact sum_congr rfl fun i hi => hA_eq i (mem_range.mp hi)
        have h2 : ∑ s ∈ range p, F (p + s) =
            ∑ i ∈ range (p - L), wInd BlockTag.B i + ∑ t ∈ range L, F (p + ((p - L) + t)) := by
          have hr : range p = range ((p - L) + L) := congrArg Finset.range hspL
          rw [hr, sum_range_add]; congr 1
          exact sum_congr rfl fun i hi => hB_eq i (mem_range.mp hi)
        rw [h1, h2]; ring
      have hw_eq : ∀ tg,
          ∑ i ∈ range (p - L), wInd tg i = (p : ℝ) * blockFreq L u r tg := fun tg => by
        have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (blockLen_pos r).ne'
        unfold blockFreq wordCount
        dsimp only [p] at hpne ⊢
        rw [mul_div_cancel₀ _ hpne, Nat.cast_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [zero_add, wInd]; split_ifs <;> norm_num
      have htail0 : 0 ≤ ∑ t ∈ range L, F ((p - L) + t) + ∑ t ∈ range L, F (p + ((p - L) + t)) :=
        add_nonneg (sum_nonneg fun t _ => (hseam _).1) (sum_nonneg fun t _ => (hseam _).1)
      have htailL : ∑ t ∈ range L, F ((p - L) + t) + ∑ t ∈ range L, F (p + ((p - L) + t)) ≤
          2 * (L : ℝ) := by
        have h1 : ∑ t ∈ range L, F ((p - L) + t) ≤ (L : ℝ) :=
          (sum_le_sum fun t _ => (hseam _).2).trans (by simp)
        have h2 : ∑ t ∈ range L, F (p + ((p - L) + t)) ≤ (L : ℝ) :=
          (sum_le_sum fun t _ => (hseam _).2).trans (by simp)
        linarith
      have hmt : ((M * (2 * p) : ℕ) : ℝ) * target = (2 * (p : ℝ)) * symFreq L u := by
        dsimp only [target]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          mul_comm (M : ℝ), mul_assoc, mul_div_cancel₀ _ hMpr.ne']
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (blockLen_pos r)
      have hL_le : 2 * (L : ℝ) ≤ η * (2 * (p : ℝ)) := by
        have := (div_lt_iff₀ hp_pos).mp hLr_η; linarith
      have hf_le : |(2 * (p : ℝ)) *
          ((blockFreq L u r BlockTag.A + blockFreq L u r BlockTag.B) / 2) -
          (2 * (p : ℝ)) * symFreq L u| ≤ η * (2 * (p : ℝ)) := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
        linarith [mul_lt_mul_of_pos_left hfreq (show 0 < 2 * (p : ℝ) by positivity)]
      rw [hsplitF, hw_eq, hw_eq, hmt,
        show (p : ℝ) * blockFreq L u r BlockTag.A + (p : ℝ) * blockFreq L u r BlockTag.B =
          (2 * (p : ℝ)) * ((blockFreq L u r BlockTag.A + blockFreq L u r BlockTag.B) / 2) by ring]
      have h2η : 2 * η * (2 * (p : ℝ)) ≤ 2 * η * ((M * (2 * p) : ℕ) : ℝ) := by
        have h1M : 1 * (2 * (p : ℝ)) ≤ (M : ℝ) * (2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hMp : 1 ≤ M))
            (by positivity)
        rw [one_mul] at h1M
        exact mul_le_mul_of_nonneg_left (by push_cast; exact h1M) (by positivity)
      rw [abs_le] at hf_le ⊢
      constructor <;> linarith
    have hrun : ∀ {r : ℕ}, K0 ≤ r → ∀ S : ℕ,
        S ≤ ((2 * multParam (r + 1) - 1) * multParam r) * (2 * blockLen r) →
        |∑ t ∈ range S, ψ (blockLen (r + 1) + t) - (S : ℝ) * target| ≤
          2 * η * (S : ℝ) + 2 * (M : ℝ) * (blockLen r : ℝ) := fun {r} hr S hS => by
      let B : ℕ := M * (2 * blockLen r)
      have hBp : 0 < B := Nat.mul_pos hMp (Nat.mul_pos (by omega) (blockLen_pos r))
      let Q : ℕ := S / B
      let rem : ℕ := S % B
      have hSeq : S = Q * B + rem := by rw [mul_comm Q, Nat.div_add_mod]
      have hrem : rem < B := Nat.mod_lt S hBp
      have hQ_bound : ∀ K : ℕ, K ≤ Q →
          |∑ t ∈ range (K * B), ψ (blockLen (r + 1) + t) - ((K * B : ℕ) : ℝ) * target| ≤
            2 * η * ((K * B : ℕ) : ℝ) := by
        intro K; induction K with
        | zero => intro _; simp
        | succ q ih =>
          intro hqQ
          rw [Nat.succ_mul, sum_range_add]
          have h1 := ih (Nat.le_of_succ_le hqQ)
          have h2 : |∑ t ∈ range B, ψ (blockLen (r + 1) + q * B + t) - (B : ℝ) * target| ≤
              2 * η * (B : ℝ) := hsuper hr (blockLen (r + 1) + q * B) fun j hj i hi => by
            have hqj : q * M + j < (2 * multParam (r + 1) - 1) * multParam r := by
              have hQB : (q + 1) * B ≤ S :=
                (Nat.mul_le_mul_right B hqQ).trans (by omega)
              have hle : ((q + 1) * M) * (2 * blockLen r) ≤
                  ((2 * multParam (r + 1) - 1) * multParam r) * (2 * blockLen r) := by
                calc ((q + 1) * M) * (2 * blockLen r) = (q + 1) * B := by dsimp only [B]; ring
                  _ ≤ ((2 * multParam (r + 1) - 1) * multParam r) * (2 * blockLen r) :=
                    hQB.trans hS
              have hltM := Nat.le_of_mul_le_mul_right hle (Nat.mul_pos (by omega) (blockLen_pos r))
              have : q * M + j < (q + 1) * M := by rw [Nat.succ_mul]; omega
              omega
            have h0 := omegaStar_AB_run r hqj hi
            have ha1 : blockLen (r + 1) + q * B + j * (2 * blockLen r) =
                blockLen (r + 1) + (q * M + j) * (2 * blockLen r) := by dsimp only [B]; ring
            simpa [ha1, Nat.add_assoc] using h0
          have hsh : ∑ t ∈ range B, ψ (blockLen (r + 1) + (q * B + t)) =
              ∑ t ∈ range B, ψ (blockLen (r + 1) + q * B + t) :=
            sum_congr rfl fun t _ => by rw [Nat.add_assoc]
          rw [hsh]
          have hsplit : (∑ t ∈ range (q * B), ψ (blockLen (r + 1) + t) +
              ∑ t ∈ range B, ψ (blockLen (r + 1) + q * B + t)) -
              (((q * B + B : ℕ) : ℝ) * target) =
              (∑ t ∈ range (q * B), ψ (blockLen (r + 1) + t) - ((q * B : ℕ) : ℝ) * target) +
              (∑ t ∈ range B, ψ (blockLen (r + 1) + q * B + t) - (B : ℝ) * target) := by
            push_cast; ring
          have hright : 2 * η * ((q * B + B : ℕ) : ℝ) =
              2 * η * ((q * B : ℕ) : ℝ) + 2 * η * (B : ℝ) := by push_cast; ring
          rw [hsplit, hright]
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hrem_bd : |∑ t ∈ range rem, ψ (blockLen (r + 1) + (Q * B + t)) - (rem : ℝ) * target| ≤
          2 * (M : ℝ) * (blockLen r : ℝ) := by
        have h1 : |∑ t ∈ range rem, (ψ (blockLen (r + 1) + (Q * B + t)) - target)| ≤ (rem : ℝ) :=
          (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := range rem) (g := fun _ => (1 : ℝ))
            fun t _ => abs_le.mpr
              ⟨by have := (hψ01 (blockLen (r + 1) + (Q * B + t))).1; linarith [ht01.2],
                by have := (hψ01 (blockLen (r + 1) + (Q * B + t))).2; linarith [ht01.1]⟩).trans
            (by simp))
        have h2 : ∑ t ∈ range rem, (ψ (blockLen (r + 1) + (Q * B + t)) - target) =
            ∑ t ∈ range rem, ψ (blockLen (r + 1) + (Q * B + t)) - (rem : ℝ) * target := by
          rw [sum_sub_distrib]; simp
        have h3 : (rem : ℝ) ≤ 2 * (M : ℝ) * (blockLen r : ℝ) := by
          have : (rem : ℝ) ≤ (B : ℝ) := by exact_mod_cast hrem.le
          have hBeq : (B : ℝ) = 2 * (M : ℝ) * (blockLen r : ℝ) := by
            dsimp only [B]; push_cast; ring
          linarith
        rw [← h2]; exact h1.trans h3
      have h1 := hQ_bound Q le_rfl
      have hQle : ((Q * B : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : Q * B ≤ S)
      conv_lhs => rw [hSeq]
      rw [sum_range_add]
      have hsp : (∑ t ∈ range (Q * B), ψ (blockLen (r + 1) + t) +
          ∑ t ∈ range rem, ψ (blockLen (r + 1) + (Q * B + t))) -
          ((Q * B + rem : ℕ) : ℝ) * target =
          (∑ t ∈ range (Q * B), ψ (blockLen (r + 1) + t) - ((Q * B : ℕ) : ℝ) * target) +
          (∑ t ∈ range rem, ψ (blockLen (r + 1) + (Q * B + t)) - (rem : ℝ) * target) := by
        push_cast; ring
      rw [hsp]
      linarith [abs_add_le
        (∑ t ∈ range (Q * B), ψ (blockLen (r + 1) + t) - ((Q * B : ℕ) : ℝ) * target)
        (∑ t ∈ range rem, ψ (blockLen (r + 1) + (Q * B + t)) - (rem : ℝ) * target),
        h1, hrem_bd, mul_le_mul_of_nonneg_left hQle (show 0 ≤ 2 * η by positivity)]
    refine ⟨blockLen (K0 + 2), fun N hN => ?_⟩
    obtain ⟨k, hkK, hlo, hhi⟩ :
        ∃ k : ℕ, K0 ≤ k ∧ blockLen (k + 2) ≤ N ∧ N < blockLen (k + 3) := by
      obtain ⟨J, hJ⟩ := (blockLen_strictMono.tendsto_atTop.eventually_gt_atTop N).exists
      have haux : ∀ d : ℕ, blockLen (K0 + 2) ≤ N → N < blockLen (K0 + 2 + d) →
          ∃ k, K0 ≤ k ∧ blockLen (k + 2) ≤ N ∧ N < blockLen (k + 3) := by
        intro d; induction d with
        | zero =>
          intro h1 h2; simp only [add_zero] at h2
          exact False.elim ((lt_irrefl N) (lt_of_lt_of_le h2 h1))
        | succ s ih =>
          intro h1 h2
          by_cases hc : N < blockLen (K0 + 2 + s)
          · exact ih h1 hc
          · refine ⟨K0 + s, by omega, by
              rw [show K0 + s + 2 = K0 + 2 + s by omega]; exact le_of_not_gt hc, ?_⟩
            rwa [show K0 + s + 3 = K0 + 2 + (s + 1) by omega]
      have hgt : K0 + 2 < J := blockLen_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hN hJ)
      exact haux (J - (K0 + 2)) hN (by rwa [Nat.add_sub_cancel' hgt.le])
    let p1 := blockLen (k + 1)
    let p2 := blockLen (k + 2)
    let S1 := p2 - p1
    let S2 := N - p2
    have hp12 : p1 ≤ p2 := blockLen_mono (Nat.le_succ _)
    have hS1_le : S1 ≤ ((2 * multParam (k + 1) - 1) * multParam k) * (2 * blockLen k) := by
      have h1 : p2 = 2 * multParam (k + 1) * p1 := rfl
      have h2 : p1 = 2 * multParam k * blockLen k := rfl
      have h3 : p2 - p1 = (2 * multParam (k + 1) - 1) * p1 := by rw [h1, Nat.sub_mul, one_mul]
      dsimp only [S1]; rw [h3, h2]; exact le_of_eq (by ring)
    have hS2_le : S2 ≤ ((2 * multParam (k + 2) - 1) * multParam (k + 1)) * (2 * p1) := by
      have h1 : blockLen (k + 3) = 2 * multParam (k + 2) * p2 := rfl
      have h2 : p2 = 2 * multParam (k + 1) * p1 := rfl
      have h3 : blockLen (k + 3) - p2 = (2 * multParam (k + 2) - 1) * p2 := by
        rw [h1, Nat.sub_mul, one_mul]
      exact (show S2 ≤ blockLen (k + 3) - p2 by omega).trans
        (by rw [h3, h2]; exact le_of_eq (by ring))
    have he0 : |∑ t ∈ range p1, ψ t - (p1 : ℝ) * target| ≤ (p1 : ℝ) := by
      have h1 : |∑ t ∈ range p1, (ψ t - target)| ≤ (p1 : ℝ) :=
        (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := range p1) (g := fun _ => (1 : ℝ))
          fun t _ => abs_le.mpr
            ⟨by have := (hψ01 t).1; linarith [ht01.2],
              by have := (hψ01 t).2; linarith [ht01.1]⟩).trans (by simp))
      have h2 : ∑ t ∈ range p1, (ψ t - target) = ∑ t ∈ range p1, ψ t - (p1 : ℝ) * target := by
        rw [sum_sub_distrib]; simp
      rwa [← h2]
    have he1 := hrun hkK S1 hS1_le
    have he2 := hrun (Nat.le_succ_of_le hkK) S2 hS2_le
    have hdecomp : ∑ t ∈ range N, ψ t - (N : ℝ) * target =
        (∑ t ∈ range p1, ψ t - (p1 : ℝ) * target) +
        (∑ t ∈ range S1, ψ (p1 + t) - (S1 : ℝ) * target) +
        (∑ t ∈ range S2, ψ (p2 + t) - (S2 : ℝ) * target) := by
      have hN1 : N = p2 + S2 := (Nat.add_sub_cancel' hlo).symm
      have hp21 : p2 = p1 + S1 := (Nat.add_sub_cancel' hp12).symm
      have hNr : (N : ℝ) = (p1 : ℝ) + (S1 : ℝ) + (S2 : ℝ) := by
        exact_mod_cast (show N = p1 + S1 + S2 by omega)
      have hsumN : ∑ t ∈ range N, ψ t =
          (∑ t ∈ range p1, ψ t + ∑ t ∈ range S1, ψ (p1 + t)) + ∑ t ∈ range S2, ψ (p2 + t) := by
        rw [hN1, sum_range_add]; congr 1; rw [hp21, sum_range_add]
      rw [hsumN, hNr]; ring
    have hpk_le : (blockLen k : ℝ) ≤ (p1 : ℝ) := by
      exact_mod_cast blockLen_mono (Nat.le_succ k)
    have hS12_le : (S1 : ℝ) + (S2 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show S1 + S2 ≤ N by omega)
    have htot : |∑ t ∈ range N, ψ t - (N : ℝ) * target| ≤
        2 * η * (N : ℝ) + (1 + 4 * (M : ℝ)) * (p1 : ℝ) := by
      rw [hdecomp]
      have ha1 := abs_add_le
        ((∑ t ∈ range p1, ψ t - (p1 : ℝ) * target) +
          (∑ t ∈ range S1, ψ (p1 + t) - (S1 : ℝ) * target))
        (∑ t ∈ range S2, ψ (p2 + t) - (S2 : ℝ) * target)
      have ha2 := abs_add_le (∑ t ∈ range p1, ψ t - (p1 : ℝ) * target)
        (∑ t ∈ range S1, ψ (p1 + t) - (S1 : ℝ) * target)
      linarith [mul_le_mul_of_nonneg_left hpk_le (show 0 ≤ 2 * (M : ℝ) by positivity),
        mul_le_mul_of_nonneg_left hS12_le (show 0 ≤ 2 * η by positivity)]
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (blockLen_pos _) hlo)
    have hba : birkhoffAverage ℝ prodShift
        (fun p => cylInd L u p.1 * triadicCyl m a p.2) N (omegaPoint, g) - target =
        (∑ t ∈ range N, ψ t - (N : ℝ) * target) / (N : ℝ) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      have hsum_eq : ∑ t ∈ range N,
          cylInd L u (prodShift^[t] (omegaPoint, g)).1 *
            triadicCyl m a (prodShift^[t] (omegaPoint, g)).2 = ∑ t ∈ range N, ψ t :=
        sum_congr rfl fun t _ => by
          rw [prodShift_iterate]
          simp only [ψ, resInd, M, triadicCyl, ContinuousMap.coe_mk, Fin.ext_iff,
            triadicSucc_iterate_val]
      rw [hsum_eq, sub_div, mul_div_cancel_left₀ _ hNp.ne', div_eq_inv_mul]
    have hratio : (1 + 4 * (M : ℝ)) * (p1 : ℝ) / (N : ℝ) < η := by
      have hNge : 2 * (multParam (k + 1) : ℝ) * (p1 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (hlo : 2 * multParam (k + 1) * p1 ≤ N)
      have hm_lt : (1 + 4 * (M : ℝ)) / (multParam (k + 1) : ℝ) < η :=
        (hK0 (k + 1) (Nat.le_succ_of_le hkK)).2.2.2
      have hp1p : (0 : ℝ) < (p1 : ℝ) := Nat.cast_pos.mpr (blockLen_pos _)
      have hmp : (0 : ℝ) < (multParam (k + 1) : ℝ) := Nat.cast_pos.mpr (multParam_pos _)
      calc (1 + 4 * (M : ℝ)) * (p1 : ℝ) / (N : ℝ)
          ≤ (1 + 4 * (M : ℝ)) * (p1 : ℝ) / (2 * (multParam (k + 1) : ℝ) * (p1 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos (by norm_num) hmp) hp1p)
              hNge
        _ = ((1 + 4 * (M : ℝ)) / (multParam (k + 1) : ℝ)) / 2 := by
            rw [mul_div_mul_right _ _ hp1p.ne', mul_comm (2 : ℝ), div_mul_eq_div_div]
        _ < η := by linarith
    rw [Real.dist_eq, hba, abs_div, abs_of_pos hNp]
    have hdiv := (div_le_div_of_nonneg_right htot hNp.le).trans_eq (by
      rw [add_div, mul_div_cancel_right₀ _ hNp.ne'])
    dsimp only [η] at hdiv hratio
    linarith
  intro F
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, m, coef, happ⟩ := prod_uniform_approx F (show 0 < ε / 3 by linarith)
  let app : Subshift × TriadicOdometer → ℝ := fun p =>
    ∑ u : Fin L → Bool, ∑ a : Fin (3 ^ m), coef u a * (cylInd L u p.1 * triadicCyl m a p.2)
  have hterm_cont : ∀ (u : Fin L → Bool) (a : Fin (3 ^ m)),
      Continuous (fun p : Subshift × TriadicOdometer =>
        coef u a * (cylInd L u p.1 * triadicCyl m a p.2)) := fun u a =>
    continuous_const.mul (((cylInd L u).continuous.comp continuous_fst).mul
      ((triadicCyl m a).continuous.comp continuous_snd))
  have happ_cont : Continuous app := continuous_finsetSum _ fun u _ =>
    continuous_finsetSum _ fun a _ => hterm_cont u a
  have hpt : ∀ p, |F p - app p| ≤ ε / 3 := fun p => (happ p).le
  have hprod_int : ∀ (u : Fin L → Bool) (a : Fin (3 ^ m)),
      ∫ p, cylInd L u p.1 * triadicCyl m a p.2 ∂prodMu =
        symFreq L u / ((3 ^ m : ℕ) : ℝ) := fun u a => by
    let S : Set Subshift := {x | ∀ i : Fin L, x.1 i.1 = u i}
    let T : Set TriadicOdometer := {h | h.1 m = a}
    have hSm : MeasurableSet S := by
      have : S = ⋂ i : Fin L, (fun x : Subshift => x.1 i.1) ⁻¹' {u i} := by ext x; simp [S]
      rw [this]; exact MeasurableSet.iInter fun i =>
        (isClosed_discrete ({u i} : Set Bool)).measurableSet.preimage
          (((continuous_apply i.1).comp
            (continuous_subtype_val : Continuous (Subtype.val : Subshift → ℕ → Bool))).measurable)
    have hTm : MeasurableSet T :=
      (isClosed_discrete ({a} : Set (Fin (3 ^ m)))).measurableSet.preimage
        (((continuous_apply m).comp
          (continuous_subtype_val : Continuous (Subtype.val : TriadicOdometer → _))).measurable)
    have hind1 : (fun x : Subshift => cylInd L u x) = S.indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : ∀ i : Fin L, x.1 i.1 = u i
      · simp [cylInd, S, hx]
      · simp [cylInd, S, hx]
    have hind2 : (fun h : TriadicOdometer => triadicCyl m a h) =
        T.indicator (fun _ => (1 : ℝ)) := by
      ext h; by_cases hh : h.1 m = a <;> simp [triadicCyl, T, hh]
    have hindP : (fun p : Subshift × TriadicOdometer => cylInd L u p.1 * triadicCyl m a p.2) =
        (S ×ˢ T).indicator (fun _ => (1 : ℝ)) := by
      ext ⟨x, h⟩
      by_cases hx : ∀ i : Fin L, x.1 i.1 = u i <;> by_cases hh : h.1 m = a <;>
        simp [cylInd, triadicCyl, S, T, hx, hh]
    have hi1 : (mu S).toReal = symFreq L u := by
      have h0 := mu_integral_cylInd L u
      rw [hind1, integral_indicator_const _ hSm, smul_eq_mul, mul_one] at h0
      exact h0
    have hi2 : (haarTriadic T).toReal = 1 / ((3 ^ m : ℕ) : ℝ) := by
      have h0 := haarTriadic_spec.2 m a
      rw [hind2, integral_indicator_const _ hTm, smul_eq_mul, mul_one] at h0
      exact h0
    unfold prodMu
    rw [hindP, integral_indicator_const _ (hSm.prod hTm), smul_eq_mul, mul_one,
      Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    change (mu.real S) * (haarTriadic.real T) = _
    rw [show mu.real S = (mu S).toReal from rfl,
      show haarTriadic.real T = (haarTriadic T).toReal from rfl, hi1, hi2, mul_one_div]
  have happ_int : ∫ p, app p ∂prodMu = ∑ u : Fin L → Bool, ∑ a : Fin (3 ^ m),
      coef u a * (symFreq L u / ((3 ^ m : ℕ) : ℝ)) := by
    have _ : IsProbabilityMeasure prodMu := by unfold prodMu; infer_instance
    change ∫ p, (∑ u : Fin L → Bool, ∑ a : Fin (3 ^ m),
      coef u a * (cylInd L u p.1 * triadicCyl m a p.2)) ∂prodMu = _
    rw [integral_finsetSum _ fun u _ => (continuous_finsetSum _ fun a _ =>
      hterm_cont u a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    refine sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ fun a _ =>
      (hterm_cont u a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    exact sum_congr rfl fun a _ => by rw [integral_const_mul, hprod_int u a]
  have happ_ba : Tendsto (fun N => birkhoffAverage ℝ prodShift app N (omegaPoint, g))
      atTop (𝓝 (∫ p, app p ∂prodMu)) := by
    rw [happ_int]
    refine (tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun a _ =>
      (hjoint L u m a).const_mul (coef u a)).congr fun N => ?_
    symm
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, app]
    calc (N : ℝ)⁻¹ * ∑ j ∈ range N, ∑ u : Fin L → Bool, ∑ a : Fin (3 ^ m),
            coef u a * (cylInd L u (prodShift^[j] (omegaPoint, g)).1 *
              triadicCyl m a (prodShift^[j] (omegaPoint, g)).2)
        = (N : ℝ)⁻¹ * ∑ u : Fin L → Bool, ∑ j ∈ range N, ∑ a : Fin (3 ^ m),
            coef u a * (cylInd L u (prodShift^[j] (omegaPoint, g)).1 *
              triadicCyl m a (prodShift^[j] (omegaPoint, g)).2) := by rw [sum_comm]
      _ = ∑ u : Fin L → Bool, (N : ℝ)⁻¹ * ∑ a : Fin (3 ^ m), ∑ j ∈ range N,
            coef u a * (cylInd L u (prodShift^[j] (omegaPoint, g)).1 *
              triadicCyl m a (prodShift^[j] (omegaPoint, g)).2) := by
          rw [mul_sum]; exact sum_congr rfl fun u _ => by rw [sum_comm]
      _ = ∑ u : Fin L → Bool, ∑ a : Fin (3 ^ m), coef u a * ((N : ℝ)⁻¹ * ∑ j ∈ range N,
            cylInd L u (prodShift^[j] (omegaPoint, g)).1 *
              triadicCyl m a (prodShift^[j] (omegaPoint, g)).2) :=
          sum_congr rfl fun u _ => by
            rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
            rw [← mul_sum, ← mul_assoc, mul_comm ((N : ℝ)⁻¹) (coef u a), mul_assoc]
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp happ_ba (ε / 3) (by linarith)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have h1 := hN0 N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq] at h1 ⊢
  have hNp : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
  have hba_d : |birkhoffAverage ℝ prodShift (fun p => F p) N (omegaPoint, g) -
      birkhoffAverage ℝ prodShift app N (omegaPoint, g)| ≤ ε / 3 := by
    have hNpr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNp
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sub, ← sum_sub_distrib,
      abs_mul, abs_inv, abs_of_pos hNpr]
    have hs : |∑ j ∈ range N, (F (prodShift^[j] (omegaPoint, g)) -
        app (prodShift^[j] (omegaPoint, g)))| ≤ (N : ℝ) * (ε / 3) :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hpt _).trans (by simp))
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hNpr.le)).trans_eq
      (inv_mul_cancel_left₀ hNpr.ne' _)
  have hint_d : |∫ p, app p ∂prodMu - ∫ p, F p ∂prodMu| ≤ ε / 3 := by
    have _ : IsProbabilityMeasure prodMu := by unfold prodMu; infer_instance
    calc |∫ p, app p ∂prodMu - ∫ p, F p ∂prodMu|
        = |∫ p, (app p - F p) ∂prodMu| := by
          rw [integral_sub (happ_cont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
            (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      _ ≤ ∫ p, |app p - F p| ∂prodMu := abs_integral_le_integral_abs
      _ ≤ ∫ _p, (ε / 3) ∂prodMu := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const _) (ae_of_all _ fun p => by
            dsimp only; rw [abs_sub_comm]; exact hpt p)
      _ = ε / 3 := by simp
  set d1 := birkhoffAverage ℝ prodShift (fun p => F p) N (omegaPoint, g) -
    birkhoffAverage ℝ prodShift app N (omegaPoint, g)
  set d2 := birkhoffAverage ℝ prodShift app N (omegaPoint, g) - ∫ p, app p ∂prodMu
  set d3 := ∫ p, app p ∂prodMu - ∫ p, F p ∂prodMu
  rw [show birkhoffAverage ℝ prodShift (fun p => F p) N (omegaPoint, g) - ∫ p, F p ∂prodMu =
    (d1 + d2) + d3 by ring]
  linarith [abs_add_le (d1 + d2) d3, abs_add_le d1 d2, hba_d, h1, hint_d]

/-- Continuum-cardinality minimal product theorem: on `Subshift x TriadicOdometer`, `prodShift` is
continuous and minimal, `prodMu` is a `prodShift`-invariant Borel probability measure, and
`genericPoints prodShift prodMu = genericPoints shiftMap mu x^s univ` is `F_sigma`, not `G_delta`,
uncountable of exact continuum cardinality (admitting injections both from and into `Nat -> Bool`),
and `prodMu`-null (so `prodMu` is non-ergodic). -/
theorem product_minimal_continuum_fsigma_not_gdelta :
    Continuous prodShift ∧
    IsMinimalSystem prodShift ∧
    IsInvariantProb prodShift prodMu ∧
    genericPoints prodShift prodMu = genericPoints shiftMap mu ×ˢ Set.univ ∧
    IsFSigma (genericPoints prodShift prodMu) ∧
    ¬ IsGδ (genericPoints prodShift prodMu) ∧
    ¬ (genericPoints prodShift prodMu).Countable ∧
    Function.Injective cantorToTriadic ∧
    Nonempty ((ℕ → Bool) ↪ ↑(genericPoints prodShift prodMu)) ∧
    Nonempty (↑(genericPoints prodShift prodMu) ↪ (ℕ → Bool)) ∧
    prodMu (genericPoints prodShift prodMu) = 0 ∧
    ¬ Ergodic prodShift prodMu := by
  let _ : MetricSpace Subshift := @Subtype.metricSpace _ subshiftSet PiNat.metricSpace
  let _ : MetricSpace TriadicOdometer := @Subtype.metricSpace _ triadicSet PiNat.metricSpace
  have _ : CompactSpace Subshift := subshift_compactSpace
  have _ : CompactSpace TriadicOdometer := triadic_compactSpace
  have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
  have _ : BorelSpace TriadicOdometer := Subtype.borelSpace triadicSet
  have hmu := convexMix_invariant_and_oneObs.2.2.1
  have hhaar := haarTriadic_spec.1
  have _ : IsProbabilityMeasure mu := hmu.1
  have _ : IsProbabilityMeasure haarTriadic := hhaar.1
  have hcont : Continuous prodShift := shiftMap_continuous.prodMap triadicSucc_continuous
  have hprob : IsProbabilityMeasure prodMu := by unfold prodMu; infer_instance
  have _ : IsProbabilityMeasure prodMu := hprob
  have hinv : prodMu.map prodShift = prodMu := by
    unfold prodMu prodShift
    rw [← Measure.map_prod_map mu haarTriadic shiftMap_continuous.measurable
      triadicSucc_continuous.measurable, hmu.2, hhaar.2]
  have hgen : genericPoints prodShift prodMu = genericPoints shiftMap mu ×ˢ Set.univ := by
    ext ⟨x, g⟩; simp only [mem_prod, Set.mem_univ, and_true]
    constructor
    · intro h f
      let fp : C(Subshift × TriadicOdometer, ℝ) := f.comp ⟨Prod.fst, continuous_fst⟩
      have hi : ∫ p, fp p ∂prodMu = ∫ y, f y ∂mu := by
        have hfst : prodMu.map Prod.fst = mu := by
          unfold prodMu; exact Measure.fst_prod
        rw [← hfst, integral_map continuous_fst.measurable.aemeasurable
          f.continuous.aestronglyMeasurable]; rfl
      have hb : ∀ N, birkhoffAverage ℝ prodShift (fun p => fp p) N (x, g) =
          birkhoffAverage ℝ shiftMap (fun y => f y) N x := fun N => by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
        congr 1; exact sum_congr rfl fun j _ => by rw [prodShift_iterate]; rfl
      simpa [hi, hb] using h fp
    · intro hx
      rw [genericPoints_mu_exact.1] at hx
      obtain ⟨r, s, hrs⟩ := hx
      have hsurj_it : ∀ k : ℕ, Function.Surjective (triadicSucc^[k]) := by
        intro k; induction k with
        | zero => exact Function.surjective_id
        | succ t ih => simpa [Function.iterate_succ] using ih.comp triadicSucc_surjective
      obtain ⟨g0, hg0⟩ := hsurj_it s (triadicSucc^[r] g)
      have heq : prodShift^[r] (x, g) = prodShift^[s] (omegaPoint, g0) := by
        rw [prodShift_iterate, prodShift_iterate, hrs, hg0]
      exact (genericPoints_iterate_iff prodShift prodMu r (x, g)).mp
        (heq ▸ (genericPoints_iterate_iff prodShift prodMu s (omegaPoint, g0)).mpr
          (omegaPoint_prod_generic g0))
  obtain ⟨F, hFcl, hFun⟩ := genericPoints_mu_fsigma_not_gdelta.1
  have hF : IsFSigma (genericPoints prodShift prodMu) :=
    ⟨fun n => F n ×ˢ Set.univ, fun n => (hFcl n).prod isClosed_univ, by
      rw [hgen, hFun]; ext ⟨x, g⟩; simp⟩
  have hnull : prodMu (genericPoints prodShift prodMu) = 0 := by
    rw [hgen]; unfold prodMu
    rw [Measure.prod_prod, genericPoints_mu_fsigma_not_gdelta.2.2.2.2.1 mu hmu, zero_mul]
  have hne : (genericPoints prodShift prodMu).Nonempty :=
    ⟨(omegaPoint, triadicZero), omegaPoint_prod_generic triadicZero⟩
  have hnotG : ¬ IsGδ (genericPoints prodShift prodMu) := fun hG => by
    rcases (genericPoints_isGDelta_iff hcont prodShift_isMinimal prodMu).mp hG with he | hu
    · exact hne.ne_empty he
    · rw [hu, measure_univ] at hnull; exact one_ne_zero hnull
  have hnotErg : ¬ Ergodic prodShift prodMu := fun herg => by
    have h1 := (ergodic_ae_mem_genericPoints hcont prodMu herg).2
    rw [hnull] at h1; exact zero_ne_one h1
  have hcinj : Function.Injective cantorToTriadic := fun b1 b2 h => by
    have hall : ∀ k : ℕ, ∀ i < k, b1 i = b2 i := by
      intro k; induction k with
      | zero => intro i hi; omega
      | succ s ih =>
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · exact ih i hlt
        · rw [heq]
          have hv : ((cantorToTriadic b1).1 (s + 1)).1 = ((cantorToTriadic b2).1 (s + 1)).1 :=
            by rw [h]
          simp only [cantorToTriadic, sum_range_succ] at hv
          have hpre : ∑ j ∈ range s, (Bool.rec 0 1 (b1 j) : ℕ) * 3 ^ j =
              ∑ j ∈ range s, (Bool.rec 0 1 (b2 j) : ℕ) * 3 ^ j :=
            sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj)]
          rw [hpre] at hv
          have hdig : (Bool.rec 0 1 (b1 s) : ℕ) = Bool.rec 0 1 (b2 s) :=
            Nat.eq_of_mul_eq_mul_right (triadicPow_pos s) (Nat.add_left_cancel hv)
          cases hs1 : b1 s <;> cases hs2 : b2 s <;> simp [hs1, hs2] at hdig ⊢
    exact funext fun k => hall (k + 1) k (Nat.lt_succ_self k)
  let embIn : (ℕ → Bool) ↪ ↑(genericPoints prodShift prodMu) :=
    ⟨fun b => ⟨(omegaPoint, cantorToTriadic b), omegaPoint_prod_generic (cantorToTriadic b)⟩,
      fun b1 b2 h => hcinj (congrArg (fun z => z.1.2) h)⟩
  have hunc : ¬ (genericPoints prodShift prodMu).Countable := fun hcnt => by
    have _ : Countable ↑(genericPoints prodShift prodMu) := hcnt.to_subtype
    have _ : Countable (ℕ → Bool) := embIn.injective.countable
    obtain ⟨enum, hsurj⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hsurj (fun k => !(enum k k))
    have := congrFun hn n
    cases enum n n <;> simp at this
  let enc : ↑(genericPoints prodShift prodMu) → (ℕ → Bool) := fun z n =>
    if n % 2 = 0 then z.1.1.1 (n / 2)
    else if (n / 2) % 2 = 0 then Nat.beq ((z.1.2.1 (n / 4 + 1)).1 / 3 ^ (n / 4)) 1
    else Nat.beq ((z.1.2.1 (n / 4 + 1)).1 / 3 ^ (n / 4)) 2
  have henc : Function.Injective enc := fun z1 z2 h => by
    apply Subtype.ext; apply Prod.ext
    · refine Subtype.ext (funext fun k => ?_)
      have hk := congrFun h (2 * k)
      simpa [enc, Nat.mul_div_right k (by omega : 0 < 2)] using hk
    · refine Subtype.ext (funext fun m => Fin.ext ?_)
      induction m with
      | zero =>
        have h1 := (z1.1.2.1 0).2; have h2 := (z2.1.2.1 0).2; omega
      | succ k ih =>
        have h1 := congrFun h (4 * k + 1)
        have h2 := congrFun h (4 * k + 3)
        have ha1 : (4 * k + 1) % 2 = 1 ∧ ((4 * k + 1) / 2) % 2 = 0 ∧ (4 * k + 1) / 4 = k :=
          by omega
        have ha2 : (4 * k + 3) % 2 = 1 ∧ ((4 * k + 3) / 2) % 2 = 1 ∧ (4 * k + 3) / 4 = k :=
          by omega
        simp only [enc, ha1.1, ha1.2.1, ha1.2.2, ha2.1, ha2.2.1, ha2.2.2,
          one_ne_zero, ↓reduceIte] at h1 h2
        set d1 := (z1.1.2.1 (k + 1)).1 / 3 ^ k
        set d2 := (z2.1.2.1 (k + 1)).1 / 3 ^ k
        have hd1 : d1 < 3 := (Nat.div_lt_iff_lt_mul (triadicPow_pos k)).mpr
          (by rw [mul_comm, ← pow_succ]; exact (z1.1.2.1 (k + 1)).2)
        have hd2 : d2 < 3 := (Nat.div_lt_iff_lt_mul (triadicPow_pos k)).mpr
          (by rw [mul_comm, ← pow_succ]; exact (z2.1.2.1 (k + 1)).2)
        have hdeq : d1 = d2 := by
          have hb1 : d1 = 1 ↔ d2 = 1 := by
            have h0 : ((z1.1.2.1 ((4 * k + 1) / 4 + 1)).1 / 3 ^ k = 1) ↔
                ((z2.1.2.1 ((4 * k + 1) / 4 + 1)).1 / 3 ^ k = 1) := by
              simpa [Nat.beq_eq] using congrArg (· = true) h1
            rw [ha1.2.2] at h0; exact h0
          have hb2 : d1 = 2 ↔ d2 = 2 := by
            have h0 : ((z1.1.2.1 ((4 * k + 3) / 4 + 1)).1 / 3 ^ k = 2) ↔
                ((z2.1.2.1 ((4 * k + 3) / 4 + 1)).1 / 3 ^ k = 2) := by
              simpa [Nat.beq_eq] using congrArg (· = true) h2
            rw [ha2.2.2] at h0; exact h0
          generalize d1 = u at hd1 hb1 hb2 ⊢
          generalize d2 = v at hd2 hb1 hb2 ⊢
          omega
        have hr1 := (Nat.div_add_mod (z1.1.2.1 (k + 1)).1 (3 ^ k)).symm
        have hr2 := (Nat.div_add_mod (z2.1.2.1 (k + 1)).1 (3 ^ k)).symm
        rw [z1.1.2.2 k, ih] at hr1
        rw [z2.1.2.2 k] at hr2
        exact hr1.trans (by rw [show (z1.1.2.1 (k + 1)).1 / 3 ^ k = d2 from hdeq]; exact hr2.symm)
  exact ⟨hcont, prodShift_isMinimal, ⟨hprob, hinv⟩, hgen, hF, hnotG, hunc, hcinj,
    ⟨embIn⟩, ⟨⟨enc, henc⟩⟩, hnull, hnotErg⟩

/-- Continuum-cardinality strengthening of the main theorem: there exists a minimal compact metric
dynamical system `(X, T)` and a `T`-invariant Borel probability measure `mu` whose generic-point set
`genericPoints T mu` is `F_sigma`, not `G_delta`, uncountable, and of continuum cardinality. -/
theorem exists_minimal_uncountable_genericPoints_isFSigma_not_isGDelta :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X → X) (μ : Measure X),
        Continuous T ∧ IsMinimalSystem T ∧ IsProbabilityMeasure μ ∧ μ.map T = μ ∧
        IsFSigma (genericPoints T μ) ∧ ¬ IsGδ (genericPoints T μ) ∧
        ¬ (genericPoints T μ).Countable ∧
        Nonempty ((ℕ → Bool) ↪ ↑(genericPoints T μ)) ∧
        Nonempty (↑(genericPoints T μ) ↪ (ℕ → Bool)) := by
  let _ : MetricSpace Subshift := @Subtype.metricSpace _ subshiftSet PiNat.metricSpace
  let _ : MetricSpace TriadicOdometer := @Subtype.metricSpace _ triadicSet PiNat.metricSpace
  have _ : CompactSpace Subshift := subshift_compactSpace
  have _ : CompactSpace TriadicOdometer := triadic_compactSpace
  have _ : BorelSpace Subshift := Subtype.borelSpace subshiftSet
  have _ : BorelSpace TriadicOdometer := Subtype.borelSpace triadicSet
  obtain ⟨hcont, hmin, ⟨hprob, hinv⟩, _, hF, hnotG, hunc, _, hin, hout, _, _⟩ :=
    product_minimal_continuum_fsigma_not_gdelta
  exact ⟨Subshift × TriadicOdometer, inferInstance, inferInstance, inferInstance, inferInstance,
    prodShift, prodMu, hcont, hmin, hprob, hinv, hF, hnotG, hunc, hin, hout⟩

end TriadicProduct

end Mathoverflow481312

end
