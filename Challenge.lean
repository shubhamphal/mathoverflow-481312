module

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow481312

def IsMinimalSystem {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ A : Set X, IsClosed A → A.Nonempty → T '' A ⊆ A → A = Set.univ

def genericPoints {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : X → X)
    (μ : MeasureTheory.Measure X) : Set X :=
  {x | ∀ f : C(X, ℝ), Filter.Tendsto (fun N : ℕ => birkhoffAverage ℝ T (fun y => f y) N x)
    Filter.atTop (nhds (∫ y, f y ∂μ))}

def IsFSigma {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

def IsFSigmaDelta {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ G : ℕ → Set X, (∀ n, IsFSigma (G n)) ∧ s = ⋂ n, G n

def IsInvariantProb {X : Type*} [MeasurableSpace X] (T : X → X)
    (μ : MeasureTheory.Measure X) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ μ.map T = μ

section GeneralTheory

open scoped ENNReal

open Filter MeasureTheory Set Topology

theorem genericPoints_shift_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (T : X → X) (μ : Measure X) (x : X) :
    T x ∈ genericPoints T μ ↔ x ∈ genericPoints T μ := by
  sorry

theorem genericPoints_isFSigmaDelta {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    IsFSigmaDelta (genericPoints T μ) := by
  sorry

theorem genericPoints_isGDelta_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {T : X → X} (hT : Continuous T) (hmin : IsMinimalSystem T)
    (μ : Measure X) :
    IsGδ (genericPoints T μ) ↔ genericPoints T μ = ∅ ∨ genericPoints T μ = univ := by
  sorry

theorem genericPoints_low_borel_and_uniqueErgodicity {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    (hmin : IsMinimalSystem T) {μ : Measure X} (hμ : IsInvariantProb T μ) :
    (IsClosed (genericPoints T μ) ↔ genericPoints T μ = ∅ ∨ genericPoints T μ = univ) ∧
    (IsOpen (genericPoints T μ) ↔ genericPoints T μ = ∅ ∨ genericPoints T μ = univ) ∧
    (genericPoints T μ = univ ↔
      (Nonempty X → ∀ ν : Measure X, IsInvariantProb T ν → ν = μ)) := by
  sorry

theorem genericPoints_isFSigma_not_isGDelta_structure {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] {T : X → X} (hT : Continuous T) (hmin : IsMinimalSystem T)
    {μ : Measure X} (hF : IsFSigma (genericPoints T μ)) (hnotG : ¬ IsGδ (genericPoints T μ)) :
    (genericPoints T μ).Nonempty ∧ genericPoints T μ ≠ univ ∧
    Dense (genericPoints T μ) ∧ interior (genericPoints T μ) = ∅ ∧
    (IsGδ (genericPoints T μ)ᶜ ∧ Dense (genericPoints T μ)ᶜ) ∧
    ∀ U : Set X, IsOpen U → U.Nonempty → ¬ IsGδ (U ∩ genericPoints T μ) := by
  sorry

theorem ergodic_ae_mem_genericPoints {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) (μ : Measure X)
    [IsProbabilityMeasure μ] (herg : Ergodic T μ) :
    (∀ᵐ x ∂μ, x ∈ genericPoints T μ) ∧ μ (genericPoints T μ) = 1 := by
  sorry

end GeneralTheory

inductive BlockTag : Type
  | A : BlockTag
  | B : BlockTag
  | C : BlockTag
  | D : BlockTag

def multParam (k : ℕ) : ℕ := 4 ^ (k + 2)

def blockLen : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 * multParam k * blockLen k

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

def blockSym : ℕ → BlockTag → ℕ → Bool
  | 0, BlockTag.A, _ => false
  | 0, BlockTag.B, _ => true
  | 0, BlockTag.C, i => i % 2 == 1
  | 0, BlockTag.D, i => i % 2 == 0
  | k + 1, t, i => blockSym k (childTag t k (i / blockLen k)) (i % blockLen k)

def rawShift (x : ℕ → Bool) (n : ℕ) : Bool := x (n + 1)

def omegaStar (n : ℕ) : Bool := blockSym n BlockTag.C n

def branchSeqA (s n : ℕ) : Bool :=
  if n < s then blockSym s BlockTag.A (blockLen s - s + n) else omegaStar (n - s)

def branchSeqB (s n : ℕ) : Bool :=
  if n < s then blockSym s BlockTag.B (blockLen s - s + n) else omegaStar (n - s)

def subshiftSet : Set (ℕ → Bool) := closure (Set.range (fun n : ℕ => rawShift^[n] omegaStar))

abbrev Subshift : Type := {x : ℕ → Bool // x ∈ subshiftSet}

theorem rawShift_mem_subshiftSet {x : ℕ → Bool} (hx : x ∈ subshiftSet) :
    rawShift x ∈ subshiftSet := by
  sorry

def shiftMap (x : Subshift) : Subshift := ⟨rawShift x.1, rawShift_mem_subshiftSet x.2⟩

theorem shiftMap_continuous : Continuous shiftMap := by
  sorry

def omegaPoint : Subshift := ⟨omegaStar, subset_closure ⟨0, rfl⟩⟩

theorem subshift_compactSpace : CompactSpace Subshift := by
  sorry

section SubshiftCombinatorics

open Filter Finset Topology

theorem shiftMap_isMinimal : IsMinimalSystem shiftMap := by
  sorry

def onesIn (f : ℕ → Bool) (a len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if f (a + i) = true then 1 else 0

def blockOnes (k : ℕ) (t : BlockTag) : ℕ := onesIn (blockSym k t) 0 (blockLen k)

noncomputable def alphaSeq (k : ℕ) : ℝ := (blockOnes k BlockTag.A : ℝ) / (blockLen k : ℝ)

end SubshiftCombinatorics

noncomputable def alphaInf : ℝ := Filter.limUnder Filter.atTop alphaSeq

noncomputable def empMeasureA (k : ℕ) : MeasureTheory.Measure Subshift :=
  (((blockLen k : ENNReal))⁻¹) •
    ∑ j ∈ Finset.range (blockLen k),
      MeasureTheory.Measure.dirac (shiftMap^[blockLen (k + 1) + j] omegaPoint)

noncomputable def empMeasureB (k : ℕ) : MeasureTheory.Measure Subshift :=
  (((blockLen k : ENNReal))⁻¹) •
    ∑ j ∈ Finset.range (blockLen k),
      MeasureTheory.Measure.dirac (shiftMap^[blockLen (k + 1) + blockLen k + j] omegaPoint)

theorem empMeasureA_isProb (k : ℕ) : MeasureTheory.IsProbabilityMeasure (empMeasureA k) := by
  sorry

theorem empMeasureB_isProb (k : ℕ) : MeasureTheory.IsProbabilityMeasure (empMeasureB k) := by
  sorry

noncomputable def muA : MeasureTheory.Measure Subshift :=
  (@Filter.limUnder (MeasureTheory.ProbabilityMeasure Subshift)
    MeasureTheory.ProbabilityMeasure.instTopologicalSpace
    ℕ ⟨⟨empMeasureA 0, empMeasureA_isProb 0⟩⟩ Filter.atTop
    (fun k : ℕ => ⟨empMeasureA k, empMeasureA_isProb k⟩)).toMeasure

noncomputable def muB : MeasureTheory.Measure Subshift :=
  (@Filter.limUnder (MeasureTheory.ProbabilityMeasure Subshift)
    MeasureTheory.ProbabilityMeasure.instTopologicalSpace
    ℕ ⟨⟨empMeasureB 0, empMeasureB_isProb 0⟩⟩ Filter.atTop
    (fun k : ℕ => ⟨empMeasureB k, empMeasureB_isProb k⟩)).toMeasure

noncomputable def convexMix (t : ℝ) : MeasureTheory.Measure Subshift :=
  ENNReal.ofReal (1 - t) • muA + ENNReal.ofReal t • muB

noncomputable def mu : MeasureTheory.Measure Subshift := convexMix (1 / 2)

def oneObs : C(Subshift, ℝ) :=
  ⟨fun x => if x.1 0 = true then 1 else 0,
    Continuous.comp (g := fun b : Bool => if b = true then (1 : ℝ) else 0)
      continuous_bot ((continuous_apply 0).comp continuous_subtype_val)⟩

section MeasureProperties

open scoped ENNReal

open Filter Finset MeasureTheory Topology

theorem alphaInf_properties :
    Tendsto alphaSeq atTop (𝓝 alphaInf) ∧
    Tendsto (fun k : ℕ => ∏ j ∈ range k, (1 - 3 / (2 * (multParam j : ℝ))))
      atTop (𝓝 (1 - 2 * alphaInf)) ∧
    (3 / 64 : ℝ) < alphaInf ∧ alphaInf < 1 / 16 := by
  sorry

theorem convexMix_invariant_and_oneObs :
    IsInvariantProb shiftMap muA ∧ IsInvariantProb shiftMap muB ∧ IsInvariantProb shiftMap mu ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsInvariantProb shiftMap (convexMix t)) ∧
    ∫ y, oneObs y ∂muA = alphaInf ∧
    ∫ y, oneObs y ∂muB = 1 - alphaInf ∧
    ∫ y, oneObs y ∂mu = 1 / 2 ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∫ y, oneObs y ∂(convexMix t) = (1 - t) * alphaInf + t * (1 - alphaInf)) ∧
    muA ≠ muB := by
  sorry

theorem omegaPoint_mem_genericPoints_mu : omegaPoint ∈ genericPoints shiftMap mu := by
  sorry

end MeasureProperties

section GrandOrbitAndMain

open Filter Finset MeasureTheory Topology

theorem branchSeqA_mem_subshiftSet (s : ℕ) : branchSeqA s ∈ subshiftSet := by
  sorry

theorem branchSeqB_mem_subshiftSet (s : ℕ) : branchSeqB s ∈ subshiftSet := by
  sorry

end GrandOrbitAndMain

def branchPointA (s : ℕ) : Subshift := ⟨branchSeqA s, branchSeqA_mem_subshiftSet s⟩

def branchPointB (s : ℕ) : Subshift := ⟨branchSeqB s, branchSeqB_mem_subshiftSet s⟩

def grandOrbit {X : Type*} (T : X → X) (z : X) : Set X :=
  {x : X | ∃ s r : ℕ, T^[s] x = T^[r] z}

section GrandOrbitProof

open Filter Finset MeasureTheory Set Topology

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
  sorry

theorem genericPoints_mu_fsigma_not_gdelta :
    IsFSigma (genericPoints shiftMap mu) ∧
    ¬ IsGδ (genericPoints shiftMap mu) ∧
    (genericPoints shiftMap mu).Countable ∧
    (genericPoints shiftMap mu).Infinite ∧
    (∀ ν : Measure Subshift, IsInvariantProb shiftMap ν → ν (genericPoints shiftMap mu) = 0) ∧
    ¬ Ergodic shiftMap mu := by
  sorry

theorem exists_minimal_genericPoints_isFSigma_not_isGDelta :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X → X) (μ : Measure X),
        Continuous T ∧ IsMinimalSystem T ∧ IsProbabilityMeasure μ ∧ μ.map T = μ ∧
        IsFSigma (genericPoints T μ) ∧ ¬ IsGδ (genericPoints T μ) := by
  sorry

end GrandOrbitProof

section ChoquetAndSpectrum

open scoped ENNReal

open Filter Finset MeasureTheory Set Topology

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
  sorry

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
  sorry

end ChoquetAndSpectrum

def twoSidedSet : Set (ℤ → Bool) :=
  {y : ℤ → Bool | ∀ k : ℤ, (fun n : ℕ => y (k + (n : ℤ))) ∈ subshiftSet}

abbrev TwoSidedSubshift : Type := ↑twoSidedSet

theorem twoSidedShift_mem {y : ℤ → Bool} (hy : y ∈ twoSidedSet) :
    (fun k : ℤ => y (k + 1)) ∈ twoSidedSet := by
  sorry

theorem twoSidedUnshift_mem {y : ℤ → Bool} (hy : y ∈ twoSidedSet) :
    (fun k : ℤ => y (k - 1)) ∈ twoSidedSet := by
  sorry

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

theorem projPlus_mem (y : TwoSidedSubshift) : (fun n : ℕ => y.1 (n : ℤ)) ∈ subshiftSet := by
  sorry

def projPlus (y : TwoSidedSubshift) : Subshift := ⟨fun n => y.1 (n : ℤ), projPlus_mem y⟩

def biOrbit (y : TwoSidedSubshift) (k : ℤ) : TwoSidedSubshift :=
  if 0 ≤ k then (twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[k.toNat] y
  else (twoSidedShift.symm : TwoSidedSubshift → TwoSidedSubshift)^[(-k).toNat] y

def biSeqA (z : ℤ) : Bool :=
  if 0 ≤ z then omegaStar z.toNat else branchSeqA (-z).toNat 0

def biSeqB (z : ℤ) : Bool :=
  if 0 ≤ z then omegaStar z.toNat else branchSeqB (-z).toNat 0

theorem biSeqA_mem_twoSidedSet : biSeqA ∈ twoSidedSet := by
  sorry

theorem biSeqB_mem_twoSidedSet : biSeqB ∈ twoSidedSet := by
  sorry

def biOmegaA : TwoSidedSubshift := ⟨biSeqA, biSeqA_mem_twoSidedSet⟩

def biOmegaB : TwoSidedSubshift := ⟨biSeqB, biSeqB_mem_twoSidedSet⟩

noncomputable def empTwoSided (k : ℕ) : MeasureTheory.Measure TwoSidedSubshift :=
  ((2 * blockLen k : ℕ) : ENNReal)⁻¹ •
    ∑ j ∈ Finset.range (2 * blockLen k),
      MeasureTheory.Measure.dirac
        ((twoSidedShift : TwoSidedSubshift → TwoSidedSubshift)^[blockLen (k + 1) + j] biOmegaA)

theorem empTwoSided_isProb (k : ℕ) : MeasureTheory.IsProbabilityMeasure (empTwoSided k) := by
  sorry

noncomputable def muTwoSided : MeasureTheory.Measure TwoSidedSubshift :=
  (@Filter.limUnder (MeasureTheory.ProbabilityMeasure TwoSidedSubshift)
    MeasureTheory.ProbabilityMeasure.instTopologicalSpace
    ℕ ⟨⟨empTwoSided 0, empTwoSided_isProb 0⟩⟩ Filter.atTop
    (fun k : ℕ => ⟨empTwoSided k, empTwoSided_isProb k⟩)).toMeasure

section TwoSidedSystem

open scoped ENNReal

open Filter Finset MeasureTheory Set Topology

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
  sorry

theorem exists_minimal_homeomorph_genericPoints_isFSigma_not_isGDelta :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X ≃ₜ X) (μ : Measure X),
        IsMinimalSystem (T : X → X) ∧ IsProbabilityMeasure μ ∧ μ.map (T : X → X) = μ ∧
        IsFSigma (genericPoints (T : X → X) μ) ∧ ¬ IsGδ (genericPoints (T : X → X) μ) ∧
        (genericPoints (T : X → X) μ).Countable ∧ (genericPoints (T : X → X) μ).Infinite := by
  sorry

end TwoSidedSystem

def triadicSet : Set (∀ m : ℕ, Fin (3 ^ m)) :=
  {g | ∀ m : ℕ, (g (m + 1)).1 % 3 ^ m = (g m).1}

abbrev TriadicOdometer : Type := ↑triadicSet

theorem triadicPow_pos (m : ℕ) : 0 < 3 ^ m := by
  sorry

theorem triadicZero_mem :
    (fun m : ℕ => (⟨0, triadicPow_pos m⟩ : Fin (3 ^ m))) ∈ triadicSet := by
  sorry

def triadicZero : TriadicOdometer :=
  ⟨fun m => ⟨0, triadicPow_pos m⟩, triadicZero_mem⟩

theorem triadicSucc_mem (g : TriadicOdometer) :
    (fun m : ℕ =>
      (⟨((g.1 m).1 + 1) % 3 ^ m, Nat.mod_lt _ (triadicPow_pos m)⟩ : Fin (3 ^ m))) ∈
      triadicSet := by
  sorry

def triadicSucc (g : TriadicOdometer) : TriadicOdometer :=
  ⟨fun m => ⟨((g.1 m).1 + 1) % 3 ^ m, Nat.mod_lt _ (triadicPow_pos m)⟩, triadicSucc_mem g⟩

theorem cantorToTriadic_lt (b : ℕ → Bool) (m : ℕ) :
    ∑ i ∈ Finset.range m, Bool.rec 0 1 (b i) * 3 ^ i < 3 ^ m := by
  sorry

theorem cantorToTriadic_mem (b : ℕ → Bool) :
    (fun m : ℕ => (⟨∑ i ∈ Finset.range m, Bool.rec 0 1 (b i) * 3 ^ i,
      cantorToTriadic_lt b m⟩ : Fin (3 ^ m))) ∈ triadicSet := by
  sorry

def cantorToTriadic (b : ℕ → Bool) : TriadicOdometer :=
  ⟨fun m => ⟨∑ i ∈ Finset.range m, Bool.rec 0 1 (b i) * 3 ^ i, cantorToTriadic_lt b m⟩,
    cantorToTriadic_mem b⟩

noncomputable def empTriadic (m : ℕ) : MeasureTheory.Measure TriadicOdometer :=
  ((3 ^ m : ℕ) : ENNReal)⁻¹ •
    ∑ j ∈ Finset.range (3 ^ m), MeasureTheory.Measure.dirac (triadicSucc^[j] triadicZero)

theorem empTriadic_isProb (m : ℕ) : MeasureTheory.IsProbabilityMeasure (empTriadic m) := by
  sorry

noncomputable def haarTriadic : MeasureTheory.Measure TriadicOdometer :=
  (@Filter.limUnder (MeasureTheory.ProbabilityMeasure TriadicOdometer)
    MeasureTheory.ProbabilityMeasure.instTopologicalSpace
    ℕ ⟨⟨empTriadic 0, empTriadic_isProb 0⟩⟩ Filter.atTop
    (fun m : ℕ => ⟨empTriadic m, empTriadic_isProb m⟩)).toMeasure

def prodShift : Subshift × TriadicOdometer → Subshift × TriadicOdometer :=
  Prod.map shiftMap triadicSucc

noncomputable def prodMu : MeasureTheory.Measure (Subshift × TriadicOdometer) :=
  mu.prod haarTriadic

section TriadicProduct

open scoped ENNReal

open Filter Finset MeasureTheory Set Topology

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
  sorry

theorem exists_minimal_uncountable_genericPoints_isFSigma_not_isGDelta :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X → X) (μ : Measure X),
        Continuous T ∧ IsMinimalSystem T ∧ IsProbabilityMeasure μ ∧ μ.map T = μ ∧
        IsFSigma (genericPoints T μ) ∧ ¬ IsGδ (genericPoints T μ) ∧
        ¬ (genericPoints T μ).Countable ∧
        Nonempty ((ℕ → Bool) ↪ ↑(genericPoints T μ)) ∧
        Nonempty (↑(genericPoints T μ) ↪ (ℕ → Bool)) := by
  sorry

end TriadicProduct

end Mathoverflow481312

end
