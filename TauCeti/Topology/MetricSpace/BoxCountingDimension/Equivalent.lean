/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
public import TauCeti.Topology.MetricSpace.CoveringNumbers
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Data.ENNReal.Inv
import TauCeti.Topology.Algebra.Order.Field

/-!
# Equivalent and logarithmic characterizations of box-counting dimensions

The upper and lower box-counting dimensions of a subset `A` of a pseudo-emetric space are
unchanged when Mathlib's internal covering number `Metric.coveringNumber` is replaced by:

* the external covering number `Metric.externalCoveringNumber`,
* the packing number `Metric.packingNumber`,
* the diameter covering number `TauCeti.diamCoverNumber`, or
* in `ι → ℝ` with finite `ι`, the grid cube count `TauCeti.gridCubeCount`.

They are also unchanged when the radius `ε` is restricted to a geometric sequence `c * ρ ^ k`
with `c > 0` and `0 < ρ < 1`. For a totally bounded set `A`, `upperBoxDim A` is the upper limit
and `lowerBoxDim A` is the lower limit of `log N(ε, A) / log ε⁻¹` (in `ℝ≥0∞`, via `ENNReal.ofReal`)
along continuous radii `ε → 0⁺` or geometric sequences `c * ρ ^ k`, for both covering numbers and
grid cube counts. Empty sets require no separate hypothesis because `Real.log 0 = 0`.

## Main results

* `TauCeti.upperBoxDim_eq_iInf_of_eventually_le_mul` and
  `TauCeti.lowerBoxDim_eq_iInf_of_eventually_le_mul`: invariance under two-sided bounds with
  finite multiplicative constants and rescaled radii.
* `TauCeti.upperBoxDim_eq_iInf_externalCoveringNumber`,
  `TauCeti.lowerBoxDim_eq_iInf_externalCoveringNumber`,
  `TauCeti.upperBoxDim_eq_iInf_packingNumber`, `TauCeti.lowerBoxDim_eq_iInf_packingNumber`,
  `TauCeti.upperBoxDim_eq_iInf_diamCoverNumber`, `TauCeti.lowerBoxDim_eq_iInf_diamCoverNumber`,
  `TauCeti.upperBoxDim_eq_iInf_gridCubeCount`, and `TauCeti.lowerBoxDim_eq_iInf_gridCubeCount`:
  equivalence of the four alternative counting schemes.
* `TauCeti.upperBoxDim_eq_iInf_geometric`, `TauCeti.lowerBoxDim_eq_iInf_geometric`,
  `TauCeti.upperBoxDim_eq_iInf_gridCubeCount_geometric`, and
  `TauCeti.lowerBoxDim_eq_iInf_gridCubeCount_geometric`: restriction to geometric sequences
  `c * ρ ^ k`.
* `TauCeti.upperBoxDim_eq_limsup_log_of_eq_iInf` and
  `TauCeti.lowerBoxDim_eq_liminf_log_of_eq_iInf`: general logarithmic `limsup`/`liminf` formulas,
  specialized to `coveringNumber` and `gridCubeCount` along continuous and geometric scales.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Sections 1.1 and 1.3 and inequalities (2.6.1) and (2.6.2).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section Invariance

variable {X : Type*} [PseudoEMetricSpace X] {A : Set X}

/-- If `N ε ≤ C * coveringNumber (a * ε) A` and `coveringNumber ε A ≤ C' * N (a' * ε)` near `0⁺`
with positive scale factors and finite constants, then `upperBoxDim A` equals the infimum of the
exponents `d` with `N ε ≤ ε⁻¹ ^ d` eventually as `ε → 0⁺`. -/
theorem upperBoxDim_eq_iInf_of_eventually_le_mul {N : ℝ≥0 → ℕ∞} {a a' : ℝ≥0}
    (ha : 0 < a) (ha' : 0 < a') {C C' : ℝ≥0∞} (hC : C ≠ ∞) (hC' : C' ≠ ∞)
    (h₁ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (N ε : ℝ≥0∞) ≤ C * (coveringNumber (a * ε) A : ℝ≥0∞))
    (h₂ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ C' * (N (a' * ε) : ℝ≥0∞)) :
    upperBoxDim A = ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (N ε : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun d hd ↦ upperBoxDim_le_of_eventually_le_mul
      (C := C' * (a' : ℝ≥0∞)⁻¹ ^ (d : ℝ))
      (ENNReal.mul_ne_top hC' (ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 ha'.ne')))) ?_
    filter_upwards [h₂, (tendsto_const_mul_nhdsGT_zero ha').eventually hd] with ε hε hN
    calc (coveringNumber ε A : ℝ≥0∞) ≤ C' * (N (a' * ε) : ℝ≥0∞) := hε
      _ ≤ C' * ((a' * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by gcongr
      _ = C' * (a' : ℝ≥0∞)⁻¹ ^ (d : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
          rw [ENNReal.coe_mul, ENNReal.mul_inv (.inr ENNReal.coe_ne_top) (.inl ENNReal.coe_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg, mul_assoc]
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
    have hconst : C * (a : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) ≠ ∞ :=
      ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg d₀.coe_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 ha.ne')))
    refine iInf₂_le_of_le d ?_ le_rfl
    filter_upwards [h₁,
      (tendsto_const_mul_nhdsGT_zero ha).eventually
        (eventually_coveringNumber_le_of_upperBoxDim_lt hAd₀),
      ENNReal.eventually_mul_inv_rpow_le hconst
        (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd₀d))] with ε hε hcov habs
    calc (N ε : ℝ≥0∞) ≤ C * (coveringNumber (a * ε) A : ℝ≥0∞) := hε
      _ ≤ C * ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by gcongr
      _ = C * (a : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by
          rw [ENNReal.coe_mul, ENNReal.mul_inv (.inr ENNReal.coe_ne_top) (.inl ENNReal.coe_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ d₀.coe_nonneg, mul_assoc]
      _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := habs

/-- If `N ε ≤ C * coveringNumber (a * ε) A` and `coveringNumber ε A ≤ C' * N (a' * ε)` near `0⁺`
with positive scale factors and finite constants, then `lowerBoxDim A` equals the infimum of the
exponents `d` with `N ε ≤ ε⁻¹ ^ d` frequently as `ε → 0⁺`. -/
theorem lowerBoxDim_eq_iInf_of_eventually_le_mul {N : ℝ≥0 → ℕ∞} {a a' : ℝ≥0}
    (ha : 0 < a) (ha' : 0 < a') {C C' : ℝ≥0∞} (hC : C ≠ ∞) (hC' : C' ≠ ∞)
    (h₁ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (N ε : ℝ≥0∞) ≤ C * (coveringNumber (a * ε) A : ℝ≥0∞))
    (h₂ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, (coveringNumber ε A : ℝ≥0∞) ≤ C' * (N (a' * ε) : ℝ≥0∞)) :
    lowerBoxDim A = ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (N ε : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun d hd ↦ ENNReal.le_of_forall_nnreal_gt fun d' hd' ↦ ?_
    have hconst : C' * (a' : ℝ≥0∞)⁻¹ ^ (d : ℝ) ≠ ∞ :=
      ENNReal.mul_ne_top hC' (ENNReal.rpow_ne_top_of_nonneg d.coe_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 ha'.ne')))
    have hfreq : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0, (N (a' * ε) : ℝ≥0∞) ≤ ((a' * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) :=
      (tendsto_const_mul_nhdsGT_zero (inv_pos.2 ha')).frequently
        (p := fun δ : ℝ≥0 ↦ (N (a' * δ) : ℝ≥0∞) ≤ ((a' * δ : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ))
        (by simpa [mul_inv_cancel_left₀ ha'.ne'] using hd)
    refine lowerBoxDim_le_of_frequently (hfreq.mp ?_)
    filter_upwards [h₂, ENNReal.eventually_mul_inv_rpow_le hconst
      (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd'))] with ε hε habs hN
    calc (coveringNumber ε A : ℝ≥0∞) ≤ C' * (N (a' * ε) : ℝ≥0∞) := hε
      _ ≤ C' * ((a' * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by gcongr
      _ = C' * (a' : ℝ≥0∞)⁻¹ ^ (d : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
          rw [ENNReal.coe_mul, ENNReal.mul_inv (.inr ENNReal.coe_ne_top) (.inl ENNReal.coe_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg, mul_assoc]
      _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d' : ℝ) := habs
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
    have hconst : C * (a : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) ≠ ∞ :=
      ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg d₀.coe_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 ha.ne')))
    have hfreq : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
        (coveringNumber (a * ε) A : ℝ≥0∞) ≤ ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) :=
      (tendsto_const_mul_nhdsGT_zero (inv_pos.2 ha)).frequently
        (p := fun δ : ℝ≥0 ↦
          (coveringNumber (a * δ) A : ℝ≥0∞) ≤ ((a * δ : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ))
        (by simpa [mul_inv_cancel_left₀ ha.ne'] using
          frequently_coveringNumber_le_of_lowerBoxDim_lt hAd₀)
    refine iInf₂_le_of_le d (hfreq.mp ?_) le_rfl
    filter_upwards [h₁, ENNReal.eventually_mul_inv_rpow_le hconst
      (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd₀d))] with ε hε habs hcov
    calc (N ε : ℝ≥0∞) ≤ C * (coveringNumber (a * ε) A : ℝ≥0∞) := hε
      _ ≤ C * ((a * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by gcongr
      _ = C * (a : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) * (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := by
          rw [ENNReal.coe_mul, ENNReal.mul_inv (.inr ENNReal.coe_ne_top) (.inl ENNReal.coe_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ d₀.coe_nonneg, mul_assoc]
      _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := habs

/-- The upper box-counting dimension is unchanged when `coveringNumber` is replaced by
`externalCoveringNumber`. -/
theorem upperBoxDim_eq_iInf_externalCoveringNumber (A : Set X) :
    upperBoxDim A = ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (externalCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  upperBoxDim_eq_iInf_of_eventually_le_mul zero_lt_one (inv_pos.2 (two_pos (α := ℝ≥0)))
    ENNReal.one_ne_top ENNReal.one_ne_top
    (Eventually.of_forall fun ε ↦ by
      simpa using ENat.toENNReal_le.2 (externalCoveringNumber_le_coveringNumber ε A))
    (Eventually.of_forall fun ε ↦ by
      simpa [mul_inv_cancel_left₀ (two_ne_zero (α := ℝ≥0))] using
        ENat.toENNReal_le.2 (coveringNumber_two_mul_le_externalCoveringNumber (2⁻¹ * ε) A))

/-- The lower box-counting dimension is unchanged when `coveringNumber` is replaced by
`externalCoveringNumber`. -/
theorem lowerBoxDim_eq_iInf_externalCoveringNumber (A : Set X) :
    lowerBoxDim A = ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (externalCoveringNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  lowerBoxDim_eq_iInf_of_eventually_le_mul zero_lt_one (inv_pos.2 (two_pos (α := ℝ≥0)))
    ENNReal.one_ne_top ENNReal.one_ne_top
    (Eventually.of_forall fun ε ↦ by
      simpa using ENat.toENNReal_le.2 (externalCoveringNumber_le_coveringNumber ε A))
    (Eventually.of_forall fun ε ↦ by
      simpa [mul_inv_cancel_left₀ (two_ne_zero (α := ℝ≥0))] using
        ENat.toENNReal_le.2 (coveringNumber_two_mul_le_externalCoveringNumber (2⁻¹ * ε) A))

/-- The upper box-counting dimension is unchanged when `coveringNumber` is replaced by
`packingNumber`. -/
theorem upperBoxDim_eq_iInf_packingNumber (A : Set X) :
    upperBoxDim A = ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (packingNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  upperBoxDim_eq_iInf_of_eventually_le_mul (inv_pos.2 (two_pos (α := ℝ≥0))) zero_lt_one
    ENNReal.one_ne_top ENNReal.one_ne_top
    (Eventually.of_forall fun ε ↦ by
      simpa [mul_inv_cancel_left₀ (two_ne_zero (α := ℝ≥0))] using ENat.toENNReal_le.2
        ((packingNumber_two_mul_le_externalCoveringNumber (2⁻¹ * ε) A).trans
          (externalCoveringNumber_le_coveringNumber _ A)))
    (Eventually.of_forall fun ε ↦ by
      simpa using ENat.toENNReal_le.2 (coveringNumber_le_packingNumber ε A))

/-- The lower box-counting dimension is unchanged when `coveringNumber` is replaced by
`packingNumber`. -/
theorem lowerBoxDim_eq_iInf_packingNumber (A : Set X) :
    lowerBoxDim A = ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (packingNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  lowerBoxDim_eq_iInf_of_eventually_le_mul (inv_pos.2 (two_pos (α := ℝ≥0))) zero_lt_one
    ENNReal.one_ne_top ENNReal.one_ne_top
    (Eventually.of_forall fun ε ↦ by
      simpa [mul_inv_cancel_left₀ (two_ne_zero (α := ℝ≥0))] using ENat.toENNReal_le.2
        ((packingNumber_two_mul_le_externalCoveringNumber (2⁻¹ * ε) A).trans
          (externalCoveringNumber_le_coveringNumber _ A)))
    (Eventually.of_forall fun ε ↦ by
      simpa using ENat.toENNReal_le.2 (coveringNumber_le_packingNumber ε A))

/-- The upper box-counting dimension is unchanged when `coveringNumber` is replaced by
`diamCoverNumber` (covering by sets of extended diameter at most `ε`). -/
theorem upperBoxDim_eq_iInf_diamCoverNumber (A : Set X) :
    upperBoxDim A = ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (diamCoverNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  upperBoxDim_eq_iInf_of_eventually_le_mul (inv_pos.2 (two_pos (α := ℝ≥0))) zero_lt_one
    ENNReal.one_ne_top ENNReal.one_ne_top
    (Eventually.of_forall fun ε ↦ by
      simpa [mul_inv_cancel_left₀ (two_ne_zero (α := ℝ≥0))] using ENat.toENNReal_le.2
        ((diamCoverNumber_two_mul_le_externalCoveringNumber (2⁻¹ * ε) A).trans
          (externalCoveringNumber_le_coveringNumber _ A)))
    (Eventually.of_forall fun ε ↦ by
      simpa using ENat.toENNReal_le.2 (coveringNumber_le_diamCoverNumber ε A))

/-- The lower box-counting dimension is unchanged when `coveringNumber` is replaced by
`diamCoverNumber` (covering by sets of extended diameter at most `ε`). -/
theorem lowerBoxDim_eq_iInf_diamCoverNumber (A : Set X) :
    lowerBoxDim A = ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (diamCoverNumber ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  lowerBoxDim_eq_iInf_of_eventually_le_mul (inv_pos.2 (two_pos (α := ℝ≥0))) zero_lt_one
    ENNReal.one_ne_top ENNReal.one_ne_top
    (Eventually.of_forall fun ε ↦ by
      simpa [mul_inv_cancel_left₀ (two_ne_zero (α := ℝ≥0))] using ENat.toENNReal_le.2
        ((diamCoverNumber_two_mul_le_externalCoveringNumber (2⁻¹ * ε) A).trans
          (externalCoveringNumber_le_coveringNumber _ A)))
    (Eventually.of_forall fun ε ↦ by
      simpa using ENat.toENNReal_le.2 (coveringNumber_le_diamCoverNumber ε A))

/-- In `ι → ℝ` with finite `ι`, the upper box-counting dimension is unchanged when
`coveringNumber` is replaced by `gridCubeCount`. -/
theorem upperBoxDim_eq_iInf_gridCubeCount {ι : Type*} [Fintype ι] (A : Set (ι → ℝ)) :
    upperBoxDim A = ⨅ (d : ℝ≥0) (_ : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (gridCubeCount ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  upperBoxDim_eq_iInf_of_eventually_le_mul zero_lt_one zero_lt_one
    (C := (3 : ℝ≥0∞) ^ Fintype.card ι) (by finiteness) ENNReal.one_ne_top
    (Eventually.of_forall fun ε ↦ by
      simpa [ENat.toENNReal_mul] using
        ENat.toENNReal_le.2 (gridCubeCount_le_three_pow_mul_coveringNumber ε A))
    (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ by
      simpa using ENat.toENNReal_le.2 (coveringNumber_le_gridCubeCount hε A))

/-- In `ι → ℝ` with finite `ι`, the lower box-counting dimension is unchanged when
`coveringNumber` is replaced by `gridCubeCount`. -/
theorem lowerBoxDim_eq_iInf_gridCubeCount {ι : Type*} [Fintype ι] (A : Set (ι → ℝ)) :
    lowerBoxDim A = ⨅ (d : ℝ≥0) (_ : ∃ᶠ ε : ℝ≥0 in 𝓝[>] 0,
      (gridCubeCount ε A : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) :=
  lowerBoxDim_eq_iInf_of_eventually_le_mul zero_lt_one zero_lt_one
    (C := (3 : ℝ≥0∞) ^ Fintype.card ι) (by finiteness) ENNReal.one_ne_top
    (Eventually.of_forall fun ε ↦ by
      simpa [ENat.toENNReal_mul] using
        ENat.toENNReal_le.2 (gridCubeCount_le_three_pow_mul_coveringNumber ε A))
    (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ by
      simpa using ENat.toENNReal_le.2 (coveringNumber_le_gridCubeCount hε A))

end Invariance

section Geometric

variable {X : Type*} [PseudoEMetricSpace X] {A : Set X}

/-- The upper box-counting dimension is unchanged when the radius `ε` is restricted to a geometric
sequence `c * ρ ^ k` with `c > 0` and `0 < ρ < 1`. -/
theorem upperBoxDim_eq_iInf_geometric {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (A : Set X) :
    upperBoxDim A = ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
      (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) ≤
        ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  have hseq : Tendsto (fun k : ℕ ↦ c * ρ ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁))
      (Eventually.of_forall fun k ↦ mul_pos hc (pow_pos hρ₀ k))
  refine le_antisymm
    (le_iInf₂ fun d hd ↦ upperBoxDim_le_of_eventually_geometric_le_mul hc hρ₀ hρ₁
      ENNReal.one_ne_top (by simpa using hd)) ?_
  rw [upperBoxDim_def]
  exact le_iInf₂ fun d hd ↦ iInf₂_le d (hseq.eventually hd)

/-- The lower box-counting dimension is unchanged when the radius `ε` is restricted to a geometric
sequence `c * ρ ^ k` with `c > 0` and `0 < ρ < 1`. -/
theorem lowerBoxDim_eq_iInf_geometric {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (A : Set X) :
    lowerBoxDim A = ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
      (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) ≤
        ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  have hseq : Tendsto (fun k : ℕ ↦ c * ρ ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁))
      (Eventually.of_forall fun k ↦ mul_pos hc (pow_pos hρ₀ k))
  refine le_antisymm (le_iInf₂ fun d hd ↦ lowerBoxDim_le_of_frequently (hseq.frequently hd)) ?_
  refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
  obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
  have hconst : (ρ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg d₀.coe_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hρ₀.ne'))
  have habs := (hseq.eventually (ENNReal.eventually_mul_inv_rpow_le hconst
    (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hd₀d))))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 habs
  refine iInf₂_le_of_le d (frequently_atTop.2 fun K ↦ ?_) le_rfl
  set M := max K K₀
  have hmem := (frequently_coveringNumber_le_of_lowerBoxDim_lt hAd₀).and_eventually
    (Ioo_mem_nhdsGT (mul_pos hc (pow_pos hρ₀ M)))
  obtain ⟨ε, hεN, hε₀, hεlt⟩ := hmem.exists
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near_of_lt_one (x := ε / c) (div_pos hε₀ hc)
    ((div_lt_iff₀' hc).2 (hεlt.trans_le (mul_le_mul_right (pow_le_one₀ hρ₀.le hρ₁.le) c))).le
    hρ₀ hρ₁
  rw [lt_div_iff₀' hc] at hk₁; rw [div_le_iff₀' hc] at hk₂
  have hMk : M ≤ k := by
    have := (pow_lt_pow_iff_right_of_lt_one₀ hρ₀ hρ₁).1
      (lt_of_mul_lt_mul_left (hk₁.trans hεlt) hc.le)
    omega
  refine ⟨k, (le_max_left K K₀).trans hMk, ?_⟩
  have hinv : (ε : ℝ≥0∞)⁻¹ ≤ (ρ : ℝ≥0∞)⁻¹ * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (.inr ENNReal.coe_ne_top) (.inl ENNReal.coe_ne_top), ← ENNReal.coe_mul]
    refine ENNReal.inv_le_inv.2 (ENNReal.coe_le_coe.2 ?_)
    rw [pow_succ] at hk₁
    rw [mul_comm, mul_assoc]
    exact hk₁.le
  calc (coveringNumber (c * ρ ^ k) A : ℝ≥0∞)
      ≤ coveringNumber ε A := ENat.toENNReal_le.2 (coveringNumber_anti hk₂)
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) := hεN
    _ ≤ ((ρ : ℝ≥0∞)⁻¹ * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹) ^ (d₀ : ℝ) := by gcongr
    _ = (ρ : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₀ : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ d₀.coe_nonneg
    _ ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hK₀ k ((le_max_right K K₀).trans hMk)

/-- In `ι → ℝ` with finite `ι`, the upper box-counting dimension is unchanged when `gridCubeCount`
is evaluated along a geometric sequence `c * ρ ^ k` with `c > 0` and `0 < ρ < 1`. -/
theorem upperBoxDim_eq_iInf_gridCubeCount_geometric {ι : Type*} [Fintype ι] {c ρ : ℝ≥0}
    (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (A : Set (ι → ℝ)) :
    upperBoxDim A = ⨅ (d : ℝ≥0) (_ : ∀ᶠ k : ℕ in atTop,
      (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) ≤
        ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  have hseq : Tendsto (fun k : ℕ ↦ c * ρ ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁))
      (Eventually.of_forall fun k ↦ mul_pos hc (pow_pos hρ₀ k))
  rw [upperBoxDim_eq_iInf_geometric hc hρ₀ hρ₁ A]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun d hd ↦ iInf₂_le_of_le d (hd.mono fun k hk ↦ ?_) le_rfl
    exact (ENat.toENNReal_le.2 (coveringNumber_le_gridCubeCount
      (mul_pos hc (pow_pos hρ₀ k)) A)).trans hk
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
    simp only [iInf_lt_iff, exists_prop] at hAd₀
    obtain ⟨d₁, hd₁, hd₁d₀⟩ := hAd₀
    refine iInf₂_le_of_le d ?_ le_rfl
    filter_upwards [hd₁, hseq.eventually (ENNReal.eventually_mul_inv_rpow_le
      (c := (3 : ℝ≥0∞) ^ Fintype.card ι) (by finiteness)
      (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 (hd₁d₀.trans hd₀d))))] with k hk habs
    calc (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞)
        ≤ (3 : ℝ≥0∞) ^ Fintype.card ι * (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) := by
            simpa [ENat.toENNReal_mul] using
              ENat.toENNReal_le.2 (gridCubeCount_le_three_pow_mul_coveringNumber _ A)
      _ ≤ (3 : ℝ≥0∞) ^ Fintype.card ι * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) := by gcongr
      _ ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := habs

/-- In `ι → ℝ` with finite `ι`, the lower box-counting dimension is unchanged when `gridCubeCount`
is evaluated along a geometric sequence `c * ρ ^ k` with `c > 0` and `0 < ρ < 1`. -/
theorem lowerBoxDim_eq_iInf_gridCubeCount_geometric {ι : Type*} [Fintype ι] {c ρ : ℝ≥0}
    (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (A : Set (ι → ℝ)) :
    lowerBoxDim A = ⨅ (d : ℝ≥0) (_ : ∃ᶠ k : ℕ in atTop,
      (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞) ≤
        ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞) := by
  have hseq : Tendsto (fun k : ℕ ↦ c * ρ ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁))
      (Eventually.of_forall fun k ↦ mul_pos hc (pow_pos hρ₀ k))
  rw [lowerBoxDim_eq_iInf_geometric hc hρ₀ hρ₁ A]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun d hd ↦ iInf₂_le_of_le d (hd.mono fun k hk ↦ ?_) le_rfl
    exact (ENat.toENNReal_le.2 (coveringNumber_le_gridCubeCount
      (mul_pos hc (pow_pos hρ₀ k)) A)).trans hk
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    obtain ⟨d₀, hAd₀, hd₀d⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hd
    simp only [iInf_lt_iff, exists_prop] at hAd₀
    obtain ⟨d₁, hd₁, hd₁d₀⟩ := hAd₀
    refine iInf₂_le_of_le d (hd₁.mp ?_) le_rfl
    filter_upwards [hseq.eventually (ENNReal.eventually_mul_inv_rpow_le
      (c := (3 : ℝ≥0∞) ^ Fintype.card ι) (by finiteness)
      (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 (hd₁d₀.trans hd₀d))))] with k habs hk
    calc (gridCubeCount (c * ρ ^ k) A : ℝ≥0∞)
        ≤ (3 : ℝ≥0∞) ^ Fintype.card ι * (coveringNumber (c * ρ ^ k) A : ℝ≥0∞) := by
            simpa [ENat.toENNReal_mul] using
              ENat.toENNReal_le.2 (gridCubeCount_le_three_pow_mul_coveringNumber _ A)
      _ ≤ (3 : ℝ≥0∞) ^ Fintype.card ι * ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d₁ : ℝ) := by gcongr
      _ ≤ ((c * ρ ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := habs

end Geometric

section Logarithmic

variable {X : Type*} [PseudoEMetricSpace X] {A : Set X}

/-- If `upperBoxDim A` is the infimum of exponents `d` with `N x ≤ (r x)⁻¹ ^ d` eventually along
a filter `l`, where `0 < r x < 1` and `N x < ⊤` eventually, then `upperBoxDim A` is the upper
limit of `log (N x) / log (r x)⁻¹` in `ℝ≥0∞`. -/
theorem upperBoxDim_eq_limsup_log_of_eq_iInf {α : Type*} {l : Filter α} {N : α → ℕ∞}
    {r : α → ℝ≥0} (hr : ∀ᶠ x in l, 0 < r x ∧ r x < 1) (hN : ∀ᶠ x in l, N x ≠ ⊤)
    (h : upperBoxDim A = ⨅ (d : ℝ≥0) (_ : ∀ᶠ x in l,
      (N x : ℝ≥0∞) ≤ (r x : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) :
    upperBoxDim A = limsup (fun x ↦
      ENNReal.ofReal (Real.log ((N x).toNat : ℝ) / Real.log (r x : ℝ)⁻¹)) l := by
  have hiff {x : α} (hrx : 0 < r x ∧ r x < 1) (hNx : N x ≠ ⊤) (d : ℝ≥0) :
      (N x : ℝ≥0∞) ≤ (r x : ℝ≥0∞)⁻¹ ^ (d : ℝ) ↔
        ENNReal.ofReal (Real.log ((N x).toNat : ℝ) / Real.log (r x : ℝ)⁻¹) ≤ (d : ℝ≥0∞) := by
    have hlogpos : 0 < Real.log (r x : ℝ)⁻¹ :=
      Real.log_pos (one_lt_inv_iff₀.2 ⟨hrx.1, hrx.2⟩)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hNx
    have htoNat : (N x).toNat = n := by rw [← hn]; simp
    rw [htoNat, ← hn, ENat.toENNReal_coe]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal (p := r x),
      ← ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 hrx.1),
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 (NNReal.coe_pos.2 hrx.1)),
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (inv_nonneg.2 (NNReal.coe_nonneg _)) _),
      ← ENNReal.ofReal_coe_nnreal (p := d), ENNReal.ofReal_le_ofReal_iff d.coe_nonneg,
      div_le_iff₀ hlogpos, ← Real.log_rpow (inv_pos.2 (NNReal.coe_pos.2 hrx.1)),
      Real.log_le_log_iff hpos (Real.rpow_pos_of_pos (inv_pos.2 (NNReal.coe_pos.2 hrx.1)) _)]
  rw [h]
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    refine iInf₂_le_of_le d ?_ le_rfl
    filter_upwards [hr, hN, eventually_lt_of_limsup_lt hd] with x hrx hNx hx
    exact (hiff hrx hNx d).2 hx.le
  · refine le_iInf₂ fun d hd ↦ limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hr, hN, hd] with x hrx hNx hx
    exact (hiff hrx hNx d).1 hx

/-- If `lowerBoxDim A` is the infimum of exponents `d` with `N x ≤ (r x)⁻¹ ^ d` frequently along
a filter `l`, where `0 < r x < 1` and `N x < ⊤` eventually, then `lowerBoxDim A` is the lower
limit of `log (N x) / log (r x)⁻¹` in `ℝ≥0∞`. -/
theorem lowerBoxDim_eq_liminf_log_of_eq_iInf {α : Type*} {l : Filter α} {N : α → ℕ∞}
    {r : α → ℝ≥0} (hr : ∀ᶠ x in l, 0 < r x ∧ r x < 1) (hN : ∀ᶠ x in l, N x ≠ ⊤)
    (h : lowerBoxDim A = ⨅ (d : ℝ≥0) (_ : ∃ᶠ x in l,
      (N x : ℝ≥0∞) ≤ (r x : ℝ≥0∞)⁻¹ ^ (d : ℝ)), (d : ℝ≥0∞)) :
    lowerBoxDim A = liminf (fun x ↦
      ENNReal.ofReal (Real.log ((N x).toNat : ℝ) / Real.log (r x : ℝ)⁻¹)) l := by
  have hiff {x : α} (hrx : 0 < r x ∧ r x < 1) (hNx : N x ≠ ⊤) (d : ℝ≥0) :
      (N x : ℝ≥0∞) ≤ (r x : ℝ≥0∞)⁻¹ ^ (d : ℝ) ↔
        ENNReal.ofReal (Real.log ((N x).toNat : ℝ) / Real.log (r x : ℝ)⁻¹) ≤ (d : ℝ≥0∞) := by
    have hlogpos : 0 < Real.log (r x : ℝ)⁻¹ :=
      Real.log_pos (one_lt_inv_iff₀.2 ⟨hrx.1, hrx.2⟩)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hNx
    have htoNat : (N x).toNat = n := by rw [← hn]; simp
    rw [htoNat, ← hn, ENat.toENNReal_coe]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal (p := r x),
      ← ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 hrx.1),
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 (NNReal.coe_pos.2 hrx.1)),
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (inv_nonneg.2 (NNReal.coe_nonneg _)) _),
      ← ENNReal.ofReal_coe_nnreal (p := d), ENNReal.ofReal_le_ofReal_iff d.coe_nonneg,
      div_le_iff₀ hlogpos, ← Real.log_rpow (inv_pos.2 (NNReal.coe_pos.2 hrx.1)),
      Real.log_le_log_iff hpos (Real.rpow_pos_of_pos (inv_pos.2 (NNReal.coe_pos.2 hrx.1)) _)]
  rw [h]
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_nnreal_gt fun d hd ↦ ?_
    refine iInf₂_le_of_le d ?_ le_rfl
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hd
    exact (hfreq.and_eventually (hr.and hN)).mono fun x ⟨hx, hrx, hNx⟩ ↦ (hiff hrx hNx d).2 hx.le
  · refine le_iInf₂ fun d hd ↦ liminf_le_of_frequently_le' ?_
    exact (hd.and_eventually (hr.and hN)).mono fun x ⟨hx, hrx, hNx⟩ ↦
      (hiff hrx hNx d).1 hx

/-- For a totally bounded set `A`, `upperBoxDim A` is the upper limit of
`log (coveringNumber ε A) / log ε⁻¹` as `ε → 0⁺`. -/
theorem upperBoxDim_eq_limsup_log (hA : TotallyBounded A) :
    upperBoxDim A = limsup (fun ε : ℝ≥0 ↦
      ENNReal.ofReal (Real.log ((coveringNumber ε A).toNat : ℝ) / Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) :=
  upperBoxDim_eq_limsup_log_of_eq_iInf (Ioo_mem_nhdsGT zero_lt_one)
    (Eventually.mono self_mem_nhdsWithin fun _ hε ↦ hA.coveringNumber_ne_top hε.ne')
    (upperBoxDim_def A)

/-- For a totally bounded set `A`, `lowerBoxDim A` is the lower limit of
`log (coveringNumber ε A) / log ε⁻¹` as `ε → 0⁺`. -/
theorem lowerBoxDim_eq_liminf_log (hA : TotallyBounded A) :
    lowerBoxDim A = liminf (fun ε : ℝ≥0 ↦
      ENNReal.ofReal (Real.log ((coveringNumber ε A).toNat : ℝ) / Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) :=
  lowerBoxDim_eq_liminf_log_of_eq_iInf (Ioo_mem_nhdsGT zero_lt_one)
    (Eventually.mono self_mem_nhdsWithin fun _ hε ↦ hA.coveringNumber_ne_top hε.ne')
    (lowerBoxDim_def A)

/-- For a totally bounded set `A`, `upperBoxDim A` is the upper limit of
`log (coveringNumber (c * ρ ^ k) A) / log (c * ρ ^ k)⁻¹` along any geometric sequence
`c * ρ ^ k` with `c > 0` and `0 < ρ < 1`. -/
theorem upperBoxDim_eq_limsup_log_geometric (hA : TotallyBounded A) {c ρ : ℝ≥0}
    (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    upperBoxDim A = limsup (fun k : ℕ ↦
      ENNReal.ofReal (Real.log ((coveringNumber (c * ρ ^ k) A).toNat : ℝ) /
        Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹)) atTop := by
  have hseq : Tendsto (fun k : ℕ ↦ c * ρ ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁))
      (Eventually.of_forall fun k ↦ mul_pos hc (pow_pos hρ₀ k))
  exact upperBoxDim_eq_limsup_log_of_eq_iInf (r := fun k : ℕ ↦ c * ρ ^ k)
    (hseq.eventually (Ioo_mem_nhdsGT zero_lt_one))
    (Eventually.of_forall fun k ↦ hA.coveringNumber_ne_top (mul_pos hc (pow_pos hρ₀ k)).ne')
    (upperBoxDim_eq_iInf_geometric hc hρ₀ hρ₁ A)

/-- For a totally bounded set `A`, `lowerBoxDim A` is the lower limit of
`log (coveringNumber (c * ρ ^ k) A) / log (c * ρ ^ k)⁻¹` along any geometric sequence
`c * ρ ^ k` with `c > 0` and `0 < ρ < 1`. -/
theorem lowerBoxDim_eq_liminf_log_geometric (hA : TotallyBounded A) {c ρ : ℝ≥0}
    (hc : 0 < c) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    lowerBoxDim A = liminf (fun k : ℕ ↦
      ENNReal.ofReal (Real.log ((coveringNumber (c * ρ ^ k) A).toNat : ℝ) /
        Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹)) atTop := by
  have hseq : Tendsto (fun k : ℕ ↦ c * ρ ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁))
      (Eventually.of_forall fun k ↦ mul_pos hc (pow_pos hρ₀ k))
  exact lowerBoxDim_eq_liminf_log_of_eq_iInf (r := fun k : ℕ ↦ c * ρ ^ k)
    (hseq.eventually (Ioo_mem_nhdsGT zero_lt_one))
    (Eventually.of_forall fun k ↦ hA.coveringNumber_ne_top (mul_pos hc (pow_pos hρ₀ k)).ne')
    (lowerBoxDim_eq_iInf_geometric hc hρ₀ hρ₁ A)

/-- In `ι → ℝ` with finite `ι`, for a totally bounded set `A`, `upperBoxDim A` is the upper limit
of `log (gridCubeCount ε A) / log ε⁻¹` as `ε → 0⁺`. -/
theorem upperBoxDim_eq_limsup_log_gridCubeCount {ι : Type*} [Fintype ι] {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) :
    upperBoxDim A = limsup (fun ε : ℝ≥0 ↦
      ENNReal.ofReal (Real.log ((gridCubeCount ε A).toNat : ℝ) / Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) :=
  upperBoxDim_eq_limsup_log_of_eq_iInf (Ioo_mem_nhdsGT zero_lt_one)
    (Eventually.of_forall fun ε ↦ hA.gridCubeCount_ne_top ε)
    (upperBoxDim_eq_iInf_gridCubeCount A)

/-- In `ι → ℝ` with finite `ι`, for a totally bounded set `A`, `lowerBoxDim A` is the lower limit
of `log (gridCubeCount ε A) / log ε⁻¹` as `ε → 0⁺`. -/
theorem lowerBoxDim_eq_liminf_log_gridCubeCount {ι : Type*} [Fintype ι] {A : Set (ι → ℝ)}
    (hA : TotallyBounded A) :
    lowerBoxDim A = liminf (fun ε : ℝ≥0 ↦
      ENNReal.ofReal (Real.log ((gridCubeCount ε A).toNat : ℝ) / Real.log (ε : ℝ)⁻¹)) (𝓝[>] 0) :=
  lowerBoxDim_eq_liminf_log_of_eq_iInf (Ioo_mem_nhdsGT zero_lt_one)
    (Eventually.of_forall fun ε ↦ hA.gridCubeCount_ne_top ε)
    (lowerBoxDim_eq_iInf_gridCubeCount A)

/-- In `ι → ℝ` with finite `ι`, for a totally bounded set `A`, `upperBoxDim A` is the upper limit
of `log (gridCubeCount (c * ρ ^ k) A) / log (c * ρ ^ k)⁻¹` along a geometric sequence. -/
theorem upperBoxDim_eq_limsup_log_gridCubeCount_geometric {ι : Type*} [Fintype ι]
    {A : Set (ι → ℝ)} (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    upperBoxDim A = limsup (fun k : ℕ ↦
      ENNReal.ofReal (Real.log ((gridCubeCount (c * ρ ^ k) A).toNat : ℝ) /
        Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹)) atTop := by
  have hseq : Tendsto (fun k : ℕ ↦ c * ρ ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁))
      (Eventually.of_forall fun k ↦ mul_pos hc (pow_pos hρ₀ k))
  exact upperBoxDim_eq_limsup_log_of_eq_iInf (r := fun k : ℕ ↦ c * ρ ^ k)
    (hseq.eventually (Ioo_mem_nhdsGT zero_lt_one))
    (Eventually.of_forall fun k ↦ hA.gridCubeCount_ne_top _)
    (upperBoxDim_eq_iInf_gridCubeCount_geometric hc hρ₀ hρ₁ A)

/-- In `ι → ℝ` with finite `ι`, for a totally bounded set `A`, `lowerBoxDim A` is the lower limit
of `log (gridCubeCount (c * ρ ^ k) A) / log (c * ρ ^ k)⁻¹` along a geometric sequence. -/
theorem lowerBoxDim_eq_liminf_log_gridCubeCount_geometric {ι : Type*} [Fintype ι]
    {A : Set (ι → ℝ)} (hA : TotallyBounded A) {c ρ : ℝ≥0} (hc : 0 < c) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    lowerBoxDim A = liminf (fun k : ℕ ↦
      ENNReal.ofReal (Real.log ((gridCubeCount (c * ρ ^ k) A).toNat : ℝ) /
        Real.log ((c * ρ ^ k : ℝ≥0) : ℝ)⁻¹)) atTop := by
  have hseq : Tendsto (fun k : ℕ ↦ c * ρ ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁))
      (Eventually.of_forall fun k ↦ mul_pos hc (pow_pos hρ₀ k))
  exact lowerBoxDim_eq_liminf_log_of_eq_iInf (r := fun k : ℕ ↦ c * ρ ^ k)
    (hseq.eventually (Ioo_mem_nhdsGT zero_lt_one))
    (Eventually.of_forall fun k ↦ hA.gridCubeCount_ne_top _)
    (lowerBoxDim_eq_iInf_gridCubeCount_geometric hc hρ₀ hρ₁ A)

end Logarithmic

end TauCeti
