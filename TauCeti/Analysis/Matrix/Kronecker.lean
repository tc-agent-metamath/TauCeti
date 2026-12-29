/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Log
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# The functional calculus of Kronecker products

For square matrices `A` over `𝕜 = ℝ` or `ℂ` (any `RCLike` field), the maps `A ↦ A ⊗ₖ 1` and
`B ↦ 1 ⊗ₖ B` are continuous unital ⋆-algebra homomorphisms, so they commute with the continuous
functional calculus: `cfc f (A ⊗ₖ 1) = cfc f A ⊗ₖ 1` and `cfc f (1 ⊗ₖ B) = 1 ⊗ₖ cfc f B`. The two
factors `A ⊗ₖ 1` and `1 ⊗ₖ B` of `A ⊗ₖ B` commute, so for positive definite `A` and `B` the
logarithm of their Kronecker product splits as a sum,
`log (A ⊗ₖ B) = log A ⊗ₖ 1 + 1 ⊗ₖ log B`.

When the index `m × n` labels a basis of the tensor product of two finite quantum systems, this is
the additivity of the logarithm of a product state, which underlies the subadditivity of the von
Neumann entropy (`TauCeti/Analysis/Matrix/Entropy.lean`).

## Main results

* `Matrix.cfc_kronecker_one`, `Matrix.cfc_one_kronecker`: the functional calculus commutes with
  tensoring by the identity on either side;
* `Matrix.PosDef.cfc_log_kronecker`: `log (A ⊗ₖ B) = log A ⊗ₖ 1 + 1 ⊗ₖ log B` for positive
  definite `A` and `B`;
* `Matrix.PosDef.cfc_rpow_kronecker`: `(A ⊗ₖ B) ^ p = A ^ p ⊗ₖ B ^ p` for positive definite `A`
  and `B`;
* `Matrix.IsHermitian.spectrum_kronecker_one`: tensoring a Hermitian matrix on the right with a
  nonempty identity preserves its real spectrum.
-/

public section

open scoped Kronecker ComplexOrder

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The functional calculus commutes with tensoring by the identity on the right. -/
@[simp]
theorem cfc_kronecker_one (f : ℝ → ℝ) (A : Matrix m m 𝕜) :
    cfc f (A ⊗ₖ (1 : Matrix n n 𝕜)) = cfc f A ⊗ₖ (1 : Matrix n n 𝕜) := by
  by_cases hA : IsSelfAdjoint A
  · simpa only [kroneckerOneStarAlgHom_apply] using
      (StarAlgHom.map_cfc (kroneckerOneStarAlgHom 𝕜 n) f A
        (A.finite_real_spectrum.continuousOn _) continuous_kroneckerOneStarAlgHom hA
        (hA.map _)).symm
  -- Off the self-adjoint matrices both sides are zero; for empty `n` there is only one matrix.
  rcases isEmpty_or_nonempty n with hn | ⟨⟨k⟩⟩
  · exact Subsingleton.elim _ _
  have hA' : ¬IsSelfAdjoint (A ⊗ₖ (1 : Matrix n n 𝕜)) := fun h ↦ hA <| by
    ext i j
    simpa [star_eq_conjTranspose, conjTranspose_kronecker] using congr_fun₂ h (i, k) (j, k)
  rw [cfc_apply_of_not_predicate A hA, cfc_apply_of_not_predicate _ hA', zero_kronecker]

/-- The functional calculus commutes with tensoring by the identity on the left. -/
@[simp]
theorem cfc_one_kronecker (f : ℝ → ℝ) (B : Matrix n n 𝕜) :
    cfc f ((1 : Matrix m m 𝕜) ⊗ₖ B) = (1 : Matrix m m 𝕜) ⊗ₖ cfc f B := by
  by_cases hB : IsSelfAdjoint B
  · simpa only [oneKroneckerStarAlgHom_apply] using
      (StarAlgHom.map_cfc (oneKroneckerStarAlgHom 𝕜 (m := m) n) f B
        (B.finite_real_spectrum.continuousOn _) continuous_oneKroneckerStarAlgHom hB
        (hB.map _)).symm
  -- Off the self-adjoint matrices both sides are zero; for empty `m` there is only one matrix.
  rcases isEmpty_or_nonempty m with hm | ⟨⟨k⟩⟩
  · exact Subsingleton.elim _ _
  have hB' : ¬IsSelfAdjoint ((1 : Matrix m m 𝕜) ⊗ₖ B) := fun h ↦ hB <| by
    ext i j
    simpa [star_eq_conjTranspose, conjTranspose_kronecker] using congr_fun₂ h (k, i) (k, j)
  rw [cfc_apply_of_not_predicate B hB, cfc_apply_of_not_predicate _ hB', kronecker_zero]

/-- The logarithm of the Kronecker product of two positive definite matrices is
`log A ⊗ₖ 1 + 1 ⊗ₖ log B`. -/
theorem PosDef.cfc_log_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    cfc Real.log (A ⊗ₖ B) =
      cfc Real.log A ⊗ₖ (1 : Matrix n n 𝕜) + (1 : Matrix m m 𝕜) ⊗ₖ cfc Real.log B := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (m × n) (m × n) 𝕜) := Matrix.l2OpNormedAlgebraReal
  rw [kronecker_eq_kronecker_one_mul_one_kronecker, ← cfc_kronecker_one, ← cfc_one_kronecker]
  exact CFC.log_mul_of_commute (commute_kronecker_one_one_kronecker A B)
    (isStrictlyPositive_iff_posDef.2 (hA.kronecker .one))
    (isStrictlyPositive_iff_posDef.2 (PosDef.one.kronecker hB))

/-- A real power of the Kronecker product of two positive definite matrices is the Kronecker
product of their real powers. -/
theorem PosDef.cfc_rpow_kronecker {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (p : ℝ) :
    cfc (fun x : ℝ ↦ x ^ p) (A ⊗ₖ B) =
      cfc (fun x : ℝ ↦ x ^ p) A ⊗ₖ cfc (fun x : ℝ ↦ x ^ p) B := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix (m × n) (m × n) 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hA' := isStrictlyPositive_iff_posDef.2 (hA.kronecker (PosDef.one (n := n)))
  have hB' := isStrictlyPositive_iff_posDef.2 ((PosDef.one (n := m)).kronecker hB)
  rw [← CFC.rpow_eq_cfc_real (isStrictlyPositive_iff_posDef.2 (hA.kronecker hB)).nonneg,
    kronecker_eq_kronecker_one_mul_one_kronecker,
    CFC.mul_rpow_of_commute (commute_kronecker_one_one_kronecker A B) p,
    CFC.rpow_eq_cfc_real hA'.nonneg, CFC.rpow_eq_cfc_real hB'.nonneg, cfc_kronecker_one,
    cfc_one_kronecker, ← mul_kronecker_mul, mul_one, one_mul]

/-- Tensoring a Hermitian matrix on the right with a nonempty identity preserves its real
spectrum. -/
theorem IsHermitian.spectrum_kronecker_one [Nonempty n] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) :
    spectrum ℝ (A ⊗ₖ (1 : Matrix n n 𝕜)) = spectrum ℝ A := by
  refine Set.Subset.antisymm ?_ ?_
  · have h := AlgHom.spectrum_apply_subset
      (kroneckerOneStarAlgHom (R := ℝ) (α := 𝕜) (m := m) n) A
    simpa only [kroneckerOneStarAlgHom_apply] using h
  intro μ hμ
  rw [hA.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨i, rfl⟩ := hμ
  let j₀ : n := Classical.arbitrary n
  let w : m × n → 𝕜 := fun p => if p.2 = j₀ then hA.eigenvectorBasis i p.1 else 0
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hA.eigenvectorBasis.toBasis.ne_zero i
    exact WithLp.ofLp_injective 2 (funext fun a => by simpa [w] using congrFun h0 (a, j₀))
  have hw_eig : (A ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ w = (hA.eigenvalues i : 𝕜) • w := by
    ext ⟨a, b⟩
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
      w, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
    · by_cases hb : b = j₀
      · subst hb
        simpa [mulVec, dotProduct, RCLike.real_smul_eq_coe_mul] using
          congrFun (hA.mulVec_eigenvectorBasis i) a
      · simp [hb]
    · intro k _ hk
      simp [hk]
  exact (hasEigenvalue_toLpLin_iff 2).1 <|
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by
          rw [toLpLin_toLp, hw_eig, WithLp.toLp_smul]),
        fun h0 => hw_ne (congrArg WithLp.ofLp h0)⟩

end Matrix
