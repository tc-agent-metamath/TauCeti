/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.Analysis.Matrix.Eigenvalues.EigenspaceProjection
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Algebra.Star.Projection.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Finset.NoncommProd

/-!
# Commuting positive semidefinite matrices and their common kernel projectors

Let `G : α → Matrix ι ι 𝕜` be a finite family of pairwise commuting positive semidefinite
matrices over an `RCLike` field (`ℝ` or `ℂ`). For each `a`, the spectral projection
`P a = cfc ({0}.indicator 1) (G a)` (equivalently `(hG a).isHermitian.eigenspaceProjection 0`) is
the orthogonal projection onto `ker (G a)`, and `Q a = 1 - P a` is its orthogonal complement.
When each term satisfies the unit-gap inequality `G a ≤ G a * G a` (equivalently, every nonzero
eigenvalue of `G a` is at least `1`), we have `Q a ≤ G a` even when `G a` is not idempotent.

This file develops the operator inequalities and spectral properties of such families:
* for any finite family of positive semidefinite matrices (commuting or not), the kernel of the
  sum `∑ a ∈ s, G a` is the intersection of the individual kernels, and
  `∑ a ∈ s, Q a ≤ ∑ a ∈ s, G a` when `G a ≤ G a * G a`;
* for pairwise commuting star projections `P a`, the product `P = s.noncommProd P hcomm` is again
  a star projection, decreases as `s` grows, and satisfies `1 - P ≤ ∑ a ∈ s, (1 - P a)`;
* for pairwise commuting positive semidefinite matrices `G a`, the product of the kernel
  projectors equals the kernel projector of the sum `∑ a ∈ s, G a`, so
  `1 - P ≤ ∑ a ∈ s, Q a ≤ ∑ a ∈ s, G a`;
* if moreover each `G a` satisfies `G a ≤ G a * G a`, then every eigenvalue of `∑ a ∈ s, G a`
  is either `0` or at least `1` (so `∑ a ∈ s, G a` again satisfies `H ≤ H * H`);
* if each `Q a` is a commuting star projection, every eigenvalue of `∑ a ∈ s, Q a` is a natural
  number at most `s.card`.

Finally, `Matrix.exists_posSemidef_le_mul_self_not_isIdempotentElem` exhibits a `2 × 2` positive
semidefinite matrix with `G ≤ G * G` that is not idempotent and has non-integral eigenvalue
`3 / 2`.

## References

* S. Bravyi, M. B. Hastings and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §2.1, (2.1)–(2.3),
  pp. 7–8.
-/

public section

open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Matrix

variable {𝕜 ι α : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

section SingleMatrix

variable {A B G Q : Matrix ι ι 𝕜} {μ ν : ℝ}

/-- An eigenspace projection of a Hermitian matrix commutes with every matrix commuting with it. -/
theorem IsHermitian.commute_eigenspaceProjection_left (hA : A.IsHermitian) (hAB : Commute A B)
    (μ : ℝ) : Commute (hA.eigenspaceProjection μ) B := by
  rw [hA.eigenspaceProjection_eq_cfc_indicator]
  exact hAB.cfc_real _

/-- Eigenspace projections of two commuting Hermitian matrices commute. -/
theorem IsHermitian.commute_eigenspaceProjection (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : Commute A B) (μ ν : ℝ) :
    Commute (hA.eigenspaceProjection μ) (hB.eigenspaceProjection ν) := by
  rw [hA.eigenspaceProjection_eq_cfc_indicator, hB.eigenspaceProjection_eq_cfc_indicator]
  exact (hAB.cfc_real _).symm.cfc_real _ |>.symm

/-- A vector is fixed by the zero-eigenspace projection of a Hermitian matrix iff it lies in the
kernel of the matrix. -/
@[simp]
theorem IsHermitian.eigenspaceProjection_zero_mulVec_eq_self_iff (hA : A.IsHermitian)
    {v : ι → 𝕜} : hA.eigenspaceProjection 0 *ᵥ v = v ↔ A *ᵥ v = 0 := by
  have h := hA.toEuclideanLin_eigenspaceProjection 0
  have hv : hA.eigenspaceProjection 0 *ᵥ v =
      WithLp.ofLp ((Module.End.eigenspace (toEuclideanLin A) (0 : 𝕜)).starProjection
        (WithLp.toLp 2 v)) := by
    have := congrArg (fun f : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι =>
        WithLp.ofLp (f (WithLp.toLp 2 v))) h
    simpa only [toLpLin_toLp, ContinuousLinearMap.coe_coe, RCLike.ofReal_zero] using this
  rw [hv]
  constructor
  · intro hfix
    have hmem : WithLp.toLp 2 v ∈ Module.End.eigenspace (toEuclideanLin A) (0 : 𝕜) := by
      rw [← Submodule.starProjection_eq_self_iff]
      exact WithLp.ofLp_injective 2 hfix
    rw [Module.End.mem_eigenspace_iff, zero_smul, toLpLin_toLp] at hmem
    exact congrArg WithLp.ofLp hmem
  · intro hAv
    have hmem : WithLp.toLp 2 v ∈ Module.End.eigenspace (toEuclideanLin A) (0 : 𝕜) := by
      rw [Module.End.mem_eigenspace_iff, zero_smul, toLpLin_toLp, hAv, WithLp.toLp_zero]
    exact congrArg WithLp.ofLp (Submodule.starProjection_eq_self_iff.2 hmem)

/-- The range of the zero-eigenspace projection of a Hermitian matrix equals its kernel. -/
theorem IsHermitian.mem_range_mulVecLin_eigenspaceProjection_zero_iff (hA : A.IsHermitian)
    {v : ι → 𝕜} : (∃ w, hA.eigenspaceProjection 0 *ᵥ w = v) ↔ A *ᵥ v = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [← hA.eigenspaceProjection_zero_mulVec_eq_self_iff, mulVec_mulVec,
      (hA.isStarProjection_eigenspaceProjection 0).isIdempotentElem.eq]
  · intro hv
    exact ⟨v, hA.eigenspaceProjection_zero_mulVec_eq_self_iff.2 hv⟩

/-- The range of `hA.eigenspaceProjection 0` as a submodule equals `ker A`. -/
@[simp]
theorem IsHermitian.range_mulVecLin_eigenspaceProjection_zero (hA : A.IsHermitian) :
    LinearMap.range (hA.eigenspaceProjection 0).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, mulVecLin_apply, LinearMap.mem_ker]
  exact hA.mem_range_mulVecLin_eigenspaceProjection_zero_iff

/-- The complementary projection `1 - P_0` has the same kernel as `A`. -/
theorem IsHermitian.ker_mulVecLin_one_sub_eigenspaceProjection_zero (hA : A.IsHermitian) :
    LinearMap.ker (1 - hA.eigenspaceProjection 0).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
  rw [eq_comm, hA.eigenspaceProjection_zero_mulVec_eq_self_iff]

/-- The zero-eigenspace projection of a Hermitian matrix is nonzero iff `0` lies in its real
spectrum. -/
theorem IsHermitian.eigenspaceProjection_zero_ne_zero_iff (hA : A.IsHermitian) :
    hA.eigenspaceProjection 0 ≠ 0 ↔ (0 : ℝ) ∈ spectrum ℝ A := by
  constructor
  · intro hne
    by_contra hnot
    exact hne (hA.eigenspaceProjection_eq_zero_of_notMem_spectrum hnot)
  · intro hmem hzero
    rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hfix : hA.eigenspaceProjection 0 *ᵥ ⇑(hA.eigenvectorBasis i) =
        ⇑(hA.eigenvectorBasis i) :=
      hA.eigenspaceProjection_zero_mulVec_eq_self_iff.2 (by
        rw [hA.mulVec_eigenvectorBasis, hi, zero_smul])
    rw [hzero, zero_mulVec] at hfix
    have hnorm := hA.eigenvectorBasis.orthonormal.1 i
    have hb0 : hA.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 hfix.symm
    rw [hb0, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- The kernel spectral projector of a star projection `Q` is `1 - Q`. -/
theorem _root_.IsStarProjection.cfc_indicator_zero (hQ : IsStarProjection Q) :
    cfc (Set.indicator {0} (1 : ℝ → ℝ)) Q = 1 - Q := by
  have hQsa : IsSelfAdjoint Q := hQ.isSelfAdjoint
  have hsub : cfc (fun x : ℝ => 1 - x) Q = 1 - Q := by
    have h1 := cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => x) Q continuousOn_const continuousOn_id
    rwa [cfc_const_one ℝ Q, cfc_id' ℝ Q hQsa] at h1
  rw [← hsub]
  refine cfc_congr fun x hx => ?_
  have h01 := hQ.isIdempotentElem.spectrum_subset ℝ hx
  rcases h01 with rfl | rfl <;> simp

/-- The zero-eigenspace projection of a star projection `Q` is `1 - Q`. -/
theorem _root_.IsStarProjection.eigenspaceProjection_zero (hQ : IsStarProjection Q) :
    hQ.isSelfAdjoint.isHermitian.eigenspaceProjection 0 = 1 - Q := by
  rw [IsHermitian.eigenspaceProjection_eq_cfc_indicator _ 0, hQ.cfc_indicator_zero]

/-- For a positive semidefinite matrix `G`, the operator inequality `G ≤ G * G` holds iff every
real eigenvalue of `G` is either `0` or at least `1`. -/
theorem PosSemidef.le_mul_self_iff_spectrum (hG : G.PosSemidef) :
    G ≤ G * G ↔ ∀ μ ∈ spectrum ℝ G, μ = 0 ∨ 1 ≤ μ := by
  have hGsa : IsSelfAdjoint G := hG.isHermitian.isSelfAdjoint
  have hcont : ContinuousOn (fun x : ℝ => x * x - x) (spectrum ℝ G) :=
    G.finite_real_spectrum.continuousOn _
  have hcfc : cfc (fun x : ℝ => x * x - x) G = G * G - G := by
    rw [cfc_sub _ _ G (G.finite_real_spectrum.continuousOn _)
      (G.finite_real_spectrum.continuousOn _),
      cfc_mul _ _ G (G.finite_real_spectrum.continuousOn _)
        (G.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ G hGsa]
  rw [Matrix.le_iff, ← nonneg_iff_posSemidef, ← hcfc, cfc_nonneg_iff _ G hcont hGsa]
  refine forall₂_congr fun μ hμ => ?_
  have hμ0 : 0 ≤ μ := spectrum_nonneg_of_nonneg hG.nonneg hμ
  constructor
  · intro h
    by_cases h0 : μ = 0
    · exact Or.inl h0
    · have hpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm h0)
      exact Or.inr (by nlinarith)
  · rintro (rfl | h1) <;> nlinarith

/-- If `G` is positive semidefinite and `G ≤ G * G`, then the orthogonal complement of its kernel
projector is bounded above by `G`: `1 - P_0(G) ≤ G`. -/
theorem PosSemidef.one_sub_cfc_indicator_zero_le (hG : G.PosSemidef) (hgap : G ≤ G * G) :
    1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) G ≤ G := by
  have hGsa : IsSelfAdjoint G := hG.isHermitian.isSelfAdjoint
  have hspec := hG.le_mul_self_iff_spectrum.1 hgap
  have hcfc : cfc (fun x : ℝ => x - (1 - Set.indicator {0} (1 : ℝ → ℝ) x)) G =
      G - (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) G) := by
    rw [cfc_sub _ _ G (G.finite_real_spectrum.continuousOn _)
      (G.finite_real_spectrum.continuousOn _),
      cfc_sub _ _ G (G.finite_real_spectrum.continuousOn _)
        (G.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ G hGsa, cfc_const_one ℝ G]
  rw [Matrix.le_iff, ← nonneg_iff_posSemidef, ← hcfc]
  refine cfc_nonneg fun x hx => ?_
  rcases hspec x hx with rfl | h1
  · simp
  · have hne : x ≠ 0 := by linarith
    simp [hne, h1]

/-- A matrix `G` equals the orthogonal complement of its kernel projector iff it is a star
projection. -/
theorem eq_one_sub_cfc_indicator_zero_iff (G : Matrix ι ι 𝕜) :
    G = 1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) G ↔ IsStarProjection G := by
  constructor
  · intro h
    rw [h]
    exact (TauCeti.isStarProjection_cfc_indicator G {0}).one_sub
  · intro hQ
    rw [hQ.cfc_indicator_zero, sub_sub_cancel]

end SingleMatrix

section SumPosSemidef

variable {s : Finset α} {G : α → Matrix ι ι 𝕜}

omit [DecidableEq ι] in
/-- A vector lies in the kernel of a sum of positive semidefinite matrices iff it lies in the
kernel of every summand. -/
theorem sum_mulVec_eq_zero_iff_of_posSemidef (hG : ∀ a ∈ s, (G a).PosSemidef)
    {v : ι → 𝕜} :
    (∑ a ∈ s, G a) *ᵥ v = 0 ↔ ∀ a ∈ s, G a *ᵥ v = 0 := by
  classical
  have hsum : (∑ a ∈ s, G a).PosSemidef := posSemidef_sum s hG
  rw [← hsum.dotProduct_mulVec_zero_iff]
  have hnonneg : ∀ a ∈ s, 0 ≤ RCLike.re (star v ⬝ᵥ G a *ᵥ v) := fun a ha =>
    (hG a ha).re_dotProduct_nonneg v
  have hre_iff : star v ⬝ᵥ (∑ a ∈ s, G a) *ᵥ v = 0 ↔
      RCLike.re (star v ⬝ᵥ (∑ a ∈ s, G a) *ᵥ v) = 0 := by
    have him := (RCLike.nonneg_iff.1 ((posSemidef_iff_dotProduct_mulVec.1 hsum).2 v)).2
    exact ⟨fun h => by simp [h], fun h => RCLike.ext (by simpa using h) (by simpa using him)⟩
  rw [hre_iff, sum_mulVec, dotProduct_sum, map_sum,
    Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine forall₂_congr fun a ha => ?_
  rw [← (hG a ha).dotProduct_mulVec_zero_iff]
  have him := (RCLike.nonneg_iff.1 ((posSemidef_iff_dotProduct_mulVec.1 (hG a ha)).2 v)).2
  exact ⟨fun h => RCLike.ext (by simpa using h) (by simpa using him), fun h => by simp [h]⟩

omit [DecidableEq ι] in
/-- The kernel of a sum of positive semidefinite matrices is the intersection of the kernels of
the summands. -/
theorem ker_mulVecLin_sum_of_posSemidef (hG : ∀ a ∈ s, (G a).PosSemidef) :
    LinearMap.ker (∑ a ∈ s, G a).mulVecLin = ⨅ a ∈ s, LinearMap.ker (G a).mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_iInf]
  exact sum_mulVec_eq_zero_iff_of_posSemidef hG

/-- If `G a` are positive semidefinite with `G a ≤ G a * G a`, then the sum of the complements of
their kernel projectors is bounded above by `∑ a ∈ s, G a`. -/
theorem sum_one_sub_cfc_indicator_zero_le_sum (hG : ∀ a ∈ s, (G a).PosSemidef)
    (hgap : ∀ a ∈ s, G a ≤ G a * G a) :
    ∑ a ∈ s, (1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G a)) ≤ ∑ a ∈ s, G a :=
  Finset.sum_le_sum fun a ha => (hG a ha).one_sub_cfc_indicator_zero_le (hgap a ha)

end SumPosSemidef

section Commuting

/-- A commuting product of matrices multiplies a common eigenvector by the product of their
eigenvalues. -/
private theorem toEuclideanLin_noncommProd_apply_eq_smul {s : Finset α}
    {T : α → Matrix ι ι 𝕜}
    (comm : (s : Set α).Pairwise fun a b => Commute (T a) (T b))
    {v : EuclideanSpace 𝕜 ι} {μ : α → 𝕜}
    (hv : ∀ a ∈ s, toEuclideanLin (T a) v = μ a • v) :
    toEuclideanLin (s.noncommProd T comm) v = (∏ a ∈ s, μ a) • v := by
  induction s using Finset.cons_induction_on with
  | empty =>
    simp [toLpLin_one]
  | cons a s ha ih =>
    have hc : (s : Set α).Pairwise fun x y => Commute (T x) (T y) := comm.mono (by simp)
    rw [Finset.noncommProd_cons, Finset.prod_cons, toLpLin_mul_same, LinearMap.comp_apply,
      ih hc (fun b hb => hv b (Finset.mem_cons_of_mem hb)), map_smul,
      hv a (Finset.mem_cons_self a s), smul_smul, mul_comm]

/-- In a simultaneous orthonormal eigenbasis of a commuting family of Hermitian matrices, every
real eigenvalue of their sum is the sum of the corresponding eigenvalues of the summands, each
lying in the real spectrum of its summand. -/
private theorem exists_spectrum_sum_eq_sum {s : Finset α} {G : α → Matrix ι ι 𝕜}
    (hG : ∀ a ∈ s, (G a).IsHermitian)
    (hcomm : (s : Set α).Pairwise fun a b => Commute (G a) (G b))
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (∑ a ∈ s, G a)) :
    ∃ d : s → ℝ, (∀ a : s, d a ∈ spectrum ℝ (G a)) ∧ μ = ∑ a : s, d a := by
  have hsumH : (∑ a ∈ s, G a).IsHermitian :=
    (isSelfAdjoint_sum s fun a ha => (hG a ha).isSelfAdjoint).isHermitian
  obtain ⟨e, d, hd⟩ :=
    IsHermitian.exists_orthonormalBasis_toEuclideanLin_apply_eq_smul_of_pairwise_commute
      (T := fun a : s => G a) (fun a => hG a a.property)
      (fun a b hab => hcomm a.property b.property (Subtype.coe_ne_coe.2 hab))
  have hd_mem (a : s) (i : ι) : d a i ∈ spectrum ℝ (G a) := by
    have heig : Module.End.HasEigenvalue (toEuclideanLin (G a)) (d a i : 𝕜) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (hd a i), e.toBasis.ne_zero i⟩
    exact (hasEigenvalue_toLpLin_iff 2).1 heig
  have hsum_apply (i : ι) :
      toEuclideanLin (∑ a ∈ s, G a) (e i) = ((∑ a : s, d a i : ℝ) : 𝕜) • e i := by
    rw [← Finset.sum_attach s G, map_sum, LinearMap.sum_apply]
    simp_rw [hd, ← Finset.sum_smul, ← RCLike.ofReal_sum]
    rw [Finset.univ_eq_attach]
  -- Pick an eigenvector of `∑ a ∈ s, G a` for `μ` and pair it against the basis `e`.
  rw [hsumH.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨j, rfl⟩ := hμ
  let v := hsumH.eigenvectorBasis j
  have hv0 : v ≠ 0 := hsumH.eigenvectorBasis.toBasis.ne_zero j
  obtain ⟨i, hi⟩ : ∃ i, ⟪e i, v⟫_𝕜 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (e.repr.injective (by ext i; simpa [OrthonormalBasis.repr_apply_apply] using hall i))
  have hsym := (isSymmetric_toEuclideanLin_iff.2 hsumH) (e i) v
  rw [hsum_apply i, hsumH.toEuclideanLin_eigenvectorBasis j, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal] at hsym
  have heq : ∑ a : s, d a i = hsumH.eigenvalues j :=
    RCLike.ofReal_injective (mul_right_cancel₀ hi hsym)
  exact ⟨fun a => d a i, fun a => hd_mem a i, heq.symm⟩

/-- For pairwise commuting star projections, `1 - ∏ P_a ≤ ∑ (1 - P_a)`. -/
theorem one_sub_noncommProd_le_sum_one_sub_of_isStarProjection {s : Finset α}
    {P : α → Matrix ι ι 𝕜} (hP : ∀ a ∈ s, IsStarProjection (P a))
    (hcomm : (s : Set α).Pairwise fun a b => Commute (P a) (P b)) :
    1 - s.noncommProd P hcomm ≤ ∑ a ∈ s, (1 - P a) := by
  induction s using Finset.cons_induction_on with
  | empty =>
    simp
  | cons a s ha ih =>
    have hs : ∀ b ∈ s, IsStarProjection (P b) := fun b hb => hP b (Finset.mem_cons_of_mem hb)
    have hc : (s : Set α).Pairwise fun x y => Commute (P x) (P y) := hcomm.mono (by simp)
    set R := s.noncommProd P hc
    have hPa : IsStarProjection (P a) := hP a (Finset.mem_cons_self a s)
    have hR : IsStarProjection R := IsStarProjection.noncommProd hs hc
    have hPaR : Commute (P a) R :=
      Finset.noncommProd_commute s P hc (P a) fun b hb =>
        hcomm.forall₂ (Finset.mem_cons_self a s) (Finset.mem_cons_of_mem hb)
    have hsub_comm : Commute (1 - P a) (1 - R) := (Commute.one_left _).sub_left
      ((Commute.one_right _).sub_right hPaR)
    have hsp : IsStarProjection ((1 - P a) * (1 - R)) :=
      ⟨hPa.one_sub.isIdempotentElem.mul_of_commute hsub_comm hR.one_sub.isIdempotentElem, by
        rw [IsSelfAdjoint, star_mul, hR.one_sub.isSelfAdjoint.star_eq,
          hPa.one_sub.isSelfAdjoint.star_eq, hsub_comm.eq]⟩
    have hid : 1 - P a * R = (1 - P a) + (1 - R) - (1 - P a) * (1 - R) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [Finset.noncommProd_cons, Finset.sum_cons, hid, Matrix.le_iff]
    have hdiff : ((1 - P a) + ∑ b ∈ s, (1 - P b)) -
        ((1 - P a) + (1 - R) - (1 - P a) * (1 - R)) =
        (∑ b ∈ s, (1 - P b) - (1 - R)) + (1 - P a) * (1 - R) := by abel
    rw [hdiff]
    have hsp_psd : ((1 - P a) * (1 - R)).PosSemidef := by
      have heq : (1 - P a) * (1 - R) = ((1 - P a) * (1 - R))ᴴ * ((1 - P a) * (1 - R)) := by
        rw [← star_eq_conjTranspose, hsp.isSelfAdjoint.star_eq, hsp.isIdempotentElem.eq]
      rw [heq]; exact posSemidef_conjTranspose_mul_self _
    exact (Matrix.le_iff.1 (ih hs hc)).add hsp_psd

/-- For pairwise commuting star projections, enlarging the index set can only decrease their
product in the Loewner order. -/
theorem noncommProd_le_noncommProd_of_subset_of_isStarProjection {s t : Finset α} (hst : s ⊆ t)
    {P : α → Matrix ι ι 𝕜} (hP : ∀ a ∈ t, IsStarProjection (P a))
    (hcomm : (t : Set α).Pairwise fun a b => Commute (P a) (P b)) :
    t.noncommProd P hcomm ≤ s.noncommProd P (hcomm.mono (Finset.coe_subset.mpr hst)) := by
  have hPt : IsStarProjection (t.noncommProd P hcomm) := IsStarProjection.noncommProd hP hcomm
  have hPs : IsStarProjection (s.noncommProd P (hcomm.mono (Finset.coe_subset.mpr hst))) :=
    IsStarProjection.noncommProd (fun a ha => hP a (hst ha)) _
  have habs : t.noncommProd P hcomm *
      s.noncommProd P (hcomm.mono (Finset.coe_subset.mpr hst)) = t.noncommProd P hcomm :=
    Finset.noncommProd_mul_noncommProd_of_subset_of_isIdempotentElem hst P hcomm
      fun a ha => (hP a (hst ha)).isIdempotentElem
  rw [Matrix.le_iff, ← nonneg_iff_posSemidef]
  exact (hPt.sub_of_mul_eq_left hPs habs).nonneg

/-- For nonnegative reals, a sum vanishes iff every summand vanishes, so the product of `{0}`
indicators equals the `{0}` indicator of the sum. -/
private theorem prod_indicator_zero_eq_indicator_zero_sum {s : Finset α} {d : α → ℝ}
    (hd : ∀ a ∈ s, 0 ≤ d a) :
    ∏ a ∈ s, ((Set.indicator {0} (1 : ℝ → ℝ) (d a) : ℝ) : 𝕜) =
      ((Set.indicator {0} (1 : ℝ → ℝ) (∑ a ∈ s, d a) : ℝ) : 𝕜) := by
  by_cases hall : ∀ a ∈ s, d a = 0
  · have hsum0 : ∑ a ∈ s, d a = 0 := Finset.sum_eq_zero hall
    rw [hsum0, Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, RCLike.ofReal_one]
    exact Finset.prod_eq_one fun a ha => by
      rw [hall a ha, Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, RCLike.ofReal_one]
  · push Not at hall
    obtain ⟨a, ha, hne⟩ := hall
    have hsum_ne : ∑ b ∈ s, d b ≠ 0 :=
      fun h0 => hne ((Finset.sum_eq_zero_iff_of_nonneg hd).1 h0 a ha)
    rw [Set.indicator_of_notMem (by simp [hsum_ne]), RCLike.ofReal_zero]
    exact Finset.prod_eq_zero ha (by simp [hne])

/-- For a finite family of pairwise commuting positive semidefinite matrices, the product of their
kernel projectors equals the kernel projector of their sum. -/
theorem noncommProd_cfc_indicator_zero_eq_cfc_sum {s : Finset α} {G : α → Matrix ι ι 𝕜}
    (hG : ∀ a ∈ s, (G a).PosSemidef)
    (hcomm : (s : Set α).Pairwise fun a b => Commute (G a) (G b)) :
    s.noncommProd (fun a => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G a))
      (fun _ ha _ hb hab => (Commute.cfc_real (hcomm ha hb hab) _).symm.cfc_real _ |>.symm) =
      cfc (Set.indicator {0} (1 : ℝ → ℝ)) (∑ a ∈ s, G a) := by
  obtain ⟨e, d, hd⟩ :=
    IsHermitian.exists_orthonormalBasis_toEuclideanLin_apply_eq_smul_of_pairwise_commute
      (T := fun a : s => G a) (fun a => (hG a a.property).isHermitian)
      (fun a b hab => hcomm a.property b.property (Subtype.coe_ne_coe.2 hab))
  have hsumH : (∑ a ∈ s, G a).IsHermitian :=
    (isSelfAdjoint_sum s fun a ha => (hG a ha).isHermitian.isSelfAdjoint).isHermitian
  have hcomm_proj : (s : Set α).Pairwise fun a b =>
      Commute (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G a))
        (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G b)) :=
    fun _ ha _ hb hab => (Commute.cfc_real (hcomm ha hb hab) _).symm.cfc_real _ |>.symm
  refine toEuclideanLin.injective (e.toBasis.ext fun i => ?_)
  classical
  let d' : α → ℝ := fun a => if ha : a ∈ s then d ⟨a, ha⟩ i else 0
  have hd'_nonneg : ∀ a ∈ s, 0 ≤ d' a := fun a ha => by
    have heig : Module.End.HasEigenvalue (toEuclideanLin (G a)) (d ⟨a, ha⟩ i : 𝕜) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (hd ⟨a, ha⟩ i), e.toBasis.ne_zero i⟩
    simpa [d', ha] using spectrum_nonneg_of_nonneg (hG a ha).nonneg
      ((hasEigenvalue_toLpLin_iff 2).1 heig)
  have hlhs : toEuclideanLin
      (s.noncommProd (fun a => cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G a)) hcomm_proj) (e i) =
      (∏ a ∈ s, ((Set.indicator {0} (1 : ℝ → ℝ) (d' a) : ℝ) : 𝕜)) • e i :=
    toEuclideanLin_noncommProd_apply_eq_smul hcomm_proj fun a ha =>
      (hG a ha).isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul _
        (by simpa [d', ha] using hd ⟨a, ha⟩ i)
  have hsum_apply :
      toEuclideanLin (∑ a ∈ s, G a) (e i) = ((∑ a ∈ s, d' a : ℝ) : 𝕜) • e i := by
    rw [map_sum, LinearMap.sum_apply, RCLike.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a ha => by simpa [d', ha] using hd ⟨a, ha⟩ i
  have hrhs : toEuclideanLin (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (∑ a ∈ s, G a)) (e i) =
      ((Set.indicator {0} (1 : ℝ → ℝ) (∑ a ∈ s, d' a) : ℝ) : 𝕜) • e i :=
    hsumH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hsum_apply
  rw [OrthonormalBasis.coe_toBasis, hlhs, hrhs,
    prod_indicator_zero_eq_indicator_zero_sum hd'_nonneg]

/-- For pairwise commuting positive semidefinite matrices with `G a ≤ G a * G a`, the orthogonal
complement of the common kernel projector is bounded above by their sum. -/
theorem one_sub_cfc_indicator_zero_sum_le_sum {s : Finset α} {G : α → Matrix ι ι 𝕜}
    (hG : ∀ a ∈ s, (G a).PosSemidef)
    (hcomm : (s : Set α).Pairwise fun a b => Commute (G a) (G b))
    (hgap : ∀ a ∈ s, G a ≤ G a * G a) :
    1 - cfc (Set.indicator {0} (1 : ℝ → ℝ)) (∑ a ∈ s, G a) ≤ ∑ a ∈ s, G a := by
  have hP : ∀ a ∈ s, IsStarProjection (cfc (Set.indicator {0} (1 : ℝ → ℝ)) (G a)) :=
    fun a _ => TauCeti.isStarProjection_cfc_indicator (G a) {0}
  rw [← noncommProd_cfc_indicator_zero_eq_cfc_sum hG hcomm]
  exact (one_sub_noncommProd_le_sum_one_sub_of_isStarProjection hP _).trans
    (sum_one_sub_cfc_indicator_zero_le_sum hG hgap)

/-- Every real eigenvalue of a sum of pairwise commuting positive semidefinite matrices with
`G a ≤ G a * G a` is either `0` or at least `1`. -/
theorem spectrum_sum_eq_zero_or_one_le {s : Finset α} {G : α → Matrix ι ι 𝕜}
    (hG : ∀ a ∈ s, (G a).PosSemidef)
    (hcomm : (s : Set α).Pairwise fun a b => Commute (G a) (G b))
    (hgap : ∀ a ∈ s, G a ≤ G a * G a)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (∑ a ∈ s, G a)) : μ = 0 ∨ 1 ≤ μ := by
  obtain ⟨d, hd_mem, rfl⟩ :=
    exists_spectrum_sum_eq_sum (fun a ha => (hG a ha).isHermitian) hcomm hμ
  have hterm (a : s) : d a = 0 ∨ 1 ≤ d a :=
    (hG a a.property).le_mul_self_iff_spectrum.1 (hgap a a.property) (d a) (hd_mem a)
  by_cases hall : ∀ a : s, d a = 0
  · exact Or.inl (Finset.sum_eq_zero fun a _ => hall a)
  · push Not at hall
    obtain ⟨a₀, ha₀⟩ := hall
    have h1 : 1 ≤ d a₀ := (hterm a₀).resolve_left ha₀
    have hle : d a₀ ≤ ∑ a : s, d a :=
      Finset.single_le_sum (fun a _ => by rcases hterm a with h0 | h1 <;> linarith)
        (Finset.mem_univ a₀)
    exact Or.inr (h1.trans hle)

omit [DecidableEq ι] in
/-- A sum of pairwise commuting positive semidefinite matrices with `G a ≤ G a * G a` again
satisfies the unit-gap inequality `H ≤ H * H`. -/
theorem sum_le_mul_self_of_posSemidef_of_le_mul_self {s : Finset α} {G : α → Matrix ι ι 𝕜}
    (hG : ∀ a ∈ s, (G a).PosSemidef)
    (hcomm : (s : Set α).Pairwise fun a b => Commute (G a) (G b))
    (hgap : ∀ a ∈ s, G a ≤ G a * G a) :
    ∑ a ∈ s, G a ≤ (∑ a ∈ s, G a) * (∑ a ∈ s, G a) := by
  classical
  exact (posSemidef_sum s hG).le_mul_self_iff_spectrum.2 fun _ hμ =>
    spectrum_sum_eq_zero_or_one_le hG hcomm hgap hμ

/-- Every real eigenvalue of a sum of pairwise commuting star projections is a natural number at
most the number of summands. -/
theorem spectrum_sum_isStarProjection {s : Finset α} {Q : α → Matrix ι ι 𝕜}
    (hQ : ∀ a ∈ s, IsStarProjection (Q a))
    (hcomm : (s : Set α).Pairwise fun a b => Commute (Q a) (Q b))
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (∑ a ∈ s, Q a)) :
    ∃ k : ℕ, k ≤ s.card ∧ μ = k := by
  obtain ⟨d, hd_mem, rfl⟩ :=
    exists_spectrum_sum_eq_sum (fun a ha => (hQ a ha).isSelfAdjoint.isHermitian) hcomm hμ
  classical
  have h01 (a : s) : d a = 0 ∨ d a = 1 :=
    (hQ a a.property).isIdempotentElem.spectrum_subset ℝ (hd_mem a)
  refine ⟨(Finset.univ.filter fun a : s => d a = 1).card, ?_, ?_⟩
  · calc (Finset.univ.filter fun a : s => d a = 1).card
        ≤ (Finset.univ : Finset s).card := Finset.card_filter_le _ _
      _ = s.card := Fintype.card_coe s
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases h01 a with h0 | h1
    · simp [h0]
    · simp [h1]

end Commuting

/-- A non-idempotent positive semidefinite `2 × 2` matrix satisfying `G ≤ G * G`:
`diag(0, 3 / 2)` has a nontrivial kernel projector, is not a projection, and has the non-integral
eigenvalue `3 / 2`. -/
theorem exists_posSemidef_le_mul_self_not_isIdempotentElem :
    ∃ G : Matrix (Fin 2) (Fin 2) 𝕜,
      G.PosSemidef ∧ G ≤ G * G ∧ ¬IsIdempotentElem G ∧
        cfc (Set.indicator {0} (1 : ℝ → ℝ)) G ≠ 0 ∧
        (3 / 2 : ℝ) ∈ spectrum ℝ G ∧ ∀ k : ℕ, (3 / 2 : ℝ) ≠ k := by
  let d : Fin 2 → ℝ := ![0, 3 / 2]
  let G : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i => (d i : 𝕜)
  have hG : G.PosSemidef := PosSemidef.diagonal fun i => by
    fin_cases i
    · simp [d]
    · simp only [d, Pi.zero_apply]
      exact RCLike.ofReal_nonneg.2 (by norm_num)
  have hgap : G ≤ G * G := by
    rw [Matrix.le_iff]
    have heq : G * G - G = diagonal fun i : Fin 2 => ((d i * d i - d i : ℝ) : 𝕜) := by
      simp [G, diagonal_mul_diagonal, diagonal_sub]
    rw [heq]
    refine PosSemidef.diagonal fun i : Fin 2 => ?_
    fin_cases i
    · simp [d]
    · simp only [d]
      exact RCLike.ofReal_nonneg.2 (by norm_num)
  have hnot_idem : ¬IsIdempotentElem G := by
    intro h
    have h11 : ((d 1 * d 1 - d 1 : ℝ) : 𝕜) = 0 := by
      have := congr_fun₂ h.eq 1 1
      simp only [G, diagonal_mul_diagonal, diagonal_apply_eq] at this
      push_cast
      exact sub_eq_zero.2 this
    have hreal : d 1 * d 1 - d 1 = 0 := RCLike.ofReal_eq_zero.1 h11
    simp only [d] at hreal
    norm_num at hreal
  have hker_ne : cfc (Set.indicator {0} (1 : ℝ → ℝ)) G ≠ 0 := by
    intro h0
    have := congr_fun₂ h0 0 0
    rw [cfc_diagonal_ofReal] at this
    simp [d] at this
  have hmem : (3 / 2 : ℝ) ∈ spectrum ℝ G := by
    rw [← spectrum.algebraMap_mem_iff 𝕜, spectrum_diagonal]
    exact ⟨1, by simp [d, RCLike.algebraMap_eq_ofReal]⟩
  have hnonnat : ∀ k : ℕ, (3 / 2 : ℝ) ≠ k := fun k hk => by
    have h2 : (3 : ℤ) = 2 * (k : ℤ) := by
      have : (3 : ℝ) = 2 * (k : ℝ) := by linarith
      exact_mod_cast this
    omega
  exact ⟨G, hG, hgap, hnot_idem, hker_ne, hmem, hnonnat⟩

end Matrix
