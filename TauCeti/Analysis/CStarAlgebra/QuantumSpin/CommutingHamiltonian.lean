/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.Matrix.PosSemidef.Commuting
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Algebra.Star.Projection.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Data.Finset.NoncommProd

/-!
# Commuting positive local spin Hamiltonians and ground projectors

This file connects the finite-dimensional spectral theory of commuting positive semidefinite
matrices (`TauCeti.Analysis.Matrix.PosSemidef.Commuting`) to the local algebras of a quantum spin
system (`TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra`).

First, we prove that the local algebra inclusion `QuantumSpin.inclusion : A_Λ → A_Λ'` commutes
with the Hermitian continuous functional calculus and preserves and reflects Hermiticity, positive
semidefiniteness, the Loewner order, star projections, commutation, and real spectra (with
`[Nonempty S]` where injectivity is needed).

Next, we define `TauCeti.QuantumSpin.CommutingLocalHamiltonian Λ supp`: a family of positive
semidefinite local terms `G_i ∈ A_(supp i)` supported in `Λ`, each satisfying the unit-gap
inequality `G_i ≤ G_i * G_i`, whose inclusions into `A_Λ` pairwise commute. A term is not assumed
idempotent. For each term we form its kernel projector `P_i = cfc ({0}.indicator 1) G_i` and
excitation projector `Q_i = 1 - P_i`. For any region `B` and finite index set `ι`, we construct:
* the local and global Hamiltonians `H_B = ∑_{supp i ⊆ B} G_i` and `H₀ = ∑_i G_i`;
* the local and global ground projectors `P_B = ∏_{supp i ⊆ B} P_i` and `P = ∏_i P_i`, with
  `P_B` intrinsically supported in `B` whenever `B ⊆ Λ`;
* the projector Hamiltonians `∑_{supp i ⊆ B} Q_i` and `∑_i Q_i`, satisfying
  `1 - P_B ≤ ∑_{supp i ⊆ B} Q_i ≤ H_B` and giving a unit spectral gap above zero for `H_B`
  and `H₀`, with natural-number spectrum for the projector specialization;
* frustration-freeness equivalences
  (`P ≠ 0 ↔ 0 ∈ spectrum ℝ H₀ ↔ ∃ v ≠ 0, ∀ i, G_i v = 0`);
* site-blocking coarse-graining along any equivalence `e : Λ ≃ Λ' × B`, preserving inclusions,
  Hamiltonians, ground projectors, and spectra.

Finally, `exists_commutingLocalHamiltonian_not_isIdempotentElem` exhibits a frustration-free
two-site system with a non-idempotent term whose Hamiltonian has the non-integral eigenvalue
`3 / 2`.

## References

* S. Bravyi, M. B. Hastings and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), §2.1, (2.1)–(2.3),
  pp. 7–8.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

namespace TauCeti.QuantumSpin

section InclusionCompatibility

variable {L S R 𝕜 : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ Λ' : Finset L}

/-- Express `inclusion h x` as a reindexing of the Kronecker product `x ⊗ₖ 1`. -/
private theorem inclusion_eq_reindex_kronecker [CommSemiring R] [StarRing R] (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) R) :
    inclusion h x = reindex (configurationEquiv h).symm (configurationEquiv h).symm
      (x ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ R)) := by
  ext σ τ
  have := congr_fun₂ (submatrix_inclusion h x) (configurationEquiv h σ) (configurationEquiv h τ)
  simpa [submatrix_apply, reindex_apply] using this

/-- The local algebra inclusion commutes with the Hermitian continuous functional calculus. -/
@[simp]
theorem cfc_inclusion [RCLike 𝕜] (h : Λ ⊆ Λ') (f : ℝ → ℝ)
    (x : Matrix (Λ → S) (Λ → S) 𝕜) :
    cfc f (inclusion h x) = inclusion h (cfc f x) := by
  rw [inclusion_eq_reindex_kronecker, cfc_reindex, cfc_kronecker_one,
    ← inclusion_eq_reindex_kronecker]

/-- The inclusion of a Hermitian observable is Hermitian. -/
theorem isHermitian_inclusion [CommSemiring R] [StarRing R] (h : Λ ⊆ Λ')
    {x : Matrix (Λ → S) (Λ → S) R} (hx : x.IsHermitian) : (inclusion h x).IsHermitian :=
  (hx.isSelfAdjoint.map (inclusion h)).isHermitian

/-- For nonempty local basis, an included observable is Hermitian iff the original is. -/
@[simp]
theorem isHermitian_inclusion_iff [Nonempty S] [CommSemiring R] [StarRing R] (h : Λ ⊆ Λ')
    {x : Matrix (Λ → S) (Λ → S) R} : (inclusion h x).IsHermitian ↔ x.IsHermitian := by
  refine ⟨fun hx => ?_, isHermitian_inclusion h⟩
  apply inclusion_injective h
  rw [← star_eq_conjTranspose, map_star, star_eq_conjTranspose]
  exact hx.eq

/-- The inclusion of a positive semidefinite observable is positive semidefinite. -/
theorem posSemidef_inclusion [CommRing R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    (h : Λ ⊆ Λ') {x : Matrix (Λ → S) (Λ → S) R} (hx : x.PosSemidef) :
    (inclusion h x).PosSemidef := by
  rw [inclusion_eq_reindex_kronecker]
  suffices hK : (x ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ R)).PosSemidef by
    exact hK.submatrix _
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · rw [IsHermitian, conjTranspose_kronecker, hx.1.eq, conjTranspose_one]
  · have hsum :
        star v ⬝ᵥ (x ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ R)) *ᵥ v =
          ∑ j : {i : Λ' // (i : L) ∉ Λ} → S,
            star (fun a => v (a, j)) ⬝ᵥ x *ᵥ (fun a => v (a, j)) := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.star_apply, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
        Matrix.one_apply, mul_ite, mul_one, mul_zero]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simp
      · intro k _ hk; simp [hk.symm]
    rw [hsum]
    exact Finset.sum_nonneg fun j _ => (posSemidef_iff_dotProduct_mulVec.1 hx).2 _

/-- For nonempty local basis, an included observable is positive semidefinite iff the original
is. -/
@[simp]
theorem posSemidef_inclusion_iff [Nonempty S] [RCLike 𝕜] (h : Λ ⊆ Λ')
    {x : Matrix (Λ → S) (Λ → S) 𝕜} : (inclusion h x).PosSemidef ↔ x.PosSemidef := by
  refine ⟨fun hx => ?_, posSemidef_inclusion h⟩
  rw [← expectation_inclusion h x]
  exact hx.quantumSpinExpectation h

/-- The local algebra inclusion is monotone for the Loewner order. -/
theorem inclusion_mono [RCLike 𝕜] (h : Λ ⊆ Λ') {x y : Matrix (Λ → S) (Λ → S) 𝕜}
    (hxy : x ≤ y) : inclusion h x ≤ inclusion h y := by
  rw [Matrix.le_iff] at hxy ⊢
  rw [← map_sub]
  exact posSemidef_inclusion h hxy

/-- For nonempty local basis, the local algebra inclusion reflects and preserves the Loewner
order. -/
@[simp]
theorem inclusion_le_inclusion_iff [Nonempty S] [RCLike 𝕜] (h : Λ ⊆ Λ')
    {x y : Matrix (Λ → S) (Λ → S) 𝕜} : inclusion h x ≤ inclusion h y ↔ x ≤ y := by
  rw [Matrix.le_iff, Matrix.le_iff, ← map_sub, posSemidef_inclusion_iff]

/-- The inclusion of a star projection is a star projection. -/
theorem isStarProjection_inclusion [CommSemiring R] [StarRing R] (h : Λ ⊆ Λ')
    {x : Matrix (Λ → S) (Λ → S) R} (hx : IsStarProjection x) :
    IsStarProjection (inclusion h x) :=
  hx.map (inclusion h)

/-- For nonempty local basis, an included observable is a star projection iff the original is. -/
@[simp]
theorem isStarProjection_inclusion_iff [Nonempty S] [CommSemiring R] [StarRing R] (h : Λ ⊆ Λ')
    {x : Matrix (Λ → S) (Λ → S) R} :
    IsStarProjection (inclusion h x) ↔ IsStarProjection x := by
  refine ⟨fun hx => ?_, isStarProjection_inclusion h⟩
  refine ⟨?_, ?_⟩
  · apply inclusion_injective h
    rw [map_mul, hx.isIdempotentElem.eq]
  · apply inclusion_injective h
    rw [map_star, hx.isSelfAdjoint.star_eq]

/-- Observables commute whenever their inclusions into a larger region commute. No nonemptiness
hypothesis on the local basis is required. -/
theorem commute_of_commute_inclusion [CommSemiring R] [StarRing R] (h : Λ ⊆ Λ')
    {x y : Matrix (Λ → S) (Λ → S) R} (hc : Commute (inclusion h x) (inclusion h y)) :
    Commute x y := by
  rcases isEmpty_or_nonempty S with hS | hS
  · by_cases hΛ : Λ.Nonempty
    · obtain ⟨i, hi⟩ := hΛ
      have : IsEmpty (Λ → S) := ⟨fun f => hS.false (f ⟨i, hi⟩)⟩
      exact Subsingleton.elim _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hΛ
      subst hΛ
      ext σ τ
      have hσ : σ = τ := Subsingleton.elim _ _
      subst hσ
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun ρ _ => by
        rw [Subsingleton.elim ρ σ, mul_comm]
  · apply inclusion_injective h
    simpa only [map_mul] using hc.eq

/-- For nonempty local basis, the local algebra inclusion preserves the real spectrum of any
Hermitian observable. -/
@[simp]
theorem spectrum_inclusion [Nonempty S] [RCLike 𝕜] (h : Λ ⊆ Λ')
    {x : Matrix (Λ → S) (Λ → S) 𝕜} (hx : x.IsHermitian) :
    spectrum ℝ (inclusion h x) = spectrum ℝ x := by
  let reidx :
      Matrix ((Λ → S) × ({i : Λ' // (i : L) ∉ Λ} → S))
        ((Λ → S) × ({i : Λ' // (i : L) ∉ Λ} → S)) 𝕜 ≃ₐ[ℝ]
      Matrix (Λ' → S) (Λ' → S) 𝕜 :=
    (reindexAlgEquiv 𝕜 𝕜 (configurationEquiv h).symm).restrictScalars ℝ
  have hrew : reindex (configurationEquiv h).symm (configurationEquiv h).symm
      (x ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ 𝕜)) = reidx (x ⊗ₖ 1) := rfl
  rw [inclusion_eq_reindex_kronecker, hrew, AlgEquiv.spectrum_eq reidx, hx.spectrum_kronecker_one]

end InclusionCompatibility

/-- A finite-volume quantum spin Hamiltonian `H₀ = ∑ᵢ Gᵢ` whose local terms `Gᵢ` act on
regions `supp i ⊆ Λ`, are positive semidefinite, satisfy the unit-gap inequality `Gᵢ ≤ Gᵢ * Gᵢ`,
and pairwise commute once included into `A_Λ`. A term is not assumed idempotent. -/
structure CommutingLocalHamiltonian {L S 𝕜 ι : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] [RCLike 𝕜] (Λ : Finset L) (supp : ι → Finset L) where
  /-- Each term's support is contained in the ambient region `Λ`. -/
  supp_subset' (i : ι) : supp i ⊆ Λ
  /-- The local term `Gᵢ` on the algebra of `supp i`. -/
  term : (i : ι) → Matrix (supp i → S) (supp i → S) 𝕜
  /-- Each local term is positive semidefinite. -/
  posSemidef' (i : ι) : (term i).PosSemidef
  /-- Each local term satisfies `Gᵢ ≤ Gᵢ * Gᵢ`, ensuring a unit gap above zero. -/
  le_mul_self' (i : ι) : term i ≤ term i * term i
  /-- The inclusions of any two local terms into the ambient region commute. -/
  commute' (i j : ι) :
    Commute (inclusion (supp_subset' i) (term i)) (inclusion (supp_subset' j) (term j))

namespace CommutingLocalHamiltonian

section TermAPI

variable {L S 𝕜 ι : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [RCLike 𝕜]
  {Λ : Finset L} {supp : ι → Finset L}
  (H : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp)

/-- Two commuting local Hamiltonians on the same region and support family are equal iff their
local terms agree. -/
@[ext]
theorem ext {H₁ H₂ : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp}
    (h : ∀ i, H₁.term i = H₂.term i) : H₁ = H₂ := by
  cases H₁
  cases H₂
  congr
  funext i
  exact h i

/-- The support of each term is contained in `Λ`. -/
theorem supp_subset (H : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp) (i : ι) :
    supp i ⊆ Λ := H.supp_subset' i

/-- Each local term is positive semidefinite. -/
theorem posSemidef (i : ι) : (H.term i).PosSemidef := H.posSemidef' i

/-- Each local term is Hermitian. -/
theorem isHermitian (i : ι) : (H.term i).IsHermitian := (H.posSemidef i).isHermitian

/-- Each local term satisfies `Gᵢ ≤ Gᵢ * Gᵢ`. -/
theorem le_mul_self (i : ι) : H.term i ≤ H.term i * H.term i := H.le_mul_self' i

/-- The `i`-th term included into the ambient local algebra `A_Λ`. -/
def fullTerm (i : ι) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  inclusion (H.supp_subset i) (H.term i)

theorem fullTerm_def (i : ι) : H.fullTerm i = inclusion (H.supp_subset i) (H.term i) := (rfl)

/-- Each included term is positive semidefinite. -/
theorem posSemidef_fullTerm (i : ι) : (H.fullTerm i).PosSemidef :=
  posSemidef_inclusion (H.supp_subset i) (H.posSemidef i)

/-- Each included term is Hermitian. -/
theorem isHermitian_fullTerm (i : ι) : (H.fullTerm i).IsHermitian :=
  (H.posSemidef_fullTerm i).isHermitian

/-- Each included term satisfies `Gᵢ ≤ Gᵢ * Gᵢ` in `A_Λ`. -/
theorem le_mul_self_fullTerm (i : ι) : H.fullTerm i ≤ H.fullTerm i * H.fullTerm i := by
  simpa only [fullTerm_def, map_mul] using inclusion_mono (H.supp_subset i) (H.le_mul_self i)

/-- Any two included terms commute in `A_Λ`. -/
theorem commute_fullTerm (i j : ι) : Commute (H.fullTerm i) (H.fullTerm j) := H.commute' i j

/-- The kernel projector `Pᵢ = cfc ({0}.indicator 1) Gᵢ` of the `i`-th term, in `A_(supp i)`. -/
def termKernelProj (i : ι) : Matrix (supp i → S) (supp i → S) 𝕜 :=
  cfc (Set.indicator {0} (1 : ℝ → ℝ)) (H.term i)

theorem termKernelProj_def (i : ι) :
    H.termKernelProj i = cfc (Set.indicator {0} (1 : ℝ → ℝ)) (H.term i) := (rfl)

theorem termKernelProj_eq_eigenspaceProjection (i : ι) :
    H.termKernelProj i = (H.isHermitian i).eigenspaceProjection 0 :=
  ((H.isHermitian i).eigenspaceProjection_eq_cfc_indicator 0).symm

theorem isStarProjection_termKernelProj (i : ι) : IsStarProjection (H.termKernelProj i) :=
  TauCeti.isStarProjection_cfc_indicator (H.term i) {0}

/-- The kernel projector `Pᵢ` included into the ambient local algebra `A_Λ`. -/
def fullKernelProj (i : ι) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  inclusion (H.supp_subset i) (H.termKernelProj i)

theorem fullKernelProj_def (i : ι) :
    H.fullKernelProj i = inclusion (H.supp_subset i) (H.termKernelProj i) := (rfl)

@[simp]
theorem fullKernelProj_eq_cfc (i : ι) :
    H.fullKernelProj i = cfc (Set.indicator {0} (1 : ℝ → ℝ)) (H.fullTerm i) := by
  rw [fullKernelProj_def, termKernelProj_def, fullTerm_def, cfc_inclusion]

theorem fullKernelProj_eq_eigenspaceProjection (i : ι) :
    H.fullKernelProj i = (H.isHermitian_fullTerm i).eigenspaceProjection 0 := by
  rw [fullKernelProj_eq_cfc, (H.isHermitian_fullTerm i).eigenspaceProjection_eq_cfc_indicator]

theorem isStarProjection_fullKernelProj (i : ι) : IsStarProjection (H.fullKernelProj i) :=
  isStarProjection_inclusion (H.supp_subset i) (H.isStarProjection_termKernelProj i)

theorem commute_fullKernelProj_fullTerm (i j : ι) :
    Commute (H.fullKernelProj i) (H.fullTerm j) := by
  rw [fullKernelProj_eq_eigenspaceProjection]
  exact (H.isHermitian_fullTerm i).commute_eigenspaceProjection_left (H.commute_fullTerm i j) 0

theorem commute_fullKernelProj (i j : ι) :
    Commute (H.fullKernelProj i) (H.fullKernelProj j) := by
  rw [fullKernelProj_eq_eigenspaceProjection, fullKernelProj_eq_eigenspaceProjection]
  exact (H.isHermitian_fullTerm i).commute_eigenspaceProjection (H.isHermitian_fullTerm j)
    (H.commute_fullTerm i j) 0 0

/-- The excitation projector `Qᵢ = 1 - Pᵢ` of the `i`-th term, in `A_(supp i)`. -/
def termExcitationProj (i : ι) : Matrix (supp i → S) (supp i → S) 𝕜 :=
  1 - H.termKernelProj i

theorem termExcitationProj_def (i : ι) :
    H.termExcitationProj i = 1 - H.termKernelProj i := (rfl)

theorem isStarProjection_termExcitationProj (i : ι) :
    IsStarProjection (H.termExcitationProj i) :=
  (H.isStarProjection_termKernelProj i).one_sub

theorem termExcitationProj_le_term (i : ι) : H.termExcitationProj i ≤ H.term i :=
  (H.posSemidef i).one_sub_cfc_indicator_zero_le (H.le_mul_self i)

/-- The excitation projector `Qᵢ = 1 - Pᵢ` included into `A_Λ`. -/
def fullExcitationProj (i : ι) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  inclusion (H.supp_subset i) (H.termExcitationProj i)

theorem fullExcitationProj_def (i : ι) :
    H.fullExcitationProj i = inclusion (H.supp_subset i) (H.termExcitationProj i) := (rfl)

@[simp]
theorem fullExcitationProj_eq_one_sub (i : ι) :
    H.fullExcitationProj i = 1 - H.fullKernelProj i := by
  rw [fullExcitationProj_def, termExcitationProj_def, map_sub, map_one, fullKernelProj_def]

theorem isStarProjection_fullExcitationProj (i : ι) :
    IsStarProjection (H.fullExcitationProj i) :=
  isStarProjection_inclusion (H.supp_subset i) (H.isStarProjection_termExcitationProj i)

theorem commute_fullExcitationProj (i j : ι) :
    Commute (H.fullExcitationProj i) (H.fullExcitationProj j) := by
  rw [fullExcitationProj_eq_one_sub, fullExcitationProj_eq_one_sub]
  exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right
    (H.commute_fullKernelProj i j)))

theorem fullExcitationProj_le_fullTerm (i : ι) : H.fullExcitationProj i ≤ H.fullTerm i :=
  inclusion_mono (H.supp_subset i) (H.termExcitationProj_le_term i)

theorem fullKernelProj_mul_fullTerm_eq_zero (i : ι) :
    H.fullKernelProj i * H.fullTerm i = 0 := by
  rw [fullKernelProj_eq_eigenspaceProjection,
    (H.isHermitian_fullTerm i).eigenspaceProjection_mul 0, RCLike.ofReal_zero, zero_smul]

theorem fullTerm_mul_fullKernelProj_eq_zero (i : ι) :
    H.fullTerm i * H.fullKernelProj i = 0 := by
  rw [fullKernelProj_eq_eigenspaceProjection,
    (H.isHermitian_fullTerm i).mul_eigenspaceProjection 0, RCLike.ofReal_zero, zero_smul]

end TermAPI

section LocalAndGlobal

variable {L S 𝕜 ι : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [RCLike 𝕜]
  [Fintype ι] {Λ : Finset L} {supp : ι → Finset L}
  (H : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp)

/-- The indices of terms whose support lies in a region `B`. -/
def indicesIn (supp : ι → Finset L) (B : Finset L) : Finset ι :=
  Finset.univ.filter fun i => supp i ⊆ B

@[simp]
theorem mem_indicesIn {B : Finset L} {i : ι} : i ∈ indicesIn supp B ↔ supp i ⊆ B := by
  simp [indicesIn]

theorem indicesIn_mono {B C : Finset L} (hBC : B ⊆ C) :
    indicesIn supp B ⊆ indicesIn supp C := fun _ hi =>
  mem_indicesIn.2 ((mem_indicesIn.1 hi).trans hBC)

theorem indicesIn_ambient (H : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp) :
    indicesIn supp Λ = Finset.univ := by
  ext i
  simp [H.supp_subset i]

/-- The local Hamiltonian `H_B = ∑_{supp i ⊆ B} Gᵢ` defined intrinsically in `A_B`. -/
def localHamiltonianOn (B : Finset L) : Matrix (B → S) (B → S) 𝕜 :=
  ∑ i ∈ (indicesIn supp B).attach, inclusion (mem_indicesIn.1 i.property) (H.term i.val)

/-- The local Hamiltonian `H_B = ∑_{supp i ⊆ B} Gᵢ` inside the ambient algebra `A_Λ`. -/
def localHamiltonian (B : Finset L) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  ∑ i ∈ indicesIn supp B, H.fullTerm i

theorem localHamiltonian_def (B : Finset L) :
    H.localHamiltonian B = ∑ i ∈ indicesIn supp B, H.fullTerm i := (rfl)

/-- Including the intrinsic local Hamiltonian `H_B` into `A_Λ` gives `H.localHamiltonian B`. -/
@[simp]
theorem inclusion_localHamiltonianOn {B : Finset L} (hB : B ⊆ Λ) :
    inclusion hB (H.localHamiltonianOn B) = H.localHamiltonian B := by
  rw [localHamiltonianOn, map_sum, localHamiltonian_def,
    ← Finset.sum_attach (indicesIn supp B) H.fullTerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inclusion_inclusion, fullTerm_def]

/-- The global Hamiltonian `H₀ = ∑ᵢ Gᵢ` in `A_Λ`. -/
def hamiltonian : Matrix (Λ → S) (Λ → S) 𝕜 := ∑ i, H.fullTerm i

theorem hamiltonian_def : H.hamiltonian = ∑ i, H.fullTerm i := (rfl)

@[simp]
theorem localHamiltonian_ambient : H.localHamiltonian Λ = H.hamiltonian := by
  rw [localHamiltonian_def, H.indicesIn_ambient, hamiltonian_def]

theorem posSemidef_localHamiltonian (B : Finset L) : (H.localHamiltonian B).PosSemidef :=
  posSemidef_sum _ fun i _ => H.posSemidef_fullTerm i

theorem isHermitian_localHamiltonian (B : Finset L) : (H.localHamiltonian B).IsHermitian :=
  (H.posSemidef_localHamiltonian B).isHermitian

theorem posSemidef_hamiltonian : H.hamiltonian.PosSemidef :=
  posSemidef_sum _ fun i _ => H.posSemidef_fullTerm i

theorem isHermitian_hamiltonian : H.hamiltonian.IsHermitian :=
  H.posSemidef_hamiltonian.isHermitian

/-- The local ground projector `P_B = ∏_{supp i ⊆ B} Pᵢ` defined intrinsically in `A_B`. -/
def localGroundProjOn {B : Finset L} (hB : B ⊆ Λ) : Matrix (B → S) (B → S) 𝕜 :=
  (indicesIn supp B).attach.noncommProd
    (fun i => inclusion (mem_indicesIn.1 i.property) (H.termKernelProj i.val))
    fun i _ j _ _ => commute_of_commute_inclusion hB <| by
      simpa only [inclusion_inclusion, ← fullKernelProj_def] using
        H.commute_fullKernelProj i.val j.val

/-- The local ground projector `P_B = ∏_{supp i ⊆ B} Pᵢ` in the ambient algebra `A_Λ`. -/
def localGroundProj (B : Finset L) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  (indicesIn supp B).noncommProd H.fullKernelProj fun i _ j _ _ => H.commute_fullKernelProj i j

theorem localGroundProj_def (B : Finset L) :
    H.localGroundProj B =
      (indicesIn supp B).noncommProd H.fullKernelProj fun i _ j _ _ =>
        H.commute_fullKernelProj i j := (rfl)

/-- Including the intrinsic local ground projector `P_B` into `A_Λ` gives `H.localGroundProj B`. -/
@[simp]
theorem inclusion_localGroundProjOn {B : Finset L} (hB : B ⊆ Λ) :
    inclusion hB (H.localGroundProjOn hB) = H.localGroundProj B := by
  rw [localGroundProjOn, localGroundProj_def]
  exact (Finset.map_noncommProd _ _ _ (inclusion hB)).trans <|
    Finset.noncommProd_bij _ _ _ _ (fun i _ => i.val)
      (fun i _ => i.property) (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩) fun i _ => by
        rw [inclusion_inclusion, fullKernelProj_def]

/-- The global ground projector `P = ∏ᵢ Pᵢ` in `A_Λ`. -/
def groundProj : Matrix (Λ → S) (Λ → S) 𝕜 := H.localGroundProj Λ

theorem groundProj_def : H.groundProj = H.localGroundProj Λ := (rfl)

theorem groundProj_eq_noncommProd :
    H.groundProj = Finset.univ.noncommProd H.fullKernelProj
      fun i _ j _ _ => H.commute_fullKernelProj i j := by
  rw [groundProj_def, localGroundProj_def]
  exact Finset.noncommProd_congr H.indicesIn_ambient (fun _ _ => rfl) _

theorem isStarProjection_localGroundProj (B : Finset L) :
    IsStarProjection (H.localGroundProj B) :=
  IsStarProjection.noncommProd (fun i _ => H.isStarProjection_fullKernelProj i) _

theorem isStarProjection_groundProj : IsStarProjection H.groundProj :=
  H.isStarProjection_localGroundProj Λ

/-- The local ground projector equals the zero-spectral projector of `H_B`. -/
theorem localGroundProj_eq_cfc (B : Finset L) :
    H.localGroundProj B = cfc (Set.indicator {0} (1 : ℝ → ℝ)) (H.localHamiltonian B) := by
  rw [localGroundProj_def, localHamiltonian_def]
  have h := noncommProd_cfc_indicator_zero_eq_cfc_sum (s := indicesIn supp B)
    (fun i _ => H.posSemidef_fullTerm i) (fun i _ j _ _ => H.commute_fullTerm i j)
  rw [← h]
  exact Finset.noncommProd_congr rfl (fun i _ => H.fullKernelProj_eq_cfc i) _

theorem localGroundProj_eq_eigenspaceProjection (B : Finset L) :
    H.localGroundProj B = (H.isHermitian_localHamiltonian B).eigenspaceProjection 0 := by
  rw [H.localGroundProj_eq_cfc B,
    (H.isHermitian_localHamiltonian B).eigenspaceProjection_eq_cfc_indicator 0]

theorem groundProj_eq_cfc :
    H.groundProj = cfc (Set.indicator {0} (1 : ℝ → ℝ)) H.hamiltonian := by
  rw [groundProj_def, H.localGroundProj_eq_cfc Λ, H.localHamiltonian_ambient]

theorem groundProj_eq_eigenspaceProjection :
    H.groundProj = H.isHermitian_hamiltonian.eigenspaceProjection 0 := by
  rw [groundProj_def, H.localGroundProj_eq_eigenspaceProjection Λ]
  congr 1
  exact H.localHamiltonian_ambient

/-- A vector is fixed by `P_B` iff it lies in the kernel of `H_B`. -/
@[simp]
theorem localGroundProj_mulVec_eq_self_iff_localHamiltonian (B : Finset L)
    {v : (Λ → S) → 𝕜} :
    H.localGroundProj B *ᵥ v = v ↔ H.localHamiltonian B *ᵥ v = 0 := by
  rw [H.localGroundProj_eq_eigenspaceProjection B,
    (H.isHermitian_localHamiltonian B).eigenspaceProjection_zero_mulVec_eq_self_iff]

/-- A vector is fixed by `P_B` iff it is annihilated by every term supported in `B`. -/
theorem localGroundProj_mulVec_eq_self_iff (B : Finset L) {v : (Λ → S) → 𝕜} :
    H.localGroundProj B *ᵥ v = v ↔ ∀ i, supp i ⊆ B → H.fullTerm i *ᵥ v = 0 := by
  rw [H.localGroundProj_mulVec_eq_self_iff_localHamiltonian B, localHamiltonian_def,
    sum_mulVec_eq_zero_iff_of_posSemidef fun i _ => H.posSemidef_fullTerm i]
  simp only [mem_indicesIn]

/-- The range of `P_B` is the common kernel of all terms supported in `B`. -/
theorem mem_range_localGroundProj_iff (B : Finset L) {v : (Λ → S) → 𝕜} :
    (∃ w, H.localGroundProj B *ᵥ w = v) ↔
      ∀ i, supp i ⊆ B → H.fullTerm i *ᵥ v = 0 := by
  rw [H.localGroundProj_eq_eigenspaceProjection B,
    (H.isHermitian_localHamiltonian B).mem_range_mulVecLin_eigenspaceProjection_zero_iff,
    localHamiltonian_def,
    sum_mulVec_eq_zero_iff_of_posSemidef fun i _ => H.posSemidef_fullTerm i]
  simp only [mem_indicesIn]

/-- A vector is fixed by `P` iff it is annihilated by every local term. -/
theorem groundProj_mulVec_eq_self_iff {v : (Λ → S) → 𝕜} :
    H.groundProj *ᵥ v = v ↔ ∀ i, H.fullTerm i *ᵥ v = 0 := by
  rw [groundProj_def, H.localGroundProj_mulVec_eq_self_iff Λ]
  simp [H.supp_subset]

/-- The range of `P` is the global common kernel of all local terms. -/
theorem mem_range_groundProj_iff {v : (Λ → S) → 𝕜} :
    (∃ w, H.groundProj *ᵥ w = v) ↔ ∀ i, H.fullTerm i *ᵥ v = 0 := by
  rw [groundProj_def, H.mem_range_localGroundProj_iff Λ]
  simp [H.supp_subset]

/-- Absorption: if `B ⊆ C`, then `P_C * P_B = P_C`. -/
theorem localGroundProj_mul_of_subset {B C : Finset L} (hBC : B ⊆ C) :
    H.localGroundProj C * H.localGroundProj B = H.localGroundProj C := by
  rw [localGroundProj_def, localGroundProj_def]
  exact Finset.noncommProd_mul_noncommProd_of_subset_of_isIdempotentElem
    (indicesIn_mono hBC) H.fullKernelProj _ fun i _ =>
      (H.isStarProjection_fullKernelProj i).isIdempotentElem

/-- Absorption: if `B ⊆ C`, then `P_B * P_C = P_C`. -/
theorem mul_localGroundProj_of_subset {B C : Finset L} (hBC : B ⊆ C) :
    H.localGroundProj B * H.localGroundProj C = H.localGroundProj C := by
  rw [localGroundProj_def, localGroundProj_def]
  exact Finset.noncommProd_mul_noncommProd_of_subset_of_isIdempotentElem'
    (indicesIn_mono hBC) H.fullKernelProj _ fun i _ =>
      (H.isStarProjection_fullKernelProj i).isIdempotentElem

/-- Monotonicity: enlarging `B` decreases `P_B` in the Loewner order. -/
theorem localGroundProj_anti {B C : Finset L} (hBC : B ⊆ C) :
    H.localGroundProj C ≤ H.localGroundProj B := by
  rw [localGroundProj_def, localGroundProj_def]
  exact noncommProd_le_noncommProd_of_subset_of_isStarProjection (indicesIn_mono hBC)
    (fun i _ => H.isStarProjection_fullKernelProj i) _

@[simp]
theorem groundProj_mul_localGroundProj {B : Finset L} (hB : B ⊆ Λ) :
    H.groundProj * H.localGroundProj B = H.groundProj :=
  H.localGroundProj_mul_of_subset hB

@[simp]
theorem localGroundProj_mul_groundProj {B : Finset L} (hB : B ⊆ Λ) :
    H.localGroundProj B * H.groundProj = H.groundProj :=
  H.mul_localGroundProj_of_subset hB

/-- Any two local ground projectors commute. -/
theorem commute_localGroundProj (B C : Finset L) :
    Commute (H.localGroundProj B) (H.localGroundProj C) := by
  rw [localGroundProj_def, localGroundProj_def]
  exact Finset.noncommProd_commute _ _ _ _ fun i _ =>
    (Finset.noncommProd_commute _ _ _ _ fun j _ => H.commute_fullKernelProj i j).symm

/-- Every local ground projector commutes with every term. -/
theorem commute_localGroundProj_fullTerm (B : Finset L) (j : ι) :
    Commute (H.localGroundProj B) (H.fullTerm j) := by
  rw [localGroundProj_def]
  exact (Finset.noncommProd_commute _ _ _ _ fun i _ =>
    (H.commute_fullKernelProj_fullTerm i j).symm).symm

/-- Every local ground projector commutes with every local Hamiltonian. -/
theorem commute_localGroundProj_localHamiltonian (B C : Finset L) :
    Commute (H.localGroundProj B) (H.localHamiltonian C) :=
  Commute.sum_right _ _ _ fun j _ => H.commute_localGroundProj_fullTerm B j

/-- A local ground projector `P_B` commutes with every observable supported disjointly from `B`. -/
theorem commute_localGroundProj_inclusion_of_disjoint {B C : Finset L} (hB : B ⊆ Λ)
    (hC : C ⊆ Λ)
    (hd : Disjoint B C) (O : Matrix (C → S) (C → S) 𝕜) :
    Commute (H.localGroundProj B) (inclusion hC O) := by
  rw [← H.inclusion_localGroundProjOn hB]
  exact commute_inclusion_inclusion hB hC hd _ O

/-- A term supported in `B` is annihilated on the left by `P_B`. -/
theorem localGroundProj_mul_fullTerm_eq_zero {B : Finset L} {i : ι} (hi : supp i ⊆ B) :
    H.localGroundProj B * H.fullTerm i = 0 := by
  rw [localGroundProj_def,
    ← Finset.noncommProd_mul_of_mem_of_isIdempotentElem (mem_indicesIn.2 hi) H.fullKernelProj
      (fun a _ b _ _ => H.commute_fullKernelProj a b)
      (H.isStarProjection_fullKernelProj i).isIdempotentElem,
    Matrix.mul_assoc, H.fullKernelProj_mul_fullTerm_eq_zero i, Matrix.mul_zero]

/-- A term supported in `B` is annihilated on the right by `P_B`. -/
theorem fullTerm_mul_localGroundProj_eq_zero {B : Finset L} {i : ι} (hi : supp i ⊆ B) :
    H.fullTerm i * H.localGroundProj B = 0 := by
  rw [localGroundProj_def,
    ← Finset.mul_noncommProd_of_mem_of_isIdempotentElem (mem_indicesIn.2 hi) H.fullKernelProj
      (fun a _ b _ _ => H.commute_fullKernelProj a b)
      (H.isStarProjection_fullKernelProj i).isIdempotentElem,
    ← Matrix.mul_assoc, H.fullTerm_mul_fullKernelProj_eq_zero i, Matrix.zero_mul]

/-- The local projector Hamiltonian `∑_{supp i ⊆ B} Qᵢ` in `A_Λ`. -/
def localProjectorHamiltonian (B : Finset L) : Matrix (Λ → S) (Λ → S) 𝕜 :=
  ∑ i ∈ indicesIn supp B, H.fullExcitationProj i

theorem localProjectorHamiltonian_def (B : Finset L) :
    H.localProjectorHamiltonian B = ∑ i ∈ indicesIn supp B, H.fullExcitationProj i := (rfl)

/-- The global projector Hamiltonian `∑ᵢ Qᵢ` in `A_Λ`. -/
def projectorHamiltonian : Matrix (Λ → S) (Λ → S) 𝕜 := ∑ i, H.fullExcitationProj i

theorem projectorHamiltonian_def : H.projectorHamiltonian = ∑ i, H.fullExcitationProj i := (rfl)

@[simp]
theorem localProjectorHamiltonian_ambient :
    H.localProjectorHamiltonian Λ = H.projectorHamiltonian := by
  rw [localProjectorHamiltonian_def, H.indicesIn_ambient, projectorHamiltonian_def]

/-- `∑_{supp i ⊆ B} Qᵢ ≤ H_B`. -/
theorem localProjectorHamiltonian_le_localHamiltonian (B : Finset L) :
    H.localProjectorHamiltonian B ≤ H.localHamiltonian B :=
  Finset.sum_le_sum fun i _ => H.fullExcitationProj_le_fullTerm i

/-- `∑ᵢ Qᵢ ≤ H₀`. -/
theorem projectorHamiltonian_le_hamiltonian : H.projectorHamiltonian ≤ H.hamiltonian :=
  Finset.sum_le_sum fun i _ => H.fullExcitationProj_le_fullTerm i

/-- `1 - P_B ≤ ∑_{supp i ⊆ B} Qᵢ`. -/
theorem one_sub_localGroundProj_le_localProjectorHamiltonian (B : Finset L) :
    1 - H.localGroundProj B ≤ H.localProjectorHamiltonian B := by
  rw [localGroundProj_def, localProjectorHamiltonian_def]
  simp_rw [H.fullExcitationProj_eq_one_sub]
  exact one_sub_noncommProd_le_sum_one_sub_of_isStarProjection
    (fun i _ => H.isStarProjection_fullKernelProj i) _

/-- `1 - P_B ≤ H_B`. -/
theorem one_sub_localGroundProj_le_localHamiltonian (B : Finset L) :
    1 - H.localGroundProj B ≤ H.localHamiltonian B :=
  (H.one_sub_localGroundProj_le_localProjectorHamiltonian B).trans
    (H.localProjectorHamiltonian_le_localHamiltonian B)

/-- `1 - P ≤ H₀`, giving a constant gap of at least `1` above zero. -/
theorem one_sub_groundProj_le_hamiltonian : 1 - H.groundProj ≤ H.hamiltonian := by
  rw [groundProj_def, ← H.localHamiltonian_ambient]
  exact H.one_sub_localGroundProj_le_localHamiltonian Λ

/-- Every real eigenvalue of `H_B` is either `0` or at least `1`. -/
theorem spectrum_localHamiltonian_eq_zero_or_one_le (B : Finset L) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (H.localHamiltonian B)) : μ = 0 ∨ 1 ≤ μ :=
  spectrum_sum_eq_zero_or_one_le
    (fun i _ => H.posSemidef_fullTerm i)
    (fun i _ j _ _ => H.commute_fullTerm i j)
    (fun i _ => H.le_mul_self_fullTerm i) hμ

/-- Every real eigenvalue of `H₀` is either `0` or at least `1`. -/
theorem spectrum_hamiltonian_eq_zero_or_one_le {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ H.hamiltonian) : μ = 0 ∨ 1 ≤ μ := by
  rw [← H.localHamiltonian_ambient] at hμ
  exact H.spectrum_localHamiltonian_eq_zero_or_one_le Λ hμ

/-- Frustration-freeness: `P ≠ 0` iff `0` lies in the real spectrum of `H₀`. -/
theorem groundProj_ne_zero_iff_zero_mem_spectrum :
    H.groundProj ≠ 0 ↔ (0 : ℝ) ∈ spectrum ℝ H.hamiltonian := by
  rw [H.groundProj_eq_eigenspaceProjection,
    H.isHermitian_hamiltonian.eigenspaceProjection_zero_ne_zero_iff]

/-- Frustration-freeness: `P ≠ 0` iff there is a nonzero vector in the global common kernel of
all local terms. -/
theorem groundProj_ne_zero_iff_exists_common_kernel :
    H.groundProj ≠ 0 ↔
      ∃ v : (Λ → S) → 𝕜, v ≠ 0 ∧ ∀ i, H.fullTerm i *ᵥ v = 0 := by
  constructor
  · intro hne
    have h0 : ∃ w, H.groundProj *ᵥ w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext σ τ
      have := congrFun (hall (Pi.single τ 1)) σ
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    obtain ⟨w, hw⟩ := h0
    refine ⟨H.groundProj *ᵥ w, hw, H.mem_range_groundProj_iff.1 ⟨w, rfl⟩⟩
  · rintro ⟨v, hv, hker⟩ hP0
    have hfix := H.groundProj_mulVec_eq_self_iff.2 hker
    rw [hP0, zero_mulVec] at hfix
    exact hv hfix.symm

/-- The associated projector Hamiltonian obtained by replacing each term `Gᵢ` with its excitation
projector `Qᵢ = 1 - Pᵢ`. -/
def toProjectorHamiltonian : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp where
  supp_subset' := H.supp_subset
  term := H.termExcitationProj
  posSemidef' i := (H.isStarProjection_termExcitationProj i).nonneg.posSemidef
  le_mul_self' i := by
    rw [(H.isStarProjection_termExcitationProj i).isIdempotentElem.eq]
  commute' i j := by
    rw [← fullExcitationProj_def, ← fullExcitationProj_def]
    exact H.commute_fullExcitationProj i j

omit [Fintype ι] in
@[simp]
theorem toProjectorHamiltonian_term (i : ι) :
    H.toProjectorHamiltonian.term i = H.termExcitationProj i := (rfl)

omit [Fintype ι] in
@[simp]
theorem toProjectorHamiltonian_fullTerm (i : ι) :
    H.toProjectorHamiltonian.fullTerm i = H.fullExcitationProj i := (rfl)

@[simp]
theorem toProjectorHamiltonian_localHamiltonian (B : Finset L) :
    H.toProjectorHamiltonian.localHamiltonian B = H.localProjectorHamiltonian B := (rfl)

@[simp]
theorem toProjectorHamiltonian_hamiltonian :
    H.toProjectorHamiltonian.hamiltonian = H.projectorHamiltonian := (rfl)

@[simp]
theorem toProjectorHamiltonian_localGroundProj (B : Finset L) :
    H.toProjectorHamiltonian.localGroundProj B = H.localGroundProj B := by
  rw [localGroundProj_def, localGroundProj_def]
  refine Finset.noncommProd_congr rfl (fun i _ => ?_) _
  rw [fullKernelProj_eq_cfc, toProjectorHamiltonian_fullTerm,
    (H.isStarProjection_fullExcitationProj i).cfc_indicator_zero,
    H.fullExcitationProj_eq_one_sub, sub_sub_cancel, H.fullKernelProj_eq_cfc]

@[simp]
theorem toProjectorHamiltonian_groundProj :
    H.toProjectorHamiltonian.groundProj = H.groundProj :=
  H.toProjectorHamiltonian_localGroundProj Λ

/-- Every real eigenvalue of the local projector Hamiltonian `∑_{supp i ⊆ B} Qᵢ` is a natural
number at most the number of terms supported in `B`. -/
theorem spectrum_localProjectorHamiltonian_nat (B : Finset L) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (H.localProjectorHamiltonian B)) :
    ∃ k : ℕ, k ≤ (indicesIn supp B).card ∧ μ = k :=
  spectrum_sum_isStarProjection (fun i _ => H.isStarProjection_fullExcitationProj i)
    (fun i _ j _ _ => H.commute_fullExcitationProj i j) hμ

/-- Every real eigenvalue of the global projector Hamiltonian `∑ᵢ Qᵢ` is a natural number at
most `Fintype.card ι`. -/
theorem spectrum_projectorHamiltonian_nat {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ H.projectorHamiltonian) :
    ∃ k : ℕ, k ≤ Fintype.card ι ∧ μ = k := by
  rw [← H.localProjectorHamiltonian_ambient] at hμ
  obtain ⟨k, hk, hμk⟩ := H.spectrum_localProjectorHamiltonian_nat Λ hμ
  exact ⟨k, by simpa [H.indicesIn_ambient] using hk, hμk⟩

/-- If every term `Gᵢ` is a star projection, then `H₀` equals its projector Hamiltonian. -/
theorem hamiltonian_eq_projectorHamiltonian_of_isStarProjection
    (hproj : ∀ i, IsStarProjection (H.term i)) :
    H.hamiltonian = H.projectorHamiltonian := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fullExcitationProj_def, termExcitationProj_def, termKernelProj_def,
    (hproj i).cfc_indicator_zero, sub_sub_cancel, fullTerm_def]

/-- If every term `Gᵢ` is a star projection, every real eigenvalue of `H₀` is a natural number
at most `Fintype.card ι`. -/
theorem spectrum_hamiltonian_nat_of_isStarProjection
    (hproj : ∀ i, IsStarProjection (H.term i)) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ H.hamiltonian) :
    ∃ k : ℕ, k ≤ Fintype.card ι ∧ μ = k := by
  rw [H.hamiltonian_eq_projectorHamiltonian_of_isStarProjection hproj] at hμ
  exact H.spectrum_projectorHamiltonian_nat hμ

end LocalAndGlobal

section CoarseGrain

variable {L L' B S R 𝕜 ι : Type*} [DecidableEq L] [DecidableEq L'] [Fintype B] [DecidableEq B]
  [Fintype S] [DecidableEq S] {Λ : Finset L} {Λ' : Finset L'}

/-- Reorganize configurations on `Λ` along a site-blocking equivalence `e : Λ ≃ Λ' × B`. -/
def coarseGrainConfigEquiv (e : Λ ≃ Λ' × B) : (Λ → S) ≃ (Λ' → (B → S)) :=
  (Equiv.arrowCongr e (.refl S)).trans (Equiv.curry Λ' B S)

omit [DecidableEq L] [DecidableEq L'] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] in
@[simp]
theorem coarseGrainConfigEquiv_apply (e : Λ ≃ Λ' × B) (σ : Λ → S) (x' : Λ') (b : B) :
    coarseGrainConfigEquiv e σ x' b = σ (e.symm (x', b)) := (rfl)

omit [DecidableEq L] [DecidableEq L'] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] in
@[simp]
theorem coarseGrainConfigEquiv_symm_apply (e : Λ ≃ Λ' × B) (τ : Λ' → (B → S)) (x : Λ) :
    (coarseGrainConfigEquiv e).symm τ x = τ (e x).1 (e x).2 := (rfl)

omit [DecidableEq S] in
/-- The `⋆`-algebra isomorphism between local algebras induced by blocking sites along
`e : Λ ≃ Λ' × B`. -/
def coarseGrainEquiv [CommSemiring R] [StarRing R] (e : Λ ≃ Λ' × B) :
    Matrix (Λ → S) (Λ → S) R ≃⋆ₐ[R] Matrix (Λ' → (B → S)) (Λ' → (B → S)) R :=
  Matrix.reindexStarAlgEquiv R R (coarseGrainConfigEquiv (S := S) e)

omit [DecidableEq S] in
@[simp]
theorem coarseGrainEquiv_apply [CommSemiring R] [StarRing R] (e : Λ ≃ Λ' × B)
    (M : Matrix (Λ → S) (Λ → S) R) (σ τ : Λ' → (B → S)) :
    coarseGrainEquiv e M σ τ =
      M ((coarseGrainConfigEquiv e).symm σ) ((coarseGrainConfigEquiv e).symm τ) := (rfl)

omit [DecidableEq S] in
theorem posSemidef_coarseGrainEquiv [CommRing R] [PartialOrder R] [StarRing R]
    (e : Λ ≃ Λ' × B) {M : Matrix (Λ → S) (Λ → S) R} (hM : M.PosSemidef) :
    (coarseGrainEquiv e M).PosSemidef :=
  hM.submatrix _

omit [DecidableEq S] in
theorem coarseGrainEquiv_mono [RCLike 𝕜] (e : Λ ≃ Λ' × B)
    {M N : Matrix (Λ → S) (Λ → S) 𝕜} (h : M ≤ N) :
    coarseGrainEquiv e M ≤ coarseGrainEquiv e N := by
  rw [Matrix.le_iff] at h ⊢
  rw [← map_sub]
  exact posSemidef_coarseGrainEquiv e h

@[simp]
theorem cfc_coarseGrainEquiv [RCLike 𝕜] (e : Λ ≃ Λ' × B) (f : ℝ → ℝ)
    (M : Matrix (Λ → S) (Λ → S) 𝕜) :
    cfc f (coarseGrainEquiv e M) = coarseGrainEquiv e (cfc f M) :=
  cfc_reindex (coarseGrainConfigEquiv e) f M

@[simp]
theorem spectrum_coarseGrainEquiv [RCLike 𝕜] (e : Λ ≃ Λ' × B)
    (M : Matrix (Λ → S) (Λ → S) 𝕜) :
    spectrum ℝ (coarseGrainEquiv e M) = spectrum ℝ M := by
  let eqv := reindexAlgEquiv ℝ 𝕜 (coarseGrainConfigEquiv (S := S) e)
  exact AlgEquiv.spectrum_eq eqv M

/-- Map an observable supported on `A ⊆ Λ` into the algebra of a coarse-grained region
`A' ⊆ Λ'` containing the block image of `A`, acting as the identity on unused sites in the
blocks of `A'`. -/
def coarseGrainLocal [CommSemiring R] [StarRing R] (e : Λ ≃ Λ' × B)
    {A : Finset L} {A' : Finset L'} (hA : A ⊆ Λ) (hA' : A' ⊆ Λ')
    (hmap : ∀ x : Λ, (x : L) ∈ A → ((e x).1 : L') ∈ A') :
    Matrix (A → S) (A → S) R →⋆ₐ[R] Matrix (A' → (B → S)) (A' → (B → S)) R :=
  let Ablock : Finset L := Λ.filter fun x => ∃ hx : x ∈ Λ, ((e ⟨x, hx⟩).1 : L') ∈ A'
  have hAAb : A ⊆ Ablock := fun x hx =>
    Finset.mem_filter.2 ⟨hA hx, hA hx, hmap ⟨x, hA hx⟩ hx⟩
  let eqv : (Ablock → S) ≃ (A' → (B → S)) :=
    { toFun := fun σ x' b =>
        let y := e.symm (⟨x'.val, hA' x'.property⟩, b)
        σ ⟨y.val, Finset.mem_filter.2 ⟨y.property, y.property, by simp [y, x'.property]⟩⟩
      invFun := fun τ y =>
        let hy : (y.val : L) ∈ Λ ∧ ∃ h : (y.val : L) ∈ Λ, ((e ⟨y.val, h⟩).1 : L') ∈ A' :=
          Finset.mem_filter.1 y.property
        τ ⟨(e ⟨y.val, hy.left⟩).1.val, hy.right.choose_spec⟩ (e ⟨y.val, hy.left⟩).2
      left_inv := fun σ => by ext ⟨x, hx⟩; simp
      right_inv := fun τ => by ext x' b; simp }
  (Matrix.reindexStarAlgEquiv R R eqv).toStarAlgHom.comp (inclusion hAAb)

omit [DecidableEq L] [DecidableEq L'] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] in
/-- Agreement off `A` under a site-blocking equivalence splits into agreement off the block
support `A'` and agreement on the unused sites inside `A'`. -/
private theorem coarseGrainLocal_agree_iff (e : Λ ≃ Λ' × B)
    {A : Finset L} {A' : Finset L'}
    (hmap : ∀ x : Λ, (x : L) ∈ A → ((e x).1 : L') ∈ A')
    (σ τ : Λ' → (B → S)) :
    ((∀ x' : Λ', (x' : L') ∉ A' → σ x' = τ x') ∧
      ∀ y : Λ, ((e y).1 : L') ∈ A' → (y : L) ∉ A →
        σ (e y).1 (e y).2 = τ (e y).1 (e y).2) ↔
      ∀ y : Λ, (y : L) ∉ A → σ (e y).1 (e y).2 = τ (e y).1 (e y).2 := by
  constructor
  · rintro ⟨h1, h2⟩ y hyA
    by_cases hyA' : ((e y).1 : L') ∈ A'
    · exact h2 y hyA' hyA
    · exact congrFun (h1 (e y).1 hyA') (e y).2
  · intro h
    refine ⟨fun x' hx' => funext fun b => ?_, fun y _ hyA => h y hyA⟩
    have hnotA : ((e.symm (x', b)).val : L) ∉ A := fun hmem =>
      hx' (by simpa using hmap (e.symm (x', b)) hmem)
    simpa using h (e.symm (x', b)) hnotA

/-- `coarseGrainLocal` commutes with `QuantumSpin.inclusion` into the ambient lattice. -/
theorem inclusion_coarseGrainLocal [CommSemiring R] [StarRing R] (e : Λ ≃ Λ' × B)
    {A : Finset L} {A' : Finset L'} (hA : A ⊆ Λ) (hA' : A' ⊆ Λ')
    (hmap : ∀ x : Λ, (x : L) ∈ A → ((e x).1 : L') ∈ A')
    (O : Matrix (A → S) (A → S) R) :
    inclusion hA' (coarseGrainLocal e hA hA' hmap O) = coarseGrainEquiv e (inclusion hA O) := by
  ext σ τ
  simp only [inclusion_apply, coarseGrainEquiv_apply, coarseGrainLocal, StarAlgHom.comp_apply,
    StarAlgEquiv.toStarAlgHom_apply, coe_reindexStarAlgEquiv, reindex_apply, submatrix_apply,
    coarseGrainConfigEquiv_symm_apply]
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  refine Iff.trans (and_congr_right fun _ => ?_) (coarseGrainLocal_agree_iff e hmap σ τ)
  constructor
  · intro h2 y hyA' hyA
    exact h2 ⟨y.val, Finset.mem_filter.2 ⟨y.property, y.property, hyA'⟩⟩ hyA
  · intro h2 i hi
    have hi' := Finset.mem_filter.1 i.property
    exact h2 ⟨i.val, hi'.left⟩ hi'.right.choose_spec hi

/-- `coarseGrainLocal` preserves positive semidefiniteness (no nonemptiness hypothesis on `S`). -/
theorem posSemidef_coarseGrainLocal [CommRing R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    (e : Λ ≃ Λ' × B) {A : Finset L} {A' : Finset L'} (hA : A ⊆ Λ) (hA' : A' ⊆ Λ')
    (hmap : ∀ x : Λ, (x : L) ∈ A → ((e x).1 : L') ∈ A')
    {O : Matrix (A → S) (A → S) R} (hO : O.PosSemidef) :
    (coarseGrainLocal e hA hA' hmap O).PosSemidef := by
  unfold coarseGrainLocal
  exact (posSemidef_inclusion _ hO).submatrix _

/-- `coarseGrainLocal` is monotone for the Loewner order (no nonemptiness hypothesis on `S`). -/
theorem coarseGrainLocal_mono [RCLike 𝕜] (e : Λ ≃ Λ' × B)
    {A : Finset L} {A' : Finset L'} (hA : A ⊆ Λ) (hA' : A' ⊆ Λ')
    (hmap : ∀ x : Λ, (x : L) ∈ A → ((e x).1 : L') ∈ A')
    {O₁ O₂ : Matrix (A → S) (A → S) 𝕜} (hO : O₁ ≤ O₂) :
    coarseGrainLocal e hA hA' hmap O₁ ≤ coarseGrainLocal e hA hA' hmap O₂ := by
  rw [Matrix.le_iff] at hO ⊢
  rw [← map_sub]
  exact posSemidef_coarseGrainLocal e hA hA' hmap hO

/-- Coarse-grain a commuting local Hamiltonian along a site-blocking equivalence
`e : Λ ≃ Λ' × B`, with each term `supp i` assigned to a coarse-grained support `supp' i ⊆ Λ'`
containing its block image. -/
def coarseGrain [RCLike 𝕜] (H : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp)
    (e : Λ ≃ Λ' × B) (supp' : ι → Finset L') (hsupp' : ∀ i, supp' i ⊆ Λ')
    (hmap : ∀ i (x : Λ), (x : L) ∈ supp i → ((e x).1 : L') ∈ supp' i) :
    CommutingLocalHamiltonian (S := B → S) (𝕜 := 𝕜) Λ' supp' where
  supp_subset' := hsupp'
  term i := coarseGrainLocal e (H.supp_subset i) (hsupp' i) (hmap i) (H.term i)
  posSemidef' i := posSemidef_coarseGrainLocal e (H.supp_subset i) (hsupp' i) (hmap i)
    (H.posSemidef i)
  le_mul_self' i := by
    rw [← map_mul]
    exact coarseGrainLocal_mono e (H.supp_subset i) (hsupp' i) (hmap i) (H.le_mul_self i)
  commute' i j := by
    rw [inclusion_coarseGrainLocal, inclusion_coarseGrainLocal]
    exact (H.commute_fullTerm i j).map (coarseGrainEquiv e)

@[simp]
theorem fullTerm_coarseGrain [RCLike 𝕜]
    (H : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp)
    (e : Λ ≃ Λ' × B) (supp' : ι → Finset L') (hsupp' : ∀ i, supp' i ⊆ Λ')
    (hmap : ∀ i (x : Λ), (x : L) ∈ supp i → ((e x).1 : L') ∈ supp' i) (i : ι) :
    (H.coarseGrain e supp' hsupp' hmap).fullTerm i = coarseGrainEquiv e (H.fullTerm i) :=
  inclusion_coarseGrainLocal e (H.supp_subset i) (hsupp' i) (hmap i) (H.term i)

@[simp]
theorem hamiltonian_coarseGrain [RCLike 𝕜] [Fintype ι]
    (H : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp)
    (e : Λ ≃ Λ' × B) (supp' : ι → Finset L') (hsupp' : ∀ i, supp' i ⊆ Λ')
    (hmap : ∀ i (x : Λ), (x : L) ∈ supp i → ((e x).1 : L') ∈ supp' i) :
    (H.coarseGrain e supp' hsupp' hmap).hamiltonian = coarseGrainEquiv e H.hamiltonian := by
  simp [hamiltonian_def, map_sum]

@[simp]
theorem groundProj_coarseGrain [RCLike 𝕜] [Fintype ι]
    (H : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp)
    (e : Λ ≃ Λ' × B) (supp' : ι → Finset L') (hsupp' : ∀ i, supp' i ⊆ Λ')
    (hmap : ∀ i (x : Λ), (x : L) ∈ supp i → ((e x).1 : L') ∈ supp' i) :
    (H.coarseGrain e supp' hsupp' hmap).groundProj = coarseGrainEquiv e H.groundProj := by
  rw [groundProj_eq_cfc, groundProj_eq_cfc, hamiltonian_coarseGrain, cfc_coarseGrainEquiv]

theorem spectrum_hamiltonian_coarseGrain [RCLike 𝕜] [Fintype ι]
    (H : CommutingLocalHamiltonian (S := S) (𝕜 := 𝕜) Λ supp)
    (e : Λ ≃ Λ' × B) (supp' : ι → Finset L') (hsupp' : ∀ i, supp' i ⊆ Λ')
    (hmap : ∀ i (x : Λ), (x : L) ∈ supp i → ((e x).1 : L') ∈ supp' i) :
    spectrum ℝ (H.coarseGrain e supp' hsupp' hmap).hamiltonian = spectrum ℝ H.hamiltonian := by
  rw [hamiltonian_coarseGrain, spectrum_coarseGrainEquiv]

end CoarseGrain

end CommutingLocalHamiltonian

private def witnessTerm {𝕜 : Type*} [RCLike 𝕜] :
    Matrix (({0} : Finset (Fin 2)) → Bool) (({0} : Finset (Fin 2)) → Bool) 𝕜 :=
  diagonal fun σ => if σ ⟨0, Finset.mem_singleton_self 0⟩ then ((3 / 2 : ℝ) : 𝕜) else 0

private theorem witnessTerm_posSemidef {𝕜 : Type*} [RCLike 𝕜] :
    (witnessTerm (𝕜 := 𝕜)).PosSemidef :=
  PosSemidef.diagonal fun σ => by
    by_cases hσ : σ ⟨0, Finset.mem_singleton_self 0⟩
    · simp only [hσ, ↓reduceIte]; exact RCLike.ofReal_nonneg.2 (by norm_num)
    · simp [hσ]

private theorem witnessTerm_le_mul_self {𝕜 : Type*} [RCLike 𝕜] :
    witnessTerm (𝕜 := 𝕜) ≤ witnessTerm (𝕜 := 𝕜) * witnessTerm (𝕜 := 𝕜) := by
  rw [Matrix.le_iff]
  have heq : witnessTerm (𝕜 := 𝕜) * witnessTerm - witnessTerm = diagonal fun σ =>
      if σ ⟨0, Finset.mem_singleton_self 0⟩ then ((3 / 4 : ℝ) : 𝕜) else 0 := by
    ext σ τ
    by_cases hστ : σ = τ
    · subst hστ
      by_cases hσ : σ ⟨0, Finset.mem_singleton_self 0⟩
      · have hσ' : σ ⟨0, Finset.mem_singleton_self 0⟩ = true := hσ
        simp only [witnessTerm, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.sub_apply, hσ',
          ↓reduceIte]
        rw [← RCLike.ofReal_mul, ← RCLike.ofReal_sub]
        norm_num
      · simp [witnessTerm, hσ]
    · simp [witnessTerm, hστ]
  rw [heq]
  refine PosSemidef.diagonal fun σ => ?_
  by_cases hσ : σ ⟨0, Finset.mem_singleton_self 0⟩
  · simp only [hσ, ↓reduceIte]; exact RCLike.ofReal_nonneg.2 (by norm_num)
  · simp [hσ]

private theorem witnessTerm_ground_mulVec_eq_zero {𝕜 : Type*} [RCLike 𝕜] :
    inclusion (S := Bool) (R := 𝕜) (Λ := ({0} : Finset (Fin 2))) (Λ' := Finset.univ)
      (Finset.subset_univ _) witnessTerm *ᵥ Pi.single (fun _ => false) 1 = 0 := by
  ext σ
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inclusion_apply, Pi.zero_apply]
  by_cases h1 : ∀ i : Finset.univ, (i : Fin 2) ∉ ({0} : Finset (Fin 2)) → σ i = false
  · rw [ite_eq_left h1]; dsimp only [witnessTerm]; rw [diagonal_apply]
    by_cases h2 : Finset.restrict₂ (π := fun _ => Bool) (Finset.subset_univ ({0} : Finset (Fin 2)))
        σ = Finset.restrict₂ (π := fun _ => Bool) (Finset.subset_univ ({0} : Finset (Fin 2)))
          (fun _ => false)
    · rw [ite_eq_left h2]
      have h0 := congrFun h2 ⟨0, Finset.mem_singleton_self 0⟩
      simp at h0; simp [h0]
    · exact ite_eq_right h2
  · exact ite_eq_right h1

/-- A concrete frustration-free two-site commuting local Hamiltonian with a single non-idempotent
term whose Hamiltonian has the non-integral eigenvalue `3 / 2`. -/
theorem exists_commutingLocalHamiltonian_not_isIdempotentElem {𝕜 : Type*} [RCLike 𝕜] :
    ∃ H : CommutingLocalHamiltonian (L := Fin 2) (S := Bool) (𝕜 := 𝕜)
        (Finset.univ : Finset (Fin 2)) (fun _ : Unit => ({0} : Finset (Fin 2))),
      H.groundProj ≠ 0 ∧ ¬IsIdempotentElem (H.term ()) ∧
        (3 / 2 : ℝ) ∈ spectrum ℝ H.hamiltonian ∧ ∀ k : ℕ, (3 / 2 : ℝ) ≠ k := by
  let H : CommutingLocalHamiltonian (S := Bool) (𝕜 := 𝕜) Finset.univ
      (fun _ : Unit => ({0} : Finset (Fin 2))) :=
    { supp_subset' := fun _ => Finset.subset_univ _
      term := fun _ => witnessTerm
      posSemidef' := fun _ => witnessTerm_posSemidef
      le_mul_self' := fun _ => witnessTerm_le_mul_self
      commute' := fun _ _ => Commute.refl _ }
  have hnot_idem : ¬IsIdempotentElem (H.term ()) := by
    intro hid
    have h := congr_fun₂ hid.eq (fun _ => true) (fun _ => true)
    simp only [H, witnessTerm, diagonal_mul_diagonal, diagonal_apply_eq, ↓reduceIte] at h
    have h0 : (((3 / 2 : ℝ) * (3 / 2) - 3 / 2 : ℝ) : 𝕜) = 0 := by
      rw [RCLike.ofReal_sub, RCLike.ofReal_mul]; exact sub_eq_zero.2 h
    have hreal := RCLike.ofReal_eq_zero.1 h0
    norm_num at hreal
  have hground : H.groundProj ≠ 0 :=
    H.groundProj_ne_zero_iff_exists_common_kernel.2
      ⟨Pi.single (fun _ => false) 1, fun h0 => by simpa using congrFun h0 (fun _ => false),
        fun _ => witnessTerm_ground_mulVec_eq_zero⟩
  have hmem : (3 / 2 : ℝ) ∈ spectrum ℝ H.hamiltonian := by
    have hham : H.hamiltonian = H.fullTerm () := by simp [CommutingLocalHamiltonian.hamiltonian_def]
    rw [hham, CommutingLocalHamiltonian.fullTerm_def,
      spectrum_inclusion (H.supp_subset ()) (H.isHermitian ())]
    dsimp only [H, witnessTerm]
    rw [← spectrum.algebraMap_mem_iff 𝕜, spectrum_diagonal]
    exact ⟨fun _ => true, by simp [RCLike.algebraMap_eq_ofReal]⟩
  have hnonnat : ∀ k : ℕ, (3 / 2 : ℝ) ≠ k := fun k hk => by
    have h2 : (3 : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (k : ℝ))
    omega
  exact ⟨H, hground, hnot_idem, hmem, hnonnat⟩

end TauCeti.QuantumSpin
