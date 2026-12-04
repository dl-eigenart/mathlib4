/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals of matrix-valued functions

Mathlib has no global norm on matrices. For the `L²` operator norm, available as a scoped instance,
the Bochner integral of an integrable matrix-valued function is the matrix of entrywise integrals,
integrability can be checked entrywise, and integrals preserve positive semidefiniteness.

## Main results

* `Matrix.integral_apply_l2Op`: `(∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ`.
* `Matrix.integral_eq_of_l2Op`: `∫ x, f x ∂μ = of fun i j ↦ ∫ x, f x i j ∂μ`.
* `Matrix.integrable_iff_entries_l2Op`: integrability is entrywise.
* `Matrix.PosSemidef.integral`: integrals preserve positive semidefiniteness.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexOrder

namespace Matrix

variable {X m n 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype m] [Fintype n]
  [RCLike 𝕜]

section L2Op

open scoped Matrix.Norms.L2Operator

/-- For the `L²` operator norm, the entries of the integral are the integrals of the entries. -/
lemma integral_apply_l2Op [DecidableEq n] {f : X → Matrix m n 𝕜} (hf : Integrable f μ)
    (i : m) (j : n) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ :=
  ((LinearMap.toContinuousLinearMap (entryLinearMap 𝕜 𝕜 i j)).integral_comp_comm hf).symm

/-- For the `L²` operator norm, the integral is the matrix of entrywise integrals, is the matrix of
entrywise integrals. -/
lemma integral_eq_of_l2Op [DecidableEq n] {f : X → Matrix m n 𝕜} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = of fun i j => ∫ x, f x i j ∂μ := by
  ext i j
  exact integral_apply_l2Op hf i j

/-- For the `L²` operator norm, a matrix-valued function is integrable iff its entries are. -/
lemma integrable_iff_entries_l2Op [DecidableEq n] {f : X → Matrix m n 𝕜} :
    Integrable f μ ↔ ∀ i j, Integrable (fun x => f x i j) μ := by
  classical
  refine ⟨fun hf i j => ?_, fun h => ?_⟩
  · exact (LinearMap.toContinuousLinearMap (entryLinearMap 𝕜 𝕜 i j)).integrable_comp hf
  · have e : f = fun x => ∑ i, ∑ j, f x i j • single i j (1 : 𝕜) := by
      funext x
      conv_lhs => rw [matrix_eq_sum_single (f x)]
      simp [smul_single]
    rw [e]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (h i j).smul_const _

/-- The integral of an almost everywhere positive semidefinite matrix-valued function is positive
semidefinite. -/
lemma PosSemidef.integral [DecidableEq n] {f : X → Matrix n n 𝕜} (hf : Integrable f μ)
    (hpos : ∀ᵐ x ∂μ, (f x).PosSemidef) : (∫ x, f x ∂μ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    rw [conjTranspose_apply, integral_apply_l2Op hf, integral_apply_l2Op hf, RCLike.star_def,
      ← integral_conj]
    refine integral_congr_ae (hpos.mono fun x hx => ?_)
    simpa using congrFun (congrFun hx.isHermitian.eq i) j
  · let L : Matrix n n 𝕜 →L[𝕜] 𝕜 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => star v ⬝ᵥ M *ᵥ v
          map_add' := fun M N => by simp [add_mulVec, dotProduct_add]
          map_smul' := fun c M => by simp [smul_mulVec, dotProduct_smul] }
    have hL : star v ⬝ᵥ (∫ x, f x ∂μ) *ᵥ v = ∫ x, star v ⬝ᵥ f x *ᵥ v ∂μ :=
      (L.integral_comp_comm hf).symm
    have hg : Integrable (fun x => star v ⬝ᵥ f x *ᵥ v) μ := L.integrable_comp hf
    have hnn : ∀ᵐ x ∂μ, 0 ≤ star v ⬝ᵥ f x *ᵥ v :=
      hpos.mono fun x hx => hx.dotProduct_mulVec_nonneg v
    rw [hL, RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · rw [← integral_re hg]
      exact integral_nonneg_of_ae (hnn.mono fun x hx => (RCLike.nonneg_iff.mp hx).1)
    · rw [← integral_im hg]
      exact integral_eq_zero_of_ae (hnn.mono fun x hx => (RCLike.nonneg_iff.mp hx).2)

end L2Op

end Matrix
