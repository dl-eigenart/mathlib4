/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# The Moore–Penrose pseudo-inverse of a matrix

For a Hermitian matrix `A = U diag(λ) Uᴴ` over `𝕜 = ℝ` or `ℂ`, the pseudo-inverse
`Matrix.hermitianPinv A = U diag(λ⁻¹) Uᴴ` (with `0⁻¹ = 0`) is defined through the continuous
functional calculus. For a rectangular matrix, `Matrix.pinv A = (Aᴴ A)⁺ Aᴴ` is the Moore–Penrose
inverse.

## Main results

* `Matrix.mul_pinv_mul`, `Matrix.pinv_mul_mul`, `Matrix.isHermitian_mul_pinv`,
  `Matrix.isHermitian_pinv_mul`: the four Penrose conditions.
* `Matrix.eq_pinv_of_penrose`: the Penrose conditions characterize `pinv A`.
* `Matrix.IsHermitian.pinv_eq_hermitianPinv`: both definitions agree on Hermitian matrices.
* `Matrix.PosSemidef.fromBlocks₂₂_iff_hermitianPinv`: Albert's criterion for positive
  semidefiniteness of a block matrix in terms of the pseudo-inverse.

## References

* [R. Penrose, *A generalized inverse for matrices*][Penrose1955]
* [A. Albert, *Conditions for positive and nonnegative definiteness in terms of
  pseudoinverses*][Albert1969]
-/

@[expose] public section

open scoped ComplexOrder

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The pseudo-inverse of a Hermitian matrix through the continuous functional calculus: for
`A = U diag(λ) Uᴴ` it is `U diag(λ⁻¹) Uᴴ`, with `0⁻¹ = 0`. It is `0` if `A` is not Hermitian. -/
noncomputable def hermitianPinv (A : Matrix n n 𝕜) : Matrix n n 𝕜 := cfc (·⁻¹ : ℝ → ℝ) A

/-- The pseudo-inverse of a matrix is Hermitian. -/
lemma isHermitian_hermitianPinv (A : Matrix n n 𝕜) : (hermitianPinv A).IsHermitian :=
  (cfc_predicate _ A : IsSelfAdjoint _)

/-- A matrix commutes with its pseudo-inverse. -/
lemma commute_hermitianPinv (A : Matrix n n 𝕜) : Commute A (hermitianPinv A) := by
  by_cases hA : IsSelfAdjoint A
  · simpa [hermitianPinv, cfc_id' ℝ A] using cfc_commute_cfc (fun x : ℝ => x) (·⁻¹) A
  · simp [hermitianPinv, cfc_apply_of_not_predicate A hA]

/-- `A A⁺ A = A` for a Hermitian matrix `A`. -/
lemma IsHermitian.mul_hermitianPinv_mul {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A * hermitianPinv A * A = A := by
  have hf := (Matrix.finite_real_spectrum (A := A))
  have hs := hA.isSelfAdjoint
  calc A * hermitianPinv A * A = cfc (fun x : ℝ => x * x⁻¹ * x) A := by
        rw [cfc_mul _ (fun x => x) A (hf.continuousOn _) (hf.continuousOn _),
          cfc_mul (fun x : ℝ => x) _ A (hf.continuousOn _) (hf.continuousOn _), cfc_id' ℝ A,
          hermitianPinv]
    _ = cfc (fun x : ℝ => x) A := cfc_congr fun x _ => by by_cases hx : x = 0 <;> simp [hx]
    _ = A := cfc_id' ℝ A

/-- `A⁺ A A⁺ = A⁺` for a Hermitian matrix `A`. -/
lemma IsHermitian.hermitianPinv_mul_mul {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hermitianPinv A * A * hermitianPinv A = hermitianPinv A := by
  have hf := (Matrix.finite_real_spectrum (A := A))
  have hs := hA.isSelfAdjoint
  calc hermitianPinv A * A * hermitianPinv A = cfc (fun x : ℝ => x⁻¹ * x * x⁻¹) A := by
        rw [cfc_mul _ (fun x => x⁻¹) A (hf.continuousOn _) (hf.continuousOn _),
          cfc_mul (fun x : ℝ => x⁻¹) _ A (hf.continuousOn _) (hf.continuousOn _), cfc_id' ℝ A,
          hermitianPinv]
    _ = hermitianPinv A := cfc_congr fun x _ => by by_cases hx : x = 0 <;> simp [hx]

variable [Fintype m]

/-- The **Moore–Penrose inverse** `A⁺ = (Aᴴ A)⁺ Aᴴ`, built from the pseudo-inverse of the
Hermitian matrix `Aᴴ A`. -/
noncomputable def pinv (A : Matrix m n 𝕜) : Matrix n m 𝕜 := hermitianPinv (Aᴴ * A) * Aᴴ

/-- First Penrose condition: `A A⁺ A = A`. -/
lemma mul_pinv_mul (A : Matrix m n 𝕜) : A * pinv A * A = A := by
  set P := Aᴴ * A with hPdef
  set E := 1 - hermitianPinv P * P with hE
  have hPE : P * E = 0 := by
    rw [hE, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      (isHermitian_conjTranspose_mul_self A).mul_hermitianPinv_mul, sub_self]
  have hEh : Eᴴ = E := by
    rw [hE, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      (isHermitian_hermitianPinv P).eq, (isHermitian_conjTranspose_mul_self A).eq,
      (commute_hermitianPinv P).eq]
  have hAE : A * E = 0 := conjTranspose_mul_self_eq_zero.mp <| by
    rw [conjTranspose_mul, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ← hPdef, hPE,
      Matrix.mul_zero]
  rw [hE, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hAE
  rw [pinv, Matrix.mul_assoc A, Matrix.mul_assoc, ← hAE]

/-- Second Penrose condition: `A⁺ A A⁺ = A⁺`. -/
lemma pinv_mul_mul (A : Matrix m n 𝕜) : pinv A * A * pinv A = pinv A := by
  simp only [pinv, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A, ← Matrix.mul_assoc (hermitianPinv (Aᴴ * A)),
    ← Matrix.mul_assoc (hermitianPinv (Aᴴ * A) * (Aᴴ * A)),
    (isHermitian_conjTranspose_mul_self A).hermitianPinv_mul_mul]

/-- Third Penrose condition: `A A⁺` is Hermitian. -/
lemma isHermitian_mul_pinv (A : Matrix m n 𝕜) : (A * pinv A).IsHermitian := by
  rw [pinv, ← Matrix.mul_assoc]
  exact isHermitian_mul_mul_conjTranspose _ (isHermitian_hermitianPinv _)

/-- Fourth Penrose condition: `A⁺ A` is Hermitian. -/
lemma isHermitian_pinv_mul (A : Matrix m n 𝕜) : (pinv A * A).IsHermitian := by
  rw [pinv, Matrix.mul_assoc, IsHermitian, conjTranspose_mul, (isHermitian_hermitianPinv _).eq,
    (isHermitian_conjTranspose_mul_self A).eq, (commute_hermitianPinv _).eq]

/-- The Moore–Penrose conditions determine `A⁺` uniquely. -/
lemma eq_pinv_of_penrose {A : Matrix m n 𝕜} {X : Matrix n m 𝕜} (h1 : A * X * A = A)
    (h2 : X * A * X = X) (h3 : (A * X).IsHermitian) (h4 : (X * A).IsHermitian) :
    X = pinv A := by
  set Y := pinv A
  have g1 : A * Y * A = A := mul_pinv_mul A
  have g3 : (A * Y)ᴴ = A * Y := isHermitian_mul_pinv A
  have g4 : (Y * A)ᴴ = Y * A := isHermitian_pinv_mul A
  have hl : A * X = A * Y := by
    calc A * X = (A * Y * A) * X := by rw [g1]
      _ = (A * Y)ᴴ * (A * X)ᴴ := by rw [g3, h3.eq, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (A * X * A * Y)ᴴ := by rw [← conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = A * Y := by rw [h1, g3]
  have hr : X * A = Y * A := by
    calc X * A = X * (A * Y * A) := by rw [g1]
      _ = (X * A)ᴴ * (Y * A)ᴴ := by rw [h4.eq, g4]; simp only [Matrix.mul_assoc]
      _ = (Y * A * X * A)ᴴ := by rw [← conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Y * A := by
        rw [Matrix.mul_assoc (Y * A) X A, Matrix.mul_assoc Y A, ← Matrix.mul_assoc A X A, h1, g4]
  calc X = X * A * X := h2.symm
    _ = Y * A * Y := by rw [hr, Matrix.mul_assoc, hl, ← Matrix.mul_assoc]
    _ = Y := pinv_mul_mul A

/-- For a Hermitian matrix the Moore–Penrose inverse is the spectral pseudo-inverse. -/
lemma IsHermitian.pinv_eq_hermitianPinv {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    pinv A = hermitianPinv A := by
  have hH := (isHermitian_hermitianPinv A).eq
  refine (eq_pinv_of_penrose hA.mul_hermitianPinv_mul hA.hermitianPinv_mul_mul ?_ ?_).symm
  · rw [IsHermitian, conjTranspose_mul, hH, hA.eq, (commute_hermitianPinv A).eq]
  · rw [IsHermitian, conjTranspose_mul, hH, hA.eq, (commute_hermitianPinv A).eq]

section Albert

omit [Fintype m] in
/-- **Albert's criterion**: `[[A, B], [Bᴴ, D]]` is positive semidefinite if and only if `D` is
positive semidefinite, `(1 - D D⁺) Bᴴ = 0`, and `A - B D⁺ Bᴴ` is positive semidefinite, where
`D⁺` is the pseudo-inverse of `D`. -/
theorem PosSemidef.fromBlocks₂₂_iff_hermitianPinv [Finite m] {A : Matrix m m 𝕜} {B : Matrix m n 𝕜}
    {D : Matrix n n 𝕜} :
    (fromBlocks A B Bᴴ D).PosSemidef ↔ D.PosSemidef ∧ (1 - D * hermitianPinv D) * Bᴴ = 0 ∧
      (A - B * hermitianPinv D * Bᴴ).PosSemidef := by
  rw [PosSemidef.fromBlocks₂₂_iff_exists]
  constructor
  · rintro ⟨hD, X, hX, hS⟩
    have hB : B = Xᴴ * D := by
      rw [← conjTranspose_conjTranspose B, ← hX, conjTranspose_mul, hD.isHermitian.eq]
    have hP (Y : Matrix n m 𝕜) : D * (hermitianPinv D * (D * Y)) = D * Y := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hD.isHermitian.mul_hermitianPinv_mul]
    refine ⟨hD, ?_, ?_⟩
    · rw [← hX, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hP, sub_self]
    · convert hS using 2
      simp only [hB, conjTranspose_mul, hD.isHermitian.eq, conjTranspose_conjTranspose,
        Matrix.mul_assoc, hP]
  · rintro ⟨hD, hR, hS⟩
    have hQ (Y : Matrix n m 𝕜) :
        hermitianPinv D * (D * (hermitianPinv D * Y)) = hermitianPinv D * Y := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hD.isHermitian.hermitianPinv_mul_mul]
    refine ⟨hD, hermitianPinv D * Bᴴ, ?_, ?_⟩
    · rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hR
      rw [← Matrix.mul_assoc, ← hR]
    · convert hS using 2
      simp only [conjTranspose_mul, conjTranspose_conjTranspose,
        (isHermitian_hermitianPinv D).eq, Matrix.mul_assoc, hQ]

end Albert

end Matrix
