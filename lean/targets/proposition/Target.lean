import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

def wishpool_target_prop : Prop :=
  ∀ (F : Type*) [Field F] [CharZero F] [IsAlgClosed F],
    letI : LieRing (Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)) :=
      @LieRing.ofAssociativeRing _ inferInstance
    let mat (a b c d : LaurentPolynomial F) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F) :=
      Matrix.of ![![a, b], ![c, d]]
    let t : LaurentPolynomial F := LaurentPolynomial.T 1
    let u : LaurentPolynomial F := LaurentPolynomial.T (-1)
    let sourceAlgebra :=
      LieSubalgebra.lieSpan F (Matrix (Fin 2) (Fin 2) (LaurentPolynomial F))
        {mat 0 1 1 0, mat 0 t u 0}
    ∀ (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]
      [LieRingModule sourceAlgebra V]
      [LieModule F sourceAlgebra V]
      [IsSimpleOrder (LieSubmodule F sourceAlgebra V)] (k : ℕ),
      let H := LaurentPolynomial.C (2⁻¹ : F)
      let z := H * (t + u)
      let w := (-(1 + z) * H) ^ k
      let ρ := LieModule.toEnd F sourceAlgebra V
      ∃ a b psi tilde : sourceAlgebra,
        (a : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)) = w • mat 0 1 1 0 ∧
        (b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)) = w • mat 0 t u 0 ∧
        (psi : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)) =
          (w * H) • mat ((t - u) * H) (1 + t) (1 + u) ((u - t) * H) ∧
        (tilde : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F)) =
          (w * H) • mat ((u - t) * H) (1 + t) (1 + u) ((t - u) * H) ∧
        (⨆ μ : F, (ρ a).eigenspace μ) = ⊤ ∧
        (⨆ μ : F, (ρ b).eigenspace μ) = ⊤ ∧
        (⨆ μ : F, (ρ psi).eigenspace μ) = ⊤ ∧
        (⨆ μ : F, (ρ tilde).eigenspace μ) = ⊤
