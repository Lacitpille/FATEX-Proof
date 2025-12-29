import Mathlib

open TensorProduct

/--
A commutative ring \\( A \\) is \\textit{absolutely flat} if every \\( A \\)-module is flat.
-/
class IsAbsolutelyFlat (R : Type) [CommRing R] : Prop where
  out ⦃P : Type⦄ [AddCommGroup P] [Module R P] : Module.Flat R P

/--
Prove that \\( A \\) is absolutely flat if and only if every principal ideal is idempotent.
-/
theorem isAbsolutelyFlat_iff_principal_ideal_idempotent (R : Type) [CommRing R] :
    IsAbsolutelyFlat R ↔ (∀ I : Ideal R, I.IsPrincipal → I ^ 2 = I) := by
  constructor
  · intro h I h_principal
    have := TensorProduct.quotTensorEquivQuotSMul (R := R) (M := I) I
    have sd :  I • (⊤ : Submodule R I) = (⊤ : Submodule R I) := sorry
    apply le_antisymm
    · rw [pow_two]
      exact Ideal.mul_le_right
    · intro x hx
      have hx' : (⟨x, hx⟩ : I) ∈ (I • (⊤ : Submodule R I)) := by
        simp [sd]
      #check Submodule.mem_smul_span
      rw [← Submodule.span_eq (⊤ : Submodule R I), Submodule.mem_smul_span] at hx'
      let X₀ : Set I := SetLike.coe (I • (⊤ : Submodule R I))
      let X : Set R := I.subtype '' X₀
      have : X = I * I := by
        ext x
        constructor
        · intro hx
          simp [X, X₀] at hx
          rcases hx with ⟨hx', hx''⟩
          rw [← Submodule.span_eq (⊤ : Submodule R I), Submodule.mem_smul_span] at hx''
