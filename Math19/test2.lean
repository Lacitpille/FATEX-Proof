import Mathlib

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem main (N : Submodule A B) :
    FaithfulSMul A (B ⧸ N) ↔ (∀ a : A, (∀ b : B, a • b ∈ N) → a = 0) := by
  constructor
  · intro h a ha
    have h1 : ∀ x : B ⧸ N, a • x = (0 : A) • x := by
      intro x
      induction x using Quotient.inductionOn' with
      | h b =>
        simp only [← Submodule.Quotient.mk''_eq_mk, Submodule.Quotient.mk''_eq_mk,
          ← Submodule.Quotient.mk_smul, zero_smul, Submodule.Quotient.mk_eq_zero]
        exact ha b
    exact h.eq_of_smul_eq_smul h1
  · intro h
    constructor
    intro a b hab
    have hsub : a - b = 0 := by
      apply h
      intro x
      have : (a - b) • Submodule.Quotient.mk x = (0 : B ⧸ N) := by
        simp only [sub_smul, ← Submodule.Quotient.mk_smul, hab, sub_self]
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
      exact this
    exact sub_eq_zero.mp hsub
