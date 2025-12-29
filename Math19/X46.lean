import Mathlib
/--
Let \\(M\\) be an \\(R\\)-module. Then \\(M\\) is flat if and only if the following condition holds:
if \\(P\\) is a finitely presented \\(R\\)-module and \\(f: P \\to M\\) a \\(R\\)-linear map,
then there is a free finite \\(R\\)-module \\(F\\) and module maps \\(h: P \\to F\\)
and \\(g: F \\to M\\) such that \\(f = g \\circ h\\).
-/
theorem module_flat_iff (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
    ∀ P : Type, ∀ (_ : AddCommGroup P), ∀ (_ : Module R P),
      ∀ f : P →ₗ[R] M, Module.FinitePresentation R P →
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F), Module.Finite R F ∧ Module.Free R F ∧
      ∃ h : P →ₗ[R] F, ∃ g : F →ₗ[R] M, f = g.comp h := by
  constructor
  · intro hflat P _ _ f hfp
    have aux := Module.Flat.exists_factorization_of_isFinitelyPresented f
    obtain ⟨k, h, g, hfac⟩ := aux
    exact ⟨Fin k →₀ R, Finsupp.instAddCommGroup,
        Finsupp.module (Fin k) R, Module.Finite.finsupp,
        Module.Free.finsupp R R (Fin k), h, g, hfac⟩
  · intro H
    refine Module.Flat.of_forall_exists_factorization (R := R) (M := M) ?_
    intro l f x hx
    let x' : (Fin l →₀ R) ⧸ (R ∙ f) →ₗ[R] M :=
      Submodule.liftQSpanSingleton (M := (Fin l →₀ R)) (M₂ := M) f x hx
    letI : Module.FinitePresentation R ((Fin l →₀ R) ⧸ (R ∙ f)) := by
      refine Module.finitePresentation_of_free_of_surjective (R ∙ f).mkQ
          (Submodule.mkQ_surjective _) ?_
      · rw [Submodule.ker_mkQ]
        exact Submodule.fg_span_singleton f
    have aux := H ((Fin l →₀ R) ⧸ (R ∙ f)) inferInstance inferInstance x' inferInstance
    obtain ⟨F, _, _, _, _, hex⟩ := aux
    obtain ⟨h, g, hgh⟩ := hex
    have : ∃ (k : ℕ) (e : F ≃ₗ[R] (Fin k →₀ R)), True :=
      ⟨Fintype.card (Module.Free.ChooseBasisIndex R F),
      (Module.Free.chooseBasis R F).repr.trans (Finsupp.domLCongr (Fintype.equivFin _)),
      trivial⟩
    obtain ⟨k, e, _⟩ := this
    refine ⟨k, e.comp (h.comp (R ∙ f).mkQ), g.comp e.symm.toLinearMap, ?_⟩
    constructor
    · ext i
      have : x = x'.comp (R ∙ f).mkQ := rfl
      simp [LinearMap.comp_apply, hgh, this]
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, Submodule.mkQ_apply, EmbeddingLike.map_eq_zero_iff]
      have : (Submodule.Quotient.mk (p := R ∙ f) f) = 0 :=
        (Submodule.Quotient.mk_eq_zero (R ∙ f)).mpr (Submodule.mem_span_singleton_self f)
      rw [this]
      exact h.map_zero
