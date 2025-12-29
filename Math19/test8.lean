import Mathlib

theorem main (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (l : ℕ) (f : (Fin l →₀ R)) (x : (Fin l →₀ R) →ₗ[R] M) (hx : x f = 0) :
    Module.FinitePresentation R ((Fin l →₀ R) ⧸ Submodule.span R {f}) := by
  refine Module.finitePresentation_of_surjective (Submodule.mkQ _)
    (Submodule.mkQ_surjective _) ?_
  simp only [Submodule.ker_mkQ]
  exact Submodule.fg_span_singleton f
