import Mathlib

theorem main (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    (l : ℕ) (f : (Fin l →₀ R)) (x : (Fin l →₀ R) →ₗ[R] M) (hx : x f = 0) :
    Module.FinitePresentation R ((Fin l →₀ R) ⧸ Submodule.span R {f}) := by
  classical
  -- Let `P` be the submodule we quotient by.
  let P : Submodule R (Fin l →₀ R) := Submodule.span R ({f} : Set (Fin l →₀ R))

  -- Apply: finitely presented source + surjective map + FG kernel => finitely presented target.
  refine Module.finitePresentation_of_surjective
    (R := R) (M := (Fin l →₀ R)) (N := (Fin l →₀ R) ⧸ P)
    (l := Submodule.mkQ P) ?_ ?_
  · -- quotient map is surjective
    simpa using (Submodule.mkQ_surjective P)
  · -- kernel is FG: `P` is FG since it is the span of a singleton, and `ker(mkQ P) = P`.
    have hfgP : P.FG := by
      simpa [P] using
        (Submodule.fg_span_singleton (R := R) (M := (Fin l →₀ R)) f)

    -- Prove `LinearMap.ker (Submodule.mkQ P) = P` by ext + simp, then transport FG.
    have hker : LinearMap.ker (Submodule.mkQ P) = P := by
      ext y
      -- `y ∈ ker (mkQ P)` iff `mkQ P y = 0` iff `y ∈ P`
      simpa [LinearMap.mem_ker] using (Submodule.mkQ_eq_zero (p := y) (P := P))

    -- Conclude kernel is finitely generated.
    simpa [hker] using hfgP
