import Mathlib

theorem module_flat_if (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    (∀ P : Type, ∀ (_ : AddCommGroup P), ∀ (_ : Module R P), ∀ f : P →ₗ[R] M, Module.FinitePresentation R P →
      ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F), Module.Finite R F ∧ Module.Free R F ∧
      ∃ h : P →ₗ[R] F, ∃ g : F →ₗ[R] M, f = g.comp h) → Module.Flat R M := by
  classical
  intro H
  -- We'll use the equational criterion for flatness
  refine Module.Flat.of_forall_exists_factorization (R := R) (M := M) ?_
  intro l f x hx
  -- Let P := R^l as finsupp
  let P : Type := Fin l →₀ R
  -- Consider the quotient Q := P ⧸ span{f}
  let S : Submodule R P := Submodule.span R ({f} : Set P)
  let Q : Type := P ⧸ S
  -- The quotient map
  let π : P →ₗ[R] Q := Submodule.mkQ S

  -- `x` kills `f`, hence it kills `S`; use `LinearMap.mkQ` to descend to Q.
  have hxS : S ≤ LinearMap.ker x := by
    intro z hz
    -- `z ∈ span {f}`; reduce to the generator using `Submodule.span_induction`
    refine Submodule.span_induction hz ?hsingle ?hadd ?hsmul ?hzero
    · intro z hz'
      rcases hz' with rfl
      -- z = f
      simpa [LinearMap.mem_ker] using hx
    · intro z₁ z₂ hz₁ hz₂
      -- add
      simpa [LinearMap.mem_ker] using
        show x (z₁ + z₂) = 0 by simpa [map_add, LinearMap.mem_ker] using congrArg2 (fun a b => a + b) hz₁ hz₂
    · intro a z hz
      -- smul
      simpa [LinearMap.mem_ker] using
        show x (a • z) = 0 by simpa [map_smulₛₗ, LinearMap.mem_ker] using congrArg (fun t => a • t) hz
    · -- zero
      simp [LinearMap.mem_ker]

  -- Descended map xQ : Q →ₗ[R] M
  let xQ : Q →ₗ[R] M := LinearMap.mkQ x hxS
  have hxQ : xQ.comp π = x := by
    ext z
    rfl

  -- Q is finitely presented since P is and S is finitely generated; Mathlib has this instance.
  haveI : AddCommGroup Q := by infer_instance
  haveI : Module R Q := by infer_instance
  haveI : Module.FinitePresentation R Q := by infer_instance

  -- Apply H to xQ
  rcases
      H (P := Q) (by infer_instance) (by infer_instance) (f := xQ) (by infer_instance) with
    ⟨F, instF_add, instF_mod, hFfinite, hFfree, hFac⟩
  letI : AddCommGroup F := instF_add
  letI : Module R F := instF_mod
  haveI : Module.Finite R F := hFfinite
  haveI : Module.Free R F := hFfree
  rcases hFac with ⟨h, g, hxQ_fac⟩

  -- Now set a0 := h ∘ π : P → F. Then a0 f = 0 because π f = 0 in the quotient.
  let a0 : P →ₗ[R] F := h.comp π
  have ha0f : a0 f = 0 := by
    -- In the quotient by span{f}, the class of f is zero.
    have : π f = 0 := by
      -- f ∈ span {f}
      have hf_mem : f ∈ S := by
        refine Submodule.subset_span ?_
        simp
      simpa [π, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hf_mem
    simpa [a0, LinearMap.comp_apply, this]

  -- We have x = (g ∘ h) ∘ π = g ∘ a0
  have hx_fac' : x = (g.comp a0) := by
    -- from xQ_fac: xQ = g ∘ h
    -- compose with π and use hxQ : xQ ∘ π = x
    have : xQ.comp π = (g.comp h).comp π := by
      simpa [LinearMap.comp_assoc] using congrArg (fun t => t.comp π) hxQ_fac
    -- rewrite xQ.comp π = x and simplify
    simpa [hxQ, a0, LinearMap.comp_assoc] using this

  -- Now we need to produce factorization through a free module of the form Fin k →₀ R.
  -- Since `F` is finite free, it is isomorphic to `ι →₀ R` for a finite type `ι`,
  -- and then to `Fin k →₀ R`.
  classical
  let ι := Module.Free.ChooseBasisIndex R F
  let b : Basis ι R F := Module.Free.chooseBasis R F
  -- Make `ι` a fintype using `Finite` coming from `Module.Finite`.
  haveI : _root_.Finite ι := by
    classical
    -- `Module.Finite` + `Module.Free` implies the basis index is finite; this is available as an instance.
    infer_instance
  haveI : Fintype ι := Fintype.ofFinite ι
  let k : ℕ := Fintype.card ι
  let eι : ι ≃ Fin k := Fintype.equivFin ι

  -- Equivalence F ≃ (ι →₀ R) using the basis representation
  let e1 : F ≃ₗ[R] (ι →₀ R) := b.repr
  -- Transport along eι to get (ι →₀ R) ≃ (Fin k →₀ R)
  let e2 : (ι →₀ R) ≃ₗ[R] (Fin k →₀ R) :=
    Finsupp.lcongr eι (LinearEquiv.refl R R)
  let e : F ≃ₗ[R] (Fin k →₀ R) := e1.trans e2

  -- Define a : P → Fin k →₀ R and y : Fin k →₀ R → M
  let a : P →ₗ[R] (Fin k →₀ R) := e.toLinearMap.comp a0
  let y : (Fin k →₀ R) →ₗ[R] M := g.comp e.symm.toLinearMap

  refine ⟨k, a, y, ?_, ?_⟩
  · -- x = y ∘ a
    -- rewrite using hx_fac' and cancellation of e.symm ∘ e
    ext z
    simp [a, y, hx_fac', LinearMap.comp_apply, e, e1, e2, a0]
  · -- a f = 0
    -- since a = e ∘ a0 and a0 f = 0
    simp [a, ha0f]
