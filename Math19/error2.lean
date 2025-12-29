import Mathlib

variable (R M₁ M₂ : Type) [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₁) (hfg : g.comp f = LinearMap.id)

theorem main :
    Nonempty (((LinearMap.range f) × (LinearMap.ker g)) ≃ₗ[R] M₂) := by
  classical

  -- Pointwise form of `g.comp f = id`.
  have hgf : ∀ m : M₁, g (f m) = m := by
    intro m
    have := congrArg (fun (φ : M₁ →ₗ[R] M₁) => φ m) hfg
    simpa [LinearMap.comp_apply, LinearMap.id_apply] using this

  -- Projection onto `range f` using `g`.
  let proj : M₂ →ₗ[R] LinearMap.range f :=
    { toFun := fun x => ⟨f (g x), by refine ⟨g x, rfl⟩⟩
      map_add' := by
        intro x y
        ext
        simp
      map_smul' := by
        intro r x
        ext
        simp }

  -- The complement component lands in `ker g`.
  let compl : M₂ →ₗ[R] LinearMap.ker g :=
    { toFun := fun x =>
        ⟨x - f (g x), by
          -- show g (x - f (g x)) = 0
          have : g (x - f (g x)) = 0 := by
            simp [map_sub, hgf (g x)]
          simpa [LinearMap.mem_ker] using this⟩
      map_add' := by
        intro x y
        ext
        simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      map_smul' := by
        intro r x
        ext
        simp [sub_eq_add_neg, mul_add, smul_add, smul_sub] }

  -- Forward map: add the two components.
  let Φ : (LinearMap.range f × LinearMap.ker g) →ₗ[R] M₂ :=
    { toFun := fun p => (p.1 : M₂) + (p.2 : M₂)
      map_add' := by
        intro a b
        simp [add_assoc, add_left_comm, add_comm]
      map_smul' := by
        intro r p
        simp [mul_add, smul_add] }

  -- Inverse map: split x into projection + kernel part.
  let Ψ : M₂ →ₗ[R] (LinearMap.range f × LinearMap.ker g) :=
    (proj).prod (compl)

  have hΦΨ : ∀ x : M₂, Φ (Ψ x) = x := by
    intro x
    -- Φ (proj x, compl x) = f(g x) + (x - f(g x)) = x
    simp [Φ, Ψ, proj, compl, add_assoc, add_left_comm, add_comm, sub_eq_add_neg]

  have hΨΦ : ∀ p : (LinearMap.range f × LinearMap.ker g), Ψ (Φ p) = p := by
    rintro ⟨y, z⟩
    -- use ext on the product
    ext <;> apply Subtype.ext <;> simp [Φ, Ψ, proj, compl, hgf, LinearMap.mem_ker] at *

  refine ⟨?_, ?_⟩
  · -- build the linear equivalence from Φ and Ψ
    exact
      { toLinearMap := Φ
        invLinearMap := Ψ
        left_inv := hΨΦ
        right_inv := hΦΨ }
  · -- `Nonempty` expects an inhabitant; the previous line already provides it
    trivial
