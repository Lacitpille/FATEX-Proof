import Mathlib
set_option diagnostics true

theorem isNoetherianRing_of_fg_of_isNoetherianRing (B : Type) [CommRing B] [IsNoetherianRing B]
    (A : Subring B) (h : Module.Finite A B) : IsNoetherian A B := by
  by_contra h_nonnoeth
  let S := {K : (Submodule A B) | ∃ I : Ideal A, K = I • ⊤ ∧ ¬ IsNoetherian A (B ⧸ K)}
  have hS_nonemp : S.Nonempty := by
    refine Set.nonempty_def.mpr ?_
    use 0; unfold S
    apply Set.mem_setOf.mpr
    use (0 : Ideal A)
    constructor
    · simp
    · by_contra h_noeth
      have := Submodule.quotEquivOfEqBot (M := B) (R := A) ⊥ rfl
      have := (LinearEquiv.isNoetherian_iff this).mp h_noeth
      contradiction
  let S' := {J : Ideal B | ∃ I : Ideal A, J.carrier = (I • (⊤ : Submodule A B)).carrier ∧
       ¬ IsNoetherian A (B ⧸ J)}
  have hS'_nonemp : S'.Nonempty := by
    refine Set.nonempty_def.mpr ?_
    use 0; unfold S'
    apply Set.mem_setOf.mpr
    use (0 : Ideal A)
    constructor
    · simp
    · by_contra h_noeth
      have := Submodule.quotEquivOfEqBot (M := B) (R := A) ⊥ rfl
      have := (LinearEquiv.isNoetherian_iff this).mp h_noeth
      contradiction
  have h_maximal := (set_has_maximal_iff_noetherian (R := B) (M := B)).mpr (by infer_instance) S' hS'_nonemp
  obtain ⟨J₀, J₀_mem, J₀_max⟩ := h_maximal
  obtain ⟨I₀, I₀_span, I₀_nonnoeth⟩ := J₀_mem
  let B' := B ⧸ J₀
  let A' := A ⧸ I₀
