import Mathlib
/--
Let $A\subset B$ be commutative rings such that $B$ is finitely generated as a module over $A$.
If $B$ is a noetherian ring, show that $A$ is also a noetherian ring.
-/
theorem isNoetherianRing_of_fg_of_isNoetherianRing (B : Type) [CommRing B] [IsNoetherianRing B]
    (A : Subring B) (h : Module.Finite A B) : IsNoetherianRing A := by
  letI : Module (A ⧸ Module.annihilator A B) B := Module.quotientAnnihilator
  have : IsNoetherian A B := by
    by_contra hnot
    let S : Set (Ideal B) := {J | (∃ I : Ideal A, J = I.map (algebraMap A B)) ∧ ¬ IsNoetherian A (B ⧸ J)}
    have hS_nonempty : S.Nonempty := by
      use ⊥
      simp [S]
      constructor
      · use ⊥
        simp only [Ideal.map_bot]
      · by_contra
        have : IsNoetherian A B :=
          isNoetherian_of_linearEquiv (R := A) (M := (B ⧸ (⊥ : Ideal B))) (P := B) (AlgEquiv.quotientBot A B)
        exact hnot this
    have NoetB : IsNoetherian B B := by infer_instance
    have := set_has_maximal_iff_noetherian.mpr NoetB S hS_nonempty
    obtain ⟨N', hN'⟩ := this
    let B' := B ⧸ N'
    let A' := A ⧸ (Module.annihilator A B')
    letI : Module A' B' := Module.quotientAnnihilator
    letI : IsNoetherianRing B' := by exact Ideal.Quotient.isNoetherianRing N'
    have : ¬ IsNoetherian A B' := (Set.mem_setOf.mp hN'.1).2
    have (J : Ideal B') (hJ : J ≠ 0) : IsNoetherian A (B' ⧸ J) := by
      let e : (B' ⧸ J) ≃ₐ[A] (B ⧸ J.comap (Ideal.Quotient.mk N')) := by
        unfold B'
        aesop

    let S' : Set (Submodule A' B') := {N | FaithfulSMul A' (B' ⧸ N)}
    have (N : Submodule A' B') : FaithfulSMul A' (B' ⧸ N) ↔ (∀ a : A', (∀ b : B', a • b ∈ N) → a = 0) := by sorry
    have : ∃ M : {N : Submodule A' B' // N ∈ S'}, IsMax M := sorry
    obtain ⟨M, hMmax⟩ := this
    let B'' := B' ⧸ M.val
    have : ¬ IsNoetherian A' B'' := sorry
    have ex_nonfai  (N : Submodule A' B'') (hN : N ≠ 0) : ¬ FaithfulSMul A' (B'' ⧸ N) := sorry
    have : Nontrivial B'' := sorry
    have (N : Submodule A' B'') (hN : N ≠ 0) : Module.Finite A' (B'' ⧸ N) := by
      have : ¬ FaithfulSMul A' (B'' ⧸ N) := ex_nonfai N hN
      have : ∃ a : A', (Ideal.span {a}) • (⊤ : Submodule A' B'') ≤ N ∧ a ≠ 0 := sorry
      obtain ⟨a, ha_mem, ha_ne⟩ := this
      have : IsNoetherian A' (B'' ⧸ (Ideal.span {a}) • (⊤ : Submodule A' B'')) := by sorry
      have : Module.Finite A' N := sorry






  have hFG : (⊤ : Submodule A B).FG := by
    exact Module.finite_def.mp h
  unfold Submodule.FG at hFG
  obtain ⟨S, hS⟩ := hFG
  let emb : A →ₗ[A] (S → B) := {
    toFun := fun (x : A) => (fun (s : S) => x • (s : B))
    map_add' := by intro x y; ext s; simp [add_smul]
    map_smul' := by intro m x; ext s; simp [smul_smul]
  }
  have hinj : Function.Injective emb := by
    rw [← LinearMap.ker_eq_bot]
    ext x; constructor
    · intro h
      rw [LinearMap.mem_ker] at h
      have h_kill : ∀ (b : B) (hb : b ∈ S), x • b = 0 := by
        intro b hb
        change emb x ⟨b, hb⟩ = 0
        rw [h]; rfl
      have h_all : ∀ r : B, x • r = 0 := by
        intro r
        have hr : r ∈ Submodule.span A S := by rw [hS]; trivial
        induction hr using Submodule.span_induction with
        | mem s hs =>
          exact h_kill s hs
        | zero =>
          rw [smul_zero]
        | add y z _ _ hy hz =>
          rw [smul_add, hy, hz, add_zero]
        | smul c y _ hy =>
          rw [smul_comm, hy, smul_zero]
      have : x.val = 0 := by
        rw [← mul_one x.val]
        exact h_all (1 : B)
      exact Subtype.ext this
    · intro h
      simp at h
      rw [h]
      exact Submodule.zero_mem (LinearMap.ker emb)
  have : IsNoetherian A (S → B) := isNoetherian_pi'
  exact isNoetherian_of_injective emb hinj
