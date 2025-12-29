import Mathlib
open DirectSum

variable (R M N : Type*) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def inverseMap : M × (⨁ _ : ℕ, N × M) →ₗ[R] (⨁ _ : ℕ, M × N) :=
  LinearMap.coprod
    { toFun := fun m => DirectSum.lof R ℕ (fun i ↦ M × N) 0 (m, 0),
      map_add' := by
        intro x y
        rw [congrArg (DirectSum.lof R ℕ (fun i ↦ M × N) 0)
          (Prod.mk_zero_add_mk_zero x y).symm]
        exact (lof R ℕ (fun i ↦ M × N) 0).map_add (x, 0) (y, 0),
      map_smul' := by
        intro c x
        rw [congrArg (DirectSum.lof R ℕ (fun i ↦ M × N) 0)
          (Prod.smul_mk_zero c x).symm]
        exact (lof R ℕ (fun i ↦ M × N) 0).map_smul c (x, 0) } <|
    DirectSum.toModule R ℕ (⨁ _ : ℕ, M × N) fun i =>
      { toFun := fun ⟨n, m⟩ =>
          (DirectSum.lof R ℕ (fun i ↦ M × N) i (0, n)) +
          (DirectSum.lof R ℕ (fun i ↦ M × N) (i + 1) (m, 0))
        map_add' := by
          intro x y
          simp only
          rw [congrArg (DirectSum.lof R ℕ (fun i ↦ M × N) i)
            (Prod.zero_mk_add_zero_mk x.1 y.1).symm,
            congrArg (DirectSum.lof R ℕ (fun i ↦ M × N) (i + 1))
            (Prod.mk_zero_add_mk_zero x.2 y.2).symm,
            (lof R ℕ (fun i ↦ M × N) i).map_add (0, x.1) (0, y.1),
            (lof R ℕ (fun i ↦ M × N) (i + 1)).map_add (x.2, 0) (y.2, 0),
            add_add_add_comm]
        map_smul' := by
          intro c x
          simp only [RingHom.id_apply, smul_add]
          rw [congrArg (DirectSum.lof R ℕ (fun i ↦ M × N) i)
            (Prod.smul_zero_mk c x.1).symm,
            congrArg (DirectSum.lof R ℕ (fun i ↦ M × N) (i + 1))
            (Prod.smul_mk_zero c x.2).symm,
            (lof R ℕ (fun i ↦ M × N) i).map_smul c (0, x.1),
            (lof R ℕ (fun i ↦ M × N) (i + 1)).map_smul c (x.2, 0)] }

def forwardMap : (⨁ _ : ℕ, M × N) →ₗ[R] M × (⨁ _ : ℕ, N × M) :=
  DirectSum.toModule R ℕ (M × (⨁ _ : ℕ, N × M)) fun i =>
    if i = 0 then
      { toFun := fun ⟨m, n⟩ => (m, DirectSum.lof R ℕ (fun i ↦ N × M) 0 (n, 0))
        map_add' := by
          intro x y
          simp only [Prod.mk_add_mk, Prod.mk.injEq, true_and]
          rw [congrArg (DirectSum.lof R ℕ (fun i ↦ N × M) 0)
            (Prod.mk_zero_add_mk_zero x.2 y.2).symm]
          exact (lof R ℕ (fun i ↦ N × M) 0).map_add (x.2, 0) (y.2, 0)
        map_smul' := by
          intro c x
          simp only [RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq, true_and]
          rw [congrArg (DirectSum.lof R ℕ (fun i ↦ N × M) 0)
            (Prod.smul_mk_zero c x.2).symm]
          exact (lof R ℕ (fun i ↦ N × M) 0).map_smul c (x.2, 0) }
    else
      { toFun := fun ⟨m, n⟩ =>
          (0, DirectSum.lof R ℕ (fun i ↦ N × M) (i - 1) (0, m) +
          DirectSum.lof R ℕ (fun i ↦ N × M) i (n, 0))
        map_add' := by
          intro x y
          simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
          rw [congrArg (DirectSum.lof R ℕ (fun i ↦ N × M) (i - 1))
            (Prod.zero_mk_add_zero_mk x.1 y.1).symm,
            congrArg (DirectSum.lof R ℕ (fun i ↦ N × M) i)
            (Prod.mk_zero_add_mk_zero x.2 y.2).symm,
            (lof R ℕ (fun i ↦ N × M) (i - 1)).map_add (0, x.1) (0, y.1),
            (lof R ℕ (fun i ↦ N × M) i).map_add (x.2, 0) (y.2, 0),
            add_add_add_comm]
        map_smul' := by
          intro c x
          simp only
          rw [congrArg (DirectSum.lof R ℕ (fun i ↦ N × M) (i - 1))
            (Prod.smul_zero_mk c x.1).symm,
            congrArg (DirectSum.lof R ℕ (fun i ↦ N × M) i)
            (Prod.smul_mk_zero c x.2).symm,
            (lof R ℕ (fun i ↦ N × M) (i - 1)).map_smul c (0, x.1),
            (lof R ℕ (fun i ↦ N × M) i).map_smul c (x.2, 0)]
          simp only [RingHom.id_apply, Prod.smul_mk, smul_zero, smul_add] }

theorem main : (inverseMap R M N).comp (forwardMap R M N) = LinearMap.id := by
  refine DirectSum.linearMap_ext R ?_
  intro i
  ext x j
  by_cases hi : i = 0
  · subst hi
