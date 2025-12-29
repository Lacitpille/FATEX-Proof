import Mathlib
open DirectSum

/--
Linear equivalence between the product of the range of `f : M₁ →ₗ[R] M₂` and the kernel of `g : M₂ →ₗ[R] M₁`,
and M₂, given that `g ∘ f = id`.
-/
def splitEquiv (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) (hfg : g.comp f = LinearMap.id) :
    ((LinearMap.range f) × (LinearMap.ker g)) ≃ₗ[R] N where
  toFun := fun x => x.1 + x.2
  map_add' := by intro x y; simp; rw [add_add_add_comm]
  map_smul' := by intro c x; simp
  invFun := fun m =>
    have hr : f (g m) ∈ LinearMap.range f := LinearMap.mem_range_self f (g m)
    have hk : m - f (g m) ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hfg, LinearMap.id_apply, sub_self]
    ⟨⟨f (g m), hr⟩ , m - f (g m), hk⟩
  left_inv := by
    intro x
    have hx1 : f (g x.1) = x.1 := by
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp x.1.2
      rw [← ha]
      nth_rw 2 [← LinearMap.comp_apply]
      rw [hfg, LinearMap.id_apply]
    simp only [map_add, LinearMap.map_coe_ker, add_zero]
    ext
    · exact hx1
    · simp only
      rw [hx1, add_sub_cancel_left]
  right_inv := by
    intro x
    simp only [add_sub_cancel]

/--
A projective module `M` over a commutative ring `R` is a direct summand of a free module.
Specifically, there exists an `R`-module `P` such that `P × M` is free.
-/
lemma proj_iff_split₀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Projective R M] :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module R P), Module.Free R (P × M) := by
  have : Module.Projective R M := by infer_instance
  obtain ⟨s, hs⟩ := Module.projective_def.mp this
  have f := splitEquiv R M (M →₀ R) s (Finsupp.linearCombination R id) (LinearMap.ext_iff.mpr hs)
  have e : M ≃ₗ[R] LinearMap.range s := LinearEquiv.ofLeftInverse hs
  let P := (LinearMap.ker (M := (M →₀ R)) (Finsupp.linearCombination R id))
  refine ⟨P, inferInstance, inferInstance, ?_⟩
  have hequiv := (LinearEquiv.prodComm R P M).trans
    ((LinearEquiv.prodCongr e (LinearEquiv.refl R P)).trans f)
  have : Module.Free R (M →₀ R) := Module.Free.finsupp R R M
  exact Module.Free.of_equiv (id hequiv.symm)

/--
A "shift" linear equivalence that decomposes a countable direct sum of products.
Maps `⨁ (i : ℕ), M × N` to `M × (⨁ (i : ℕ), N × M)` by extracting the first `M`-component
from the degree-0 summand and shifting the remaining components.
-/
def shiftEquiv (R M N : Type*) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    (⨁ _ : ℕ, M × N) ≃ₗ[R] M × (⨁ _ : ℕ, N × M) := by
  let forwardMap : (⨁ _ : ℕ, M × N) →ₗ[R] M × (⨁ _ : ℕ, N × M) :=
    toModule R ℕ (M × (⨁ _ : ℕ, N × M)) fun i =>
      if i = 0 then
        { toFun := fun ⟨m, n⟩ => (m, lof R ℕ (fun i ↦ N × M) 0 (n, 0))
          map_add' := by
            intro x y
            simp only [Prod.mk_add_mk, Prod.mk.injEq, true_and]
            rw [congrArg (lof R ℕ (fun i ↦ N × M) 0)
              (Prod.mk_zero_add_mk_zero x.2 y.2).symm]
            exact (lof R ℕ (fun i ↦ N × M) 0).map_add (x.2, 0) (y.2, 0)
          map_smul' := by
            intro c x
            simp only [RingHom.id_apply, Prod.smul_mk, Prod.mk.injEq, true_and]
            rw [congrArg (lof R ℕ (fun i ↦ N × M) 0)
              (Prod.smul_mk_zero c x.2).symm]
            exact (lof R ℕ (fun i ↦ N × M) 0).map_smul c (x.2, 0) }
      else
        { toFun := fun ⟨m, n⟩ =>
            (0, lof R ℕ (fun i ↦ N × M) (i - 1) (0, m) +
            lof R ℕ (fun i ↦ N × M) i (n, 0))
          map_add' := by
            intro x y
            simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
            rw [congrArg (lof R ℕ (fun i ↦ N × M) (i - 1))
              (Prod.zero_mk_add_zero_mk x.1 y.1).symm,
              congrArg (lof R ℕ (fun i ↦ N × M) i)
              (Prod.mk_zero_add_mk_zero x.2 y.2).symm,
              (lof R ℕ (fun i ↦ N × M) (i - 1)).map_add (0, x.1) (0, y.1),
              (lof R ℕ (fun i ↦ N × M) i).map_add (x.2, 0) (y.2, 0),
              add_add_add_comm]
          map_smul' := by
            intro c x
            simp only
            rw [congrArg (lof R ℕ (fun i ↦ N × M) (i - 1))
              (Prod.smul_zero_mk c x.1).symm,
              congrArg (lof R ℕ (fun i ↦ N × M) i)
              (Prod.smul_mk_zero c x.2).symm,
              (lof R ℕ (fun i ↦ N × M) (i - 1)).map_smul c (0, x.1),
              (lof R ℕ (fun i ↦ N × M) i).map_smul c (x.2, 0)]
            simp only [RingHom.id_apply, Prod.smul_mk, smul_zero, smul_add] }
  let inv1 : M →ₗ[R] (⨁ _ : ℕ, M × N) :=
    { toFun := fun m => lof R ℕ (fun i ↦ M × N) 0 (m, 0)
      map_add' := by
        intro x y
        rw [congrArg (lof R ℕ (fun i ↦ M × N) 0)
          (Prod.mk_zero_add_mk_zero x y).symm]
        exact (lof R ℕ (fun i ↦ M × N) 0).map_add (x, 0) (y, 0)
      map_smul' := by
        intro c x
        rw [congrArg (lof R ℕ (fun i ↦ M × N) 0)
          (Prod.smul_mk_zero c x).symm]
        exact (lof R ℕ (fun i ↦ M × N) 0).map_smul c (x, 0) }
  let inv2 : (⨁ _ : ℕ, N × M) →ₗ[R] (⨁ _ : ℕ, M × N) :=
    toModule R ℕ (⨁ _ : ℕ, M × N) fun i =>
      { toFun := fun ⟨n, m⟩ =>
          (lof R ℕ (fun i ↦ M × N) i (0, n)) +
          (lof R ℕ (fun i ↦ M × N) (i + 1) (m, 0))
        map_add' := by
          intro x y
          simp only
          rw [congrArg (lof R ℕ (fun i ↦ M × N) i)
            (Prod.zero_mk_add_zero_mk x.1 y.1).symm,
            congrArg (lof R ℕ (fun i ↦ M × N) (i + 1))
            (Prod.mk_zero_add_mk_zero x.2 y.2).symm,
            (lof R ℕ (fun i ↦ M × N) i).map_add (0, x.1) (0, y.1),
            (lof R ℕ (fun i ↦ M × N) (i + 1)).map_add (x.2, 0) (y.2, 0),
            add_add_add_comm]
        map_smul' := by
          intro c x
          simp only [RingHom.id_apply, smul_add]
          rw [congrArg (lof R ℕ (fun i ↦ M × N) i)
            (Prod.smul_zero_mk c x.1).symm,
            congrArg (lof R ℕ (fun i ↦ M × N) (i + 1))
            (Prod.smul_mk_zero c x.2).symm,
            (lof R ℕ (fun i ↦ M × N) i).map_smul c (0, x.1),
            (lof R ℕ (fun i ↦ M × N) (i + 1)).map_smul c (x.2, 0)] }
  let inverseMap : M × (⨁ _ : ℕ, N × M) →ₗ[R] (⨁ _ : ℕ, M × N) :=
    LinearMap.coprod inv1 inv2
  have hapf0 (x : M × N) : forwardMap ((lof R ℕ (fun i ↦ M × N) 0) x) =
      (x.1, lof R ℕ (fun i ↦ N × M) 0 (x.2, 0)) := by
    unfold forwardMap
    simp only [toModule_lof, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
  have hapfi (x : M × N) (i : ℕ) (hi : i ≠ 0) : forwardMap ((lof R ℕ (fun i ↦ M × N) i) x) =
      (0, lof R ℕ (fun i ↦ N × M) (i - 1) (0, x.1) + lof R ℕ (fun i ↦ N × M) i (x.2, 0)) := by
    unfold forwardMap
    simp only [toModule_lof, hi, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
  have hap1 (x : M) : inv1 x =
      lof R ℕ (fun i ↦ M × N) 0 (x, 0) := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inv1]
  have hap2 (x : N × M) (i : ℕ) : inv2 (lof R ℕ (fun i ↦ N × M) i x) =
      (lof R ℕ (fun i ↦ M × N) i (0, x.1)) +
      (lof R ℕ (fun i ↦ M × N) (i + 1) (x.2, 0)) := by
    simp only [toModule_lof, LinearMap.coe_mk, AddHom.coe_mk, inv2]
  have hcomp1 : (LinearMap.fst R M ((⨁ _ : ℕ, N × M))).comp (forwardMap.comp inv2) = 0 := by
    refine linearMap_ext R ?_
    intro i
    apply DFunLike.coe_injective
    by_cases hi : i = 0
    · funext x
      subst hi
      simp only [LinearMap.coe_comp, LinearMap.coe_fst, Function.comp_apply, hap2 _ _, zero_add,
        map_add, hapf0, hapfi _ _ one_ne_zero, tsub_self, Prod.mk_zero_zero, map_zero, add_zero,
        Prod.mk_add_mk, LinearMap.zero_comp, LinearMap.zero_apply]
    · funext x
      simp only [LinearMap.coe_comp, LinearMap.coe_fst, Function.comp_apply, LinearMap.id_comp]
      rw [hap2 x i]
      simp only [map_add, hapfi _ _ hi, Prod.mk_zero_zero, map_zero, zero_add,
        hapfi (x.2, 0) (i + 1) (Nat.cast_add_one_ne_zero i), add_tsub_cancel_right, add_zero,
        Prod.mk_add_mk, LinearMap.zero_apply, inv1, inv2]
  have hcomp2 : (LinearMap.snd R M ((⨁ _ : ℕ, N × M))).comp (forwardMap.comp inv2) = LinearMap.id := by
    refine linearMap_ext R ?_
    intro i
    apply DFunLike.coe_injective
    by_cases hi : i = 0
    · funext x
      subst hi
      simp only [LinearMap.coe_comp, LinearMap.coe_snd, Function.comp_apply, hap2 _ _, zero_add,
        map_add, hapf0, hapfi _ _ one_ne_zero, tsub_self, Prod.mk_zero_zero,
        map_zero, add_zero, Prod.mk_add_mk, LinearMap.id_comp]
      rw [← (lof R ℕ (fun i ↦ N × M) 0).map_add (x.1, 0) (0, x.2)]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    · funext x
      simp only [LinearMap.coe_comp, LinearMap.coe_snd, Function.comp_apply, LinearMap.id_comp]
      rw [hap2 x i]
      have : i + 1 ≠ 0 := (Nat.cast_add_one_ne_zero i)
      simp only [map_add, hapfi _ _ hi, Prod.mk_zero_zero, map_zero, zero_add,
        hapfi (x.2, 0) (i + 1) (Nat.cast_add_one_ne_zero i), add_tsub_cancel_right, add_zero,
        Prod.mk_add_mk]
      rw [← (lof R ℕ (fun i ↦ N × M) i).map_add (x.1, 0) (0, x.2)]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
  have inv_for : inverseMap.comp forwardMap = LinearMap.id := by
    refine linearMap_ext R ?_
    intro i
    apply DFunLike.coe_injective
    by_cases hi : i = 0
    · funext x
      subst hi
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_comp]
      rw [hapf0 x]
      unfold inverseMap inv1 inv2
      simp only [LinearMap.coprod_apply, LinearMap.coe_mk, AddHom.coe_mk, toModule_lof,
        Prod.mk_zero_zero, map_zero, add_zero]
      rw [← (lof R ℕ (fun i ↦ M × N) 0).map_add (x.1, 0) (0, x.2)]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    · funext x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_comp]
      rw [hapfi x i hi]
      unfold inverseMap inv1 inv2
      simp only [LinearMap.coprod_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, toModule_lof,
        Prod.mk_zero_zero, map_zero, zero_add, add_zero]
      have imp : i - 1 + 1 = i := by exact Nat.succ_pred_eq_of_ne_zero hi
      rw [imp, ← (lof R ℕ (fun i ↦ M × N) i).map_add (x.1, 0) (0, x.2)]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
  have for_inv : forwardMap.comp inverseMap = LinearMap.id := by
    apply DFunLike.coe_injective
    funext x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coprod_apply, map_add,
      LinearMap.id_coe, id_eq, inverseMap]
    rw [hap1 x.1, hapf0]
    simp only [Prod.mk_zero_zero, map_zero]
    have : forwardMap (inv2 x.2) = (0, x.2) := by
      have hc1 : (LinearMap.fst R M (⨁ (x : ℕ), N × M) ∘ₗ forwardMap ∘ₗ inv2) x.2 = 0 := by
        rw [hcomp1]
        simp only [LinearMap.zero_apply]
      have hc2 : (LinearMap.snd R M (⨁ (x : ℕ), N × M) ∘ₗ forwardMap ∘ₗ inv2) x.2 = x.2 := by
        rw [hcomp2]
        simp only [LinearMap.id_apply]
      simp at hc1 hc2
      exact Eq.symm (Prod.ext hc1.symm hc2.symm)
    rw [this]
    exact Prod.fst_add_snd x
  exact LinearEquiv.ofLinear forwardMap inverseMap for_inv inv_for


/--
For a projective module \(M\) over a commutative ring \(R\),
there exists a free \(R\)-module \(N\), such that \(M \oplus N\) is free.
-/
theorem exists_directSum_free_free_of_projective (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Projective R M] : ∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N),
    Module.Free R N ∧ Module.Free R (N × M) := by
  obtain ⟨P, _, _, hfree⟩ := proj_iff_split₀ R M
  let N := (⨁ _ : ℕ, (P × M))
  let N' := (⨁ _ : ℕ, (M × P))
  refine ⟨N, inferInstance, inferInstance, (Module.Free.directSum R _), ?_⟩
  have e : N ≃ₗ[R] N × M := by
    unfold N
    exact (DFinsupp.mapRange.linearEquiv (fun i => LinearEquiv.prodComm R P M)).trans <|
      (shiftEquiv R M P).trans <| (LinearEquiv.prodComm R M (⨁ _ : ℕ, (P × M)))
  exact Module.Free.of_equiv e
