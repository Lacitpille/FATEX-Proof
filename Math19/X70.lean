import Mathlib
/--
All rings considered are noetherian.
Show that if \\( R \\) is an integral domain contained in the local ring \\( (S, Q) \\),
then there is a minimal prime of \\( S \\) contracting to \\( 0 \\) in \\( R \\).
-/
theorem exists_minimalPrime_map_zero (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra R S] [NoZeroSMulDivisors R S] :
    ∃ (p : minimalPrimes S), Ideal.comap (algebraMap R S) p.1 = ⊥ := by
  have hfin := minimalPrimes.finite_of_isNoetherianRing S
  have (p : Ideal S) (hp : p ∈ minimalPrimes S) : Ideal.IsPrime (p.comap (algebraMap R S)) := by
    have : Ideal.IsPrime p := Ideal.minimalPrimes_isPrime hp
    exact Ideal.IsPrime.under R p
  let U : Set (Ideal R) := (Ideal.comap (algebraMap R S)) '' minimalPrimes S
  letI : Nontrivial S := IsLocalRing.toNontrivial
  have U_ne : U.Nonempty := by
    have : (minimalPrimes S).Nonempty := by
      unfold minimalPrimes
      have := Ideal.nonempty_minimalPrimes (R := S) (I := ⊥) bot_ne_top
      exact Set.nonempty_coe_sort.mp this
    exact Set.Nonempty.image (Ideal.comap (algebraMap R S)) this
  have : U.Finite := Set.Finite.image (Ideal.comap (algebraMap R S)) hfin
  have : Fintype U := by exact this.fintype
  have intersec0 : sInf U = ⊥ := by
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_sInf] at hx
      have : x = 0 := by
        have : (algebraMap R S) x ∈ sInf (minimalPrimes S) := by
          rw [Ideal.mem_sInf]
          intro p hp
          have : x ∈ Ideal.comap (algebraMap R S) p := by
            have : Ideal.comap (algebraMap R S) p ∈ U :=
              Set.mem_image_of_mem (Ideal.comap (algebraMap R S)) hp
            exact hx this
          exact Ideal.mem_comap.mp this
        unfold minimalPrimes at this
        rw [Ideal.sInf_minimalPrimes (R := S) (I := ⊥)] at this
        simp [Ideal.radical] at this
        obtain ⟨n, hn⟩ := this
        have hinj : Function.Injective (algebraMap R S) :=
          FaithfulSMul.algebraMap_injective R S
        have : x ^ n = 0 := by
          apply hinj
          simp
          exact hn
        exact pow_eq_zero this
      exact this
    · simp
  have : ⊥ ∈ U := by
    have : ⊥ ∈ U.toFinset.val := by
      apply (Ideal.multiset_prod_eq_bot (R := R) (s := U.toFinset.val)).mp
      have h1 : U.toFinset.val.prod ≤ U.toFinset.val.inf := Ideal.multiset_prod_le_inf
      have h2 : U.toFinset.val.inf = ⊥ := by
        have : sInf U = U.toFinset.val.inf := by
          have hs : U.toFinset.Nonempty := by
            simp
            exact U_ne
          have := Finset.inf_id_eq_sInf U.toFinset
          simp at this
          rw [← this]
          rw [Finset.inf_def]
          simp
        rw [← intersec0]
        exact this.symm
      rw [h2] at h1
      exact bot_unique h1
    simpa
  rw [Set.mem_image] at this
  obtain ⟨p, hpmin, hpcop⟩ := this
  use ⟨p, hpmin⟩
