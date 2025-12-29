import Mathlib
open scoped TensorProduct
/--
Let $A$ be the ring $k[[x_1, \dots, x_n]]$, where $k$ is a field, $n \in \mathbb{N}$, $n \ne 0$.
Show that there is \textbf{no} isomorphism
\[
A \otimes_k A \cong k[[x_1, \dots, x_n, y_1, \dots, y_n]].
\]
-/
theorem isEmpty_mvPowerSeries_tensor_mvPowerSeries_algEquiv
    {k : Type} [Field k] (n : ℕ) (hn : n ≠ 0) :
    ¬ IsNoetherian k ((MvPowerSeries (Fin n) k) ⊗[k] (MvPowerSeries (Fin n) k)) := by
  intro h
  haveI : Module.Finite k ((MvPowerSeries (Fin n) k) ⊗[k] (MvPowerSeries (Fin n) k)) := inferInstance
  let f : MvPowerSeries (Fin n) k →ₗ[k] (MvPowerSeries (Fin n) k) ⊗[k] (MvPowerSeries (Fin n) k) :=
    TensorProduct.mk k _ _ 1
  have hf : Function.Injective f := by
    intro x y hxy
    have key := @TensorProduct.smul_tmul k k (MvPowerSeries (Fin n) k) (MvPowerSeries (Fin n) k) _ _ _ _ _ _ _ _
    simp only at hxy
    have h1 : (1 : MvPowerSeries (Fin n) k) ≠ 0 := one_ne_zero
    exact TensorProduct.tmul_eq_tmul_iff.mp hxy h1
  haveI : Module.Finite k (MvPowerSeries (Fin n) k) := Module.Finite.of_injective f hf
  have hinf : Infinite ((Fin n) →₀ ℕ) := by
    haveI : Nonempty (Fin n) := ⟨0, Nat.pos_of_ne_zero hn⟩
    exact Finsupp.infinite_of_right
  have hnotfin : ¬ Module.Finite k (MvPowerSeries (Fin n) k) := by
    intro hfin
    have hli : LinearIndependent k (fun (s : (Fin n) →₀ ℕ) => MvPowerSeries.monomial k s 1) := by
      rw [linearIndependent_iff']
      intro S g hg i hi
      have heq := MvPowerSeries.ext_iff.mp hg i
      simp only [map_sum, map_smul, MvPowerSeries.coeff_monomial, smul_eq_mul,
        mul_ite, mul_one, mul_zero, MvPowerSeries.coeff_zero, Finset.sum_ite_eq, hi, ↓reduceIte] at heq
      exact heq
    have ⟨s, hs⟩ := (Module.finite_def).mp hfin
    have hfin' : Set.Finite (Set.range fun (m : (Fin n) →₀ ℕ) => MvPowerSeries.monomial k m 1) :=
      hli.finite_of_le_span_finite s.finite_toSet (by rw [hs]; exact fun _ _ => trivial)
    rw [Set.finite_range_iff] at hfin'
    · exact hinf.false
    · intro s1 s2 heq
      have : MvPowerSeries.monomial k s1 1 s1 = MvPowerSeries.monomial k s2 1 s1 := by rw [heq]
      simp only [MvPowerSeries.coeff_monomial_same, MvPowerSeries.coeff_monomial] at this
      exact (ite_eq_left_iff.mp this.symm (by simp)).symm
  exact hnotfin ‹Module.Finite k (MvPowerSeries (Fin n) k)›
