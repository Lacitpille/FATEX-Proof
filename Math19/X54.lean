import Mathlib
/--
Let \\( A \\) be a $\\mathbb{Q}$-algebra.
Suppose that \\( x \\in A \\) and \\( D \\in \\operatorname{Der}(A) \\) are such that \\( Dx = 1 \\) and \\( \\bigcap_{n=1}^{\\infty} x^n A = (0) \\).
Show that \\( x \\) is a non-zero-divisor of \\( A \\).
-/
theorem not_zero_divisor_of_hausdorff_of_der_eq_one (A : Type) [CommRing A] [Algebra ℚ A]
    (x : A) (D : Derivation ℤ A A) (h_dx : D x = 1) (h_hausdorff : IsHausdorff (Ideal.span {x}) A) :
    x ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff]
  intro y hy
  have h0 : D (y * x) = 0 := by rw [hy, D.map_zero]
  have hleb : D (y * x) = D y * x + y * D x := by
    rw [Derivation.leibniz]
    simp
    ring
  rw [hleb, h_dx] at h0
  have : y = x * (- D y) := by
    calc
      y = y * 1 := by rw [mul_one]
      _ = - (D y * x) := add_eq_zero_iff_eq_neg'.mp h0
      _ = x * (- D y) := by ring
  have x_div_y : y ∈ Ideal.span {x} := by
    rw [this]
    refine Ideal.mem_span_singleton'.mpr ?_
    use - D y
    ring
  have (n : ℕ) : y ∈ Ideal.span {x ^ (n + 1)} := by
    induction n with
    | zero =>
      simp
      exact x_div_y
    | succ n ih =>
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp ih
      have : D (a * x ^ (n + 1 + 1)) = 0 := by
        calc
          D (a * x ^ (n + 1 + 1)) = D (a * x ^ (n + 1) * x) := by ring_nf
          _ = D (y * x) := by rw [ha]
          _ = 0 := by rw [hy, D.map_zero]
      have : D a * x ^ (n + 1 + 1) + a * D (x ^ (n + 1 + 1)) = 0 := by
        rw [← this, Derivation.leibniz]
        simp
        ring
      have hxp : D (x ^ (n + 1 + 1)) = (n + 1 + 1) * x ^ (n + 1) * D x := by
        rw [Derivation.leibniz_pow]
        simp
        ring
      have : 0 = D a * x ^ (n + 1 + 1) + y * (n + 1 + 1) := by
        calc
          0 = D a * x ^ (n + 1 + 1) + a * D (x ^ (n + 1 + 1)) := this.symm
          _ = D a * x ^ (n + 1 + 1) + a * ((n + 1 + 1) * x ^ (n + 1) * D x) := by rw [hxp]
          _ = D a * x ^ (n + 1 + 1) + a * x ^ (n + 1) * ((n + 1 + 1) * D x) := by ring
          _ = D a * x ^ (n + 1 + 1) + y * ((n + 1 + 1)) := by rw [ha, h_dx]; ring
      have : y * (n + 1 + 1) = (- D a) * x ^ (n + 1 + 1) := by
        rw [add_comm] at this
        have : y * (n + 1 + 1) = - (D a * x ^ (n + 1 + 1)) := add_eq_zero_iff_eq_neg.mp this.symm
        simpa
      have : y = (n + 1 + 1 : ℚ)⁻¹ • (- D a) * x ^ (n + 1 + 1) := by
        have := congrArg (fun (t : A) => (n + 1 + 1 : ℚ)⁻¹ • t) this
        dsimp at this
        have hQ : (↑n + 1 + 1) * y = (↑n + 1 + 1 : ℚ) • y := by
          rw [Algebra.smul_def]
          simp
        have hunit : IsUnit ((n : ℚ) + 1 + 1) := by
          have : (n : ℚ) + 1 + 1 ≠ 0 := by linarith
          exact isUnit_iff_ne_zero.mpr this
        rw [mul_comm, hQ, ← mul_smul, IsUnit.inv_mul_cancel hunit, one_smul, ← smul_mul_assoc] at this
        exact this
      rw [Ideal.mem_span_singleton']
      use (n + 1 + 1 : ℚ)⁻¹ • (- D a)
      exact this.symm
  have (n : ℕ) : y ≡ 0 [SMOD (Ideal.span {x}) ^ (n + 1) • (⊤ : Submodule A A)] := by
    simp only [smul_eq_mul, Ideal.mul_top]
    rw [SModEq.zero]
    rw [Ideal.span_singleton_pow]
    exact this n
  have (n : ℕ) : y ≡ 0 [SMOD (Ideal.span {x}) ^ n • (⊤ : Submodule A A)] := by
    cases n with
    | zero => simp
    | succ n => exact this n
  exact IsHausdorff.haus (I := Ideal.span {x}) h_hausdorff y this
