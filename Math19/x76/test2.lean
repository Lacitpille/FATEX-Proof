import Mathlib
open List
/-- A ring $R$ is said to be \\textit{catenary} if for any pair of prime ideals $\\mathfrak{p} \\subset
  \\mathfrak{q}$, there exists an integer bounding the lengths of all finite chains of prime ideals
  $\\mathfrak{p} = \\mathfrak{p}_0 \\subset \\mathfrak{p}_1 \\subset \\dots \\subset \\mathfrak{p}_e =
  \\mathfrak{q}$ and all maximal such chains have the same length. -/
def IsCatenary (R : Type) [CommRing R] : Prop :=
  ∀ p q : PrimeSpectrum R, p ≤ q →
  ∃ n : ℕ, ∀ (l : LTSeries (PrimeSpectrum R)), l.head = p → l.last = q →
  (∀ l' : LTSeries (PrimeSpectrum R), l'.head = p → l'.last = q → l.toList <+ l'.toList → l' = l) →
  l.toList.length = n
/--
Let $A$ be a Noetherian UFD of dimension $d = 1$. Prove that $A$ is catenary.
-/
theorem IsCatenary.of_noetherian_ufd_of_dim_le_three {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [UniqueFactorizationMonoid A] (h : ringKrullDim A = 1) : IsCatenary A := by
  intro p q hpq
  have htq : Order.height q ≤ (1 : WithBot ℕ∞) := by
    unfold ringKrullDim at h
    rw [← h]
    exact Order.height_le_krullDim q
  use (Order.height q).toNat + 1
  intro l hl1 hl2 hmax
  by_cases hq0 : Order.height q = 0
  · -- Case: height q = 0, so p = q and l has length 0
    have hpeq : p = q := by
      have := Order.height_eq_zero.mp hq0
      exact hpq.antisymm (this hpq)
    simp only [RelSeries.length_toList]
    have hlen0 : l.length = 0 := by
      rw [RelSeries.length_eq_zero]
      intro x hx y hy
      obtain ⟨nx, hnx⟩ := Set.mem_range.mp hx
      obtain ⟨ny, hny⟩ := Set.mem_range.mp hy
      have hplx : p ≤ x := by rw [← hl1, ← hnx]; exact LTSeries.monotone l (Fin.zero_le nx)
      have hxlp : x ≤ p := by rw [hpeq, ← hl2, ← hnx]; exact LTSeries.monotone l (Fin.le_last nx)
      have hply : p ≤ y := by rw [← hl1, ← hny]; exact LTSeries.monotone l (Fin.zero_le ny)
      have hylp : y ≤ p := by rw [hpeq, ← hl2, ← hny]; exact LTSeries.monotone l (Fin.le_last ny)
      have hxeqp : x = p := hplx.antisymm hxlp
      have hyeqp : y = p := hply.antisymm hylp
      rw [hxeqp, hyeqp]
    simp only [hlen0, hq0]
    rfl
  · -- Case: height q ≠ 0
    have hq1 : Order.height q = 1 := by
      rcases hq_eq : Order.height q with _ | n
      · simp only [Order.height_eq_zero, hq_eq, reduceCtorEq] at hq0
      · simp only [WithBot.coe_le_coe] at htq
        rcases n with _ | m
        · simp only [Order.height_eq_zero, hq_eq, reduceCtorEq] at hq0
        · simp only [ENat.coe_le_coe] at htq
          have hm : m ≤ 1 := htq
          have hm0 : m ≠ 0 := by
            intro heq
            rw [heq] at hq_eq
            simp only [Order.height_eq_zero, Nat.cast_zero, hq_eq, reduceCtorEq] at hq0
          omega
    simp only [RelSeries.length_toList, hq1]
    rfl
    by_cases hp0 : Order.height p = 0
    · -- height p = 0 and height q = 1
      have hl_len_le : l.length ≤ 1 := by
        by_contra hlen
        push_neg at hlen
        have hlen2 : 2 ≤ l.length := hlen
        have h01 : (0 : Fin (l.length + 1)) < ⟨1, by omega⟩ := by simp
        have h12 : (⟨1, by omega⟩ : Fin (l.length + 1)) < ⟨2, by omega⟩ := by simp
        have hplt1 : p < l ⟨1, by omega⟩ := by rw [← hl1]; exact l.strictMono h01
        have h1lt2 : l ⟨1, by omega⟩ < l ⟨2, by omega⟩ := l.strictMono h12
        have hht1 : Order.height (l ⟨1, by omega⟩) ≥ 1 := by
          rw [Order.one_le_height_iff]
          exact ⟨p, hplt1⟩
        have hht2 : Order.height (l ⟨2, by omega⟩) ≥ 2 := by
          have h1_lt_top : Order.height (l ⟨1, by omega⟩) < ⊤ := by
            have : Order.height (l ⟨1, by omega⟩) ≤ Order.height q := Order.height_mono
              (LTSeries.monotone l (Fin.le_last _) |>.trans (le_of_eq hl2.symm))
            calc Order.height (l ⟨1, by omega⟩) ≤ Order.height q := this
                 _ = 1 := hq1
                 _ < ⊤ := by simp
          have hlt : Order.height (l ⟨1, by omega⟩) < Order.height (l ⟨2, by omega⟩) :=
            Order.height_strictMono h1_lt_top h1lt2
          have : (1 : WithBot ℕ∞) < Order.height (l ⟨2, by omega⟩) := lt_of_le_of_lt hht1 hlt
          exact this
        have hle2q : l ⟨2, by omega⟩ ≤ q := by rw [← hl2]; exact LTSeries.monotone l (Fin.le_last _)
        have hhtq : Order.height q ≥ 2 := le_trans hht2 (Order.height_mono hle2q)
        rw [hq1] at hhtq
        norm_cast at hhtq
      omega
    · -- height p ≠ 0, so height p = 1 = height q, meaning p = q
      have hp1 : Order.height p = 1 := by
        have hple1 : Order.height p ≤ 1 := le_trans (Order.height_mono hpq) (le_of_eq hq1)
        rcases hp_eq : Order.height p with _ | n
        · simp only [Order.height_eq_zero, hp_eq, reduceCtorEq] at hp0
        · simp only [WithBot.coe_le_coe] at hple1
          rcases n with _ | m
          · simp only [Order.height_eq_zero, hp_eq, reduceCtorEq] at hp0
          · simp only [ENat.coe_le_coe] at hple1
            have hm : m ≤ 1 := hple1
            have hm0 : m ≠ 0 := by
              intro heq
              rw [heq] at hp_eq
              simp only [Order.height_eq_zero, Nat.cast_zero, hp_eq, reduceCtorEq] at hp0
            omega
      have hpeq : p = q := by
        apply hpq.antisymm
        by_contra hne
        have hpltq : p < q := lt_of_le_of_ne hpq hne
        have hp_lt_top : Order.height p < ⊤ := by rw [hp1]; simp
        have : Order.height p < Order.height q := Order.height_strictMono hp_lt_top hpltq
        rw [hp1, hq1] at this
        exact lt_irrefl 1 this
      have hlen0 : l.length = 0 := by
        rw [RelSeries.length_eq_zero]
        intro x hx y hy
        obtain ⟨nx, hnx⟩ := Set.mem_range.mp hx
        obtain ⟨ny, hny⟩ := Set.mem_range.mp hy
        have hplx : p ≤ x := by rw [← hl1, ← hnx]; exact LTSeries.monotone l (Fin.zero_le nx)
        have hxlp : x ≤ p := by rw [hpeq, ← hl2, ← hnx]; exact LTSeries.monotone l (Fin.le_last nx)
        have hply : p ≤ y := by rw [← hl1, ← hny]; exact LTSeries.monotone l (Fin.zero_le ny)
        have hylp : y ≤ p := by rw [hpeq, ← hl2, ← hny]; exact LTSeries.monotone l (Fin.le_last ny)
        have hxeqp : x = p := hplx.antisymm hxlp
        have hyeqp : y = p := hply.antisymm hylp
        rw [hxeqp, hyeqp]
      simp [hlen0]
