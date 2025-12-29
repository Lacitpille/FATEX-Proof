import Mathlib
open List

theorem IsCatenary.of_noetherian_ufd_of_dim_le_three {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [UniqueFactorizationMonoid A] (p q : PrimeSpectrum A) (hpq : p ≤ q) (hq : Order.height q = 0) :
    ∃ n : ℕ, ∀ (l : LTSeries (PrimeSpectrum A)), l.head = p → l.last = q →
    (∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l.toList <+ l'.toList → l' = l) →
    l.toList.length = n := by
  have href : Irreflexive fun (x1 : PrimeSpectrum A) x2 ↦ x1 < x2 := by
    intro x
    exact not_lt_of_ge fun ⦃x_1⦄ a ↦ a
  have hpeq : p = q := by
    have := Order.height_eq_zero.mp hq
    unfold IsMin at this
    exact hpq.antisymm (this hpq)
  use 1
  intro l hl1 hl2 h
  simp only [RelSeries.length_toList, Nat.add_eq_right]
  rw [RelSeries.length_eq_zero href]
  have (x : PrimeSpectrum A) : x ∈ {x | x ∈ l} → x = p := by
    intro hx
    simp at hx
    obtain ⟨n, hn⟩ := Set.mem_range.mp hx
    have hplx : p ≤ x := by
      rw [← hl1, ← hn]
      exact LTSeries.monotone l (Fin.zero_le n)
    have hxlp : x ≤ p := by
      rw [hpeq, ← hl2, ← hn]
      exact LTSeries.monotone l (Fin.le_last n)
    exact (hplx.antisymm hxlp).symm
  exact Set.subsingleton_of_subset_singleton this
