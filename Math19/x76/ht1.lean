import Mathlib
open List

theorem IsCatenary.of_noetherian_ufd_of_dim_le_three {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [UniqueFactorizationMonoid A] (p q : PrimeSpectrum A) (hpq : p ≤ q) (hq : Order.height q = 1) :
    ∃ n : ℕ, ∀ (l : LTSeries (PrimeSpectrum A)), l.head = p → l.last = q →
    (∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l.toList <+ l'.toList → l' = l) →
    l.toList.length = n := by
  have href : Irreflexive fun (x1 : PrimeSpectrum A) x2 ↦ x1 < x2 := by
    intro x
    exact not_lt_of_ge fun ⦃x_1⦄ a ↦ a
  have : p = ⊥ ∨ p = q := by
    by_contra hp
    push_neg at hp
    have hblp : ⊥ < p := Ne.bot_lt hp.1
    have hplq : p < q := lt_of_le_of_ne hpq hp.2
    have htq_ge_one : 2 ≤ Order.height q := by
      have hle : (((RelSeries.singleton _ ⊥).snoc p hblp).snoc q hplq).length = (2 : ℕ∞) := by
        simp only [RelSeries.snoc_length, RelSeries.singleton_length,
          zero_add, Nat.reduceAdd, Nat.cast_ofNat]
      have hla : (((RelSeries.singleton _ ⊥).snoc p hblp).snoc q hplq).last ≤ q := fun ⦃x⦄ a ↦ a
      rw [← hle]
      exact Order.length_le_height hla
    rw [hq] at htq_ge_one
    norm_num at htq_ge_one
  cases this with
  | inl hpeq_bot =>
    use 2
    intro l hl1 hl2 h
    simp only [RelSeries.length_toList, Nat.reduceEqDiff]
    have ll1 : l.length ≤ (1 : ℕ∞) := by
      rw [← hq, ← hl2]
      exact Order.length_le_height_last
    have ln0 : l.length ≠ 0 := by
      by_contra hl0
      rw [RelSeries.length_eq_zero href] at hl0
      have : q = ⊥ := by
        rw [← hl2, ← hpeq_bot, ← hl1]
        exact hl0 (RelSeries.last_mem l) (RelSeries.head_mem l)
      have : Order.height q = 0 := by
        rw [Order.height_eq_zero, this]
        exact isMin_bot
      rw [this] at hq
      norm_num at hq
    rw [← Nat.one_le_iff_ne_zero] at ln0
    have : l.length ≤ 1 := by
      simp only [Nat.cast_le_one] at ll1
      exact ll1
    exact this.antisymm ln0
  | inr hpeq =>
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
