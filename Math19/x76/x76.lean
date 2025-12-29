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
Let $A$ be a Noetherian UFD of dimension $d \\leq 3$. Prove that $A$ is catenary.
-/
theorem IsCatenary.of_noetherian_ufd_of_dim_le_three {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [UniqueFactorizationMonoid A] (h : ringKrullDim A ≤ 3) : IsCatenary A := by
  have hsg (x : PrimeSpectrum A) : (RelSeries.singleton (· < ·) x).toList = [x] := by
    simp [RelSeries.toList, RelSeries.singleton]
  have hsnoc (l₀ : LTSeries (PrimeSpectrum A)) (x : PrimeSpectrum A) (hxl : l₀.last < x) :
      (l₀.snoc x hxl).toList = l₀.toList ++ [x] := by
    simp only [RelSeries.snoc, RelSeries.append, RelSeries.toList, RelSeries.singleton]
    rw [List.ofFn_add]
    congr 1
    · ext i
      simp [Fin.append, Fin.addCases]
    · ext i
      simp [Fin.append, Fin.addCases]
  have href : Irreflexive fun (x1 : PrimeSpectrum A) x2 ↦ x1 < x2 := by
    intro x
    exact not_lt_of_ge fun ⦃x_1⦄ a ↦ a
  intro p q hpq
  have htq0 (h0 : Order.height q = 0) :
      ∃ n : ℕ, ∀ (l : LTSeries (PrimeSpectrum A)), l.head = p → l.last = q →
      (∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l.toList <+ l'.toList → l' = l) →
      l.toList.length = n := by
    have hpeq : p = q := by
      have := Order.height_eq_zero.mp h0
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
  have htq1 (h1 : Order.height q = 1) :
      ∃ n : ℕ, ∀ (l : LTSeries (PrimeSpectrum A)), l.head = p → l.last = q →
      (∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l.toList <+ l'.toList → l' = l) →
      l.toList.length = n := by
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
      rw [h1] at htq_ge_one
      norm_num at htq_ge_one
    cases this with
    | inl hpeq_bot =>
      use 2
      intro l hl1 hl2 h
      simp only [RelSeries.length_toList, Nat.reduceEqDiff]
      have ll1 : l.length ≤ (1 : ℕ∞) := by
        rw [← h1, ← hl2]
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
        rw [this] at h1
        norm_num at h1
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
  have htq2 (h2 : Order.height q = 2) :
      ∃ n : ℕ, ∀ (l : LTSeries (PrimeSpectrum A)), l.head = p → l.last = q →
      (∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l.toList <+ l'.toList → l' = l) →
      l.toList.length = n := by
    have : (p = ⊥ ∨ p = q) ∨ ¬ (p = ⊥ ∨ p = q) := by exact Or.symm (em' (p = ⊥ ∨ p = q))
    cases this with
    | inl hcase =>
      cases hcase with
      | inl hpeq_bot =>
        use 3
        intro l hl1 hl2 h
        simp
        have lne0 : l.length ≠ 0 := by
          by_contra hl0
          rw [RelSeries.length_eq_zero href] at hl0
          have : q = ⊥ := by
            rw [← hl2, ← hpeq_bot, ← hl1]
            exact hl0 (RelSeries.last_mem l) (RelSeries.head_mem l)
          have : Order.height q = 0 := by
            rw [Order.height_eq_zero, this]
            exact isMin_bot
          rw [this] at h2
          norm_num at h2
        have lge2 : l.length ≠ 1 := by
          have : ∃ s : PrimeSpectrum A, ⊥ < s ∧ s < q := by
            obtain ⟨l, hlla, hlle⟩ := Order.exists_series_of_height_eq_coe q h2
            use l 1
            constructor
            · have hblel0 : ⊥ ≤ l 0 := bot_le
              have : l.length ≠ 0 := by
                rw [hlle]
                exact (Nat.zero_ne_add_one 1).symm
              letI : NeZero l.length := ⟨this⟩
              have h0lt1 : (0 : Fin (l.length + 1)) < 1 := Fin.one_pos'
              have hl0ltl1 : l 0 < l 1 := LTSeries.strictMono l h0lt1
              exact lt_of_le_of_lt hblel0 hl0ltl1
            · rw [← hlla]
              rw [← RelSeries.apply_last]
              have : (1 : Fin (l.length + 1)) < Fin.last l.length :=
                hlle ▸ (by decide : (1 : Fin 3) < Fin.last 2)
              exact LTSeries.strictMono l this
          obtain ⟨s, hsbl, hslq⟩ := this
          have hhead : (((RelSeries.singleton _ ⊥).snoc s hsbl).snoc q hslq).head = p := by
            simp only [RelSeries.head_snoc, RelSeries.head_singleton]
            exact hpeq_bot.symm
          have hlast : (((RelSeries.singleton _ ⊥).snoc s hsbl).snoc q hslq).last = q := by
            simp only [RelSeries.last_snoc]
          have hbsq : (((RelSeries.singleton _ ⊥).snoc s hsbl).snoc q hslq).toList = [⊥, s, q] := by
            rw [hsnoc, hsnoc, hsg]
            simp only [cons_append, nil_append]
          by_contra hleq1
          have hlbq : l.toList = [⊥, q] := by
            have : q ≠ ⊥ := by
              by_contra hq0
              have : Order.height q = 0 := by
                rw [hq0]
                exact Order.height_bot (PrimeSpectrum A)
              rw [this] at h2
              norm_num at h2
            have : ⊥ < q := Ne.bot_lt this
            have : l = (RelSeries.singleton _ ⊥).snoc q this := by
              apply RelSeries.ext
              · funext n
                by_cases hn : n = 0
                · subst hn
                  simp
                  change l.head = ⊥
                  rw [← hpeq_bot, hl1]
                · have hn1 : n = 1 := by
                    have hlen2 : l.length + 1 = 2 := by omega
                    have hn1' : n.val < 2 := hlen2 ▸ n.isLt
                    have : n.val = 0 ∨ n.val = 1 := by omega
                    rcases this with h0 | h1
                    · exfalso; exact hn (Fin.ext h0)
                    · have h12 : (1 : Fin (l.length + 1)).val = 1 := by
                        show 1 % (l.length + 1) = 1
                        rw [hleq1]
                      exact Fin.ext (h1.trans h12.symm)
                  subst hn1
                  have : 1 % (l.length + 1) = 1 := by rw [hleq1]
                  simp [this, Fin.cast]
                  have : 1 = Fin.last l.length := by
                    rw [hleq1]
                    simp
                  rw [this]
                  change l.last = q
                  rw [hl2]
              · simp only [RelSeries.snoc_length, RelSeries.singleton_length, zero_add]
                exact hleq1
            rw [congrArg RelSeries.toList this, hsnoc, hsg]
            simp
          have : RelSeries.toList l <+
              (((RelSeries.singleton LT.lt ⊥).snoc s hsbl).snoc q hslq).toList := by
            rw [hlbq, hbsq]
            simp only [cons_sublist_cons, Sublist.refl, Sublist.cons]
          have hlbsq := h (((RelSeries.singleton _ ⊥).snoc s hsbl).snoc q hslq) hhead hlast this
          have := congrArg RelSeries.toList hlbsq
          rw [hbsq, hlbq] at this
          simp at this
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
    | inr hp =>
      push_neg at hp
      have hblp : ⊥ < p := Ne.bot_lt hp.1
      have hplq : p < q := lt_of_le_of_ne hpq hp.2
      use 2
      intro l hl1 hl2 h
      simp
      have lneq0 : l.length ≠ 0 := by
        by_contra hl0
        rw [RelSeries.length_eq_zero href] at hl0
        have : p = q := by
          rw [← hl2, ← hl1]
          exact hl0 (RelSeries.head_mem l) (RelSeries.last_mem l)
        exact hp.2 this
      by_contra lneq1
      · exact l.length.decEq 1
      · have : 2 ≤ l.length := (Nat.two_le_iff l.length).mpr ⟨lneq0, lneq1⟩
        have h3le : 3 ≤ (l.cons ⊥ (hl1.symm ▸ hblp)).length := by
          simp only [RelSeries.cons_length, Nat.reduceLeDiff]
          exact this
        have : 3 ≤ Order.height q := by
          have : (l.cons ⊥ (hl1.symm ▸ hblp)).last = q := by
            simp only [RelSeries.last_cons]
            exact hl2
          exact this ▸ (Nat.ofNat_le_cast.mpr h3le).trans (Order.length_le_height_last)
        rw [h2] at this
        norm_num at this
