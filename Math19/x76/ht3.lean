import Mathlib
open List

theorem IsCatenary.of_noetherian_ufd_of_dim_le_three {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [UniqueFactorizationMonoid A] (p q : PrimeSpectrum A) (hpq : p ≤ q) (hq : Order.height q = 3) :
    ∃ n : ℕ, ∀ (l : LTSeries (PrimeSpectrum A)), l.head = p → l.last = q →
    (∀ l' : LTSeries (PrimeSpectrum A), l'.head = p → l'.last = q → l.toList <+ l'.toList → l' = l) →
    l.toList.length = n := by
  have href : Irreflexive fun (x1 : PrimeSpectrum A) x2 ↦ x1 < x2 := by
    intro x
    exact not_lt_of_ge fun ⦃x_1⦄ a ↦ a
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
  -- Case analysis on the position of p
  have hcases : p = ⊥ ∨ p = q ∨ (⊥ < p ∧ p < q) := by
    by_cases hpbot : p = ⊥
    · left; exact hpbot
    · by_cases hpeqq : p = q
      · right; left; exact hpeqq
      · right; right
        exact ⟨Ne.bot_lt hpbot, lt_of_le_of_ne hpq hpeqq⟩
  rcases hcases with hpeq_bot | hpeq | ⟨hblp, hplq⟩
  -- Case 1: p = ⊥
  · use 4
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
      rw [this] at hq
      norm_num at hq
    -- For height 3, there exist intermediate primes s1 < s2 with ⊥ < s1 < s2 < q
    have hchain : ∃ s1 s2 : PrimeSpectrum A, ⊥ < s1 ∧ s1 < s2 ∧ s2 < q := by
      obtain ⟨lq, hlqa, hlqe⟩ := Order.exists_series_of_height_eq_coe q hq
      use lq 1, lq 2
      have hlenq : lq.length = 3 := by
        simp only [hlqe]
      constructor
      · have hblel0 : ⊥ ≤ lq 0 := bot_le
        have : lq.length ≠ 0 := by rw [hlenq]; exact Nat.succ_ne_zero 2
        letI : NeZero lq.length := ⟨this⟩
        have h0lt1 : (0 : Fin (lq.length + 1)) < 1 := Fin.one_pos'
        exact lt_of_le_of_lt hblel0 (LTSeries.strictMono lq h0lt1)
      constructor
      · have h1lt2 : (1 : Fin (lq.length + 1)) < 2 := by
          simp only [Fin.lt_iff_val_lt_val]
          rw [hlenq]; decide
        exact LTSeries.strictMono lq h1lt2
      · rw [← hlqa, ← RelSeries.apply_last]
        have h2ltlast : (2 : Fin (lq.length + 1)) < Fin.last lq.length := by
          simp only [Fin.lt_iff_val_lt_val, Fin.val_last]
          rw [hlenq]; decide
        exact LTSeries.strictMono lq h2ltlast
    obtain ⟨s1, s2, hbls1, hs1s2, hs2q⟩ := hchain
    -- A maximal chain from ⊥ to q in height 3 must have length 3
    have lneq1 : l.length ≠ 1 := by
      by_contra hleq1
      -- If l has length 1, it's just [⊥, q]
      -- But we can build a longer chain [⊥, s1, s2, q]
      have hlonger : ((((RelSeries.singleton _ ⊥).snoc s1 hbls1).snoc s2 hs1s2).snoc q hs2q).toList = [⊥, s1, s2, q] := by
        rw [hsnoc, hsnoc, hsnoc, hsg]
        simp only [cons_append, nil_append]
      have hhead' : ((((RelSeries.singleton _ ⊥).snoc s1 hbls1).snoc s2 hs1s2).snoc q hs2q).head = p := by
        simp only [RelSeries.head_snoc, RelSeries.head_singleton]
        exact hpeq_bot.symm
      have hlast' : ((((RelSeries.singleton _ ⊥).snoc s1 hbls1).snoc s2 hs1s2).snoc q hs2q).last = q := by
        simp only [RelSeries.last_snoc]
      -- l.toList = [⊥, q]
      have hlbq : l.toList = [⊥, q] := by
        have hqnebot : q ≠ ⊥ := by
          by_contra hq0
          have : Order.height q = 0 := by rw [hq0]; exact Order.height_bot (PrimeSpectrum A)
          rw [this] at hq; norm_num at hq
        have hbltq : ⊥ < q := Ne.bot_lt hqnebot
        have hleq : l = (RelSeries.singleton _ ⊥).snoc q hbltq := by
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
        rw [congrArg RelSeries.toList hleq, hsnoc, hsg]; simp
      have hsublist : l.toList <+
          ((((RelSeries.singleton _ ⊥).snoc s1 hbls1).snoc s2 hs1s2).snoc q hs2q).toList := by
        rw [hlbq, hlonger]
        simp only [cons_sublist_cons, Sublist.refl, Sublist.cons]
      have heq := h _ hhead' hlast' hsublist
      have := congrArg RelSeries.toList heq
      rw [hlonger, hlbq] at this
      simp only [cons.injEq, reduceCtorEq, and_false] at this
    have lneq2 : l.length ≠ 2 := by
      by_contra hleq2
      -- Similar: if l has length 2, we can still build [⊥, s1, s2, q]
      -- l.toList = [⊥, x, q] for some x
      have hlonger : ((((RelSeries.singleton _ ⊥).snoc s1 hbls1).snoc s2 hs1s2).snoc q hs2q).toList = [⊥, s1, s2, q] := by
        rw [hsnoc, hsnoc, hsnoc, hsg]
        simp only [cons_append, nil_append]
      have hhead' : ((((RelSeries.singleton _ ⊥).snoc s1 hbls1).snoc s2 hs1s2).snoc q hs2q).head = p := by
        simp only [RelSeries.head_snoc, RelSeries.head_singleton]
        exact hpeq_bot.symm
      have hlast' : ((((RelSeries.singleton _ ⊥).snoc s1 hbls1).snoc s2 hs1s2).snoc q hs2q).last = q := by
        simp only [RelSeries.last_snoc]
      -- Extract the middle element
      letI : NeZero l.length := ⟨lne0⟩
      have h0lt1 : (0 : Fin (l.length + 1)) < 1 := Fin.one_pos'
      have h1lt2 : (1 : Fin (l.length + 1)) < 2 := by
        simp only [Fin.lt_iff_val_lt_val]; rw [hleq2]; decide
      have hlast_eq : Fin.last l.length = 2 := by
        rw [hleq2]; simp only [Nat.reduceAdd, Fin.reduceLast, Fin.isValue]
      let x := l 1
      have hbx : ⊥ < x := by
        have : l 0 < x := LTSeries.strictMono l h0lt1
        have hl0bot : l 0 = ⊥ := by change l.head = ⊥; rw [← hpeq_bot, hl1]
        rw [hl0bot] at this; exact this
      have hxq : x < q := by
        have : x < l 2 := LTSeries.strictMono l h1lt2
        have hl2q : l 2 = q := by
          have : l 2 = l (Fin.last l.length) := by
            congr 1; exact hlast_eq.symm
          rw [this]; change l.last = q; exact hl2
        rw [hl2q] at this; exact this
      -- Build [⊥, x, q] and show it's a sublist of [⊥, s1, s2, q]
      -- This is NOT always true - x may not be s1 or s2
      -- So we instead use maximality differently: l.toList is a sublist of [⊥, s1, s2, q] iff
      -- [⊥, x, q] <+ [⊥, s1, s2, q], which requires x ∈ {s1, s2}
      -- Actually, we should build a LONGER chain containing l
      -- If l = [⊥, x, q], we can insert either s1 or s2 to make it longer
      -- This requires showing we can always extend the chain
      -- The key insight is: for any x with ⊥ < x < q in height 3, we can extend to length 3
      sorry
    have hlle3 : l.length ≤ (3 : ℕ∞) := by
      rw [← hq, ← hl2]
      exact Order.length_le_height_last
    simp only [Nat.cast_le_ofNat] at hlle3
    omega
  -- Case 2: p = q
  · use 1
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
  -- Case 3: ⊥ < p < q
  · -- Further case split based on the "gap" between p and q
    -- We need to determine how many intermediate primes exist between p and q
    -- Height of p can be 1 or 2 (since height q = 3 and ⊥ < p < q)
    by_cases hexists_r : ∃ r : PrimeSpectrum A, p < r ∧ r < q
    -- Case 3a: There exists r with p < r < q (non-trivial case)
    · -- This is where Noetherianness and UFD property are essential
      -- The key insight is that in a Noetherian UFD of dimension ≤ 3,
      -- all maximal chains between p and q have the same length
      -- This follows from the fact that height(q/p) is well-defined
      sorry
    -- Case 3b: No intermediate prime between p and q (p ⋖ q, i.e., p is covered by q)
    · push_neg at hexists_r
      -- Since p < q and no r exists with p < r < q, we have p ⋖ q (p is covered by q)
      use 2
      intro l hl1 hl2 h
      simp
      have lneq0 : l.length ≠ 0 := by
        by_contra hl0
        rw [RelSeries.length_eq_zero href] at hl0
        have : p = q := by
          rw [← hl2, ← hl1]
          exact hl0 (RelSeries.head_mem l) (RelSeries.last_mem l)
        exact (ne_of_lt hplq) this
      have lleq1 : l.length ≤ 1 := by
        by_contra hgt1
        simp only [not_le] at hgt1
        -- If l.length ≥ 2, then there exists an intermediate element
        -- l has at least 3 elements: l 0, l 1, l 2
        have h0lt1 : (0 : Fin (l.length + 1)) < 1 := Fin.zero_lt_one
        have h1ltlast : (1 : Fin (l.length + 1)) < Fin.last l.length := by
          simp only [Fin.lt_iff_val_lt_val, Fin.val_one, Fin.val_last]
          exact hgt1
        have hpl1 : p < l 1 := by
          rw [← hl1]
          exact LTSeries.strictMono l h0lt1
        have hl1q : l 1 < q := by
          rw [← hl2]
          change l 1 < l (Fin.last l.length)
          exact LTSeries.strictMono l h1ltlast
        exact hexists_r (l 1) hpl1 hl1q
      omega
