import Mathlib

lemma aux (A : Type) [CommRing A] (h : ∀ I : Ideal A, I.IsPrincipal → I ^ 2 = I) :
    (∀ I : Ideal A, I.FG → ∃ e : A, e = e ^ 2 ∧ I = Ideal.span {e}) := by
  classical
  intro I hFG
  obtain ⟨s, hs⟩ := hFG
  induction s using Finset.induction_on generalizing I with
  | empty =>
    simp only [Finset.coe_empty] at hs
    rw [← hs]
    refine ⟨0, by ring, ?_⟩
    simp only [Ideal.span_empty, Set.singleton_zero, Ideal.span_zero]
  | @insert a s ha ih =>
    rw [Finset.coe_insert] at hs
    -- First, get idempotent for span(s) by IH
    specialize ih (Ideal.span ↑s) rfl
    obtain ⟨f, hf_idem, hf_span⟩ := ih
    -- Get idempotent for span{a} from h
    have hPa : (Ideal.span ({a} : Set A)) ^ 2 = Ideal.span {a} := h _ ⟨a, rfl⟩
    -- From (a)² = (a), we get a = r * a² for some r
    have hpow : Ideal.span ({a} : Set A) ^ 2 = Ideal.span {a * a} := by
      rw [sq, Ideal.span_singleton_mul_span_singleton]
    rw [hpow] at hPa
    have ha_mem : a ∈ Ideal.span ({a * a} : Set A) := by rw [hPa]; exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at ha_mem
    obtain ⟨r, hr⟩ := ha_mem
    -- hr : a = a * a * r
    -- Let e = a * r, then e is idempotent
    set e := a * r with he_def
    -- Show e² = e: e² = (ar)² = a²r² = a·ar·r = a·a·r·r = (a²r)r = ar = e
    have he_sq : e = e ^ 2 := by
      rw [sq, he_def]
      have key : a = a * a * r := hr
      calc a * r = (a * a * r) * r := by rw [← key]
        _ = (a * r) * (a * r) := by ring
    -- Show span{a} = span{e}
    have he_in_a : e ∈ Ideal.span ({a} : Set A) := by
      rw [Ideal.mem_span_singleton]; exact ⟨r, rfl⟩
    have ha_in_e : a ∈ Ideal.span ({e} : Set A) := by
      rw [Ideal.mem_span_singleton]
      -- Need x such that a = x * e. We have a = e * a. Since commutative, a * e = e * a = a.
      refine ⟨a, ?_⟩
      rw [he_def, mul_comm, ← mul_assoc]
      exact hr
    have hspan_a_eq_e : Ideal.span ({a} : Set A) = Ideal.span {e} := by
      apply le_antisymm
      · rw [Ideal.span_le, Set.singleton_subset_iff]; exact ha_in_e
      · rw [Ideal.span_le, Set.singleton_subset_iff]; exact he_in_a
    -- Now use hint: for idempotents e and f, (e, f) = (e + f - ef) where e + f - ef is idempotent
    set g := e + f - e * f with hg_def
    -- Show g is idempotent using e² = e and f² = f
    have he2 : e * e = e := by
      have h1 : e ^ 2 = e := he_sq.symm
      rwa [sq] at h1
    have hf2 : f * f = f := by
      have h1 : f ^ 2 = f := hf_idem.symm
      rwa [sq] at h1
    -- g² = (e + f - ef)²
    have hg_sq : g = g ^ 2 := by
      have he_pow : e ^ 2 = e := he_sq.symm
      have hf_pow : f ^ 2 = f := hf_idem.symm
      rw [hg_def]
      ring_nf
      simp only [he_pow, hf_pow, he2, hf2]
      ring
    -- g ∈ span{e, f} since g = e + f - ef
    have hg_in_ef : g ∈ Ideal.span ({e} : Set A) ⊔ Ideal.span {f} := by
      rw [hg_def]
      have he_mem : e ∈ Ideal.span ({e} : Set A) ⊔ Ideal.span {f} :=
        Submodule.mem_sup_left (Ideal.subset_span rfl)
      have hf_mem : f ∈ Ideal.span ({e} : Set A) ⊔ Ideal.span {f} :=
        Submodule.mem_sup_right (Ideal.subset_span rfl)
      have hef_mem : e * f ∈ Ideal.span ({e} : Set A) ⊔ Ideal.span {f} :=
        Ideal.mul_mem_right _ _ he_mem
      exact Submodule.sub_mem _ (Submodule.add_mem _ he_mem hf_mem) hef_mem
    -- e ∈ span{g}: need c such that c * g = e
    -- e * g = e * (e + f - ef) = e² + ef - e²f = e + ef - ef = e
    have he_in_g : e ∈ Ideal.span ({g} : Set A) := by
      rw [Ideal.mem_span_singleton]
      refine ⟨e, ?_⟩
      -- Goal: g * e = e, i.e., (e + f - ef) * e = e
      rw [hg_def]
      have he_pow : e ^ 2 = e := he_sq.symm
      ring_nf
      simp only [he_pow, he2]
      ring
    -- f ∈ span{g}: need c such that c * g = f
    -- f * g = f * (e + f - ef) = fe + f² - fef = fe + f - f²e = fe + f - fe = f
    have hf_in_g : f ∈ Ideal.span ({g} : Set A) := by
      rw [Ideal.mem_span_singleton]
      refine ⟨f, ?_⟩
      -- Goal: g * f = f, i.e., (e + f - ef) * f = f
      rw [hg_def]
      have hf_pow : f ^ 2 = f := hf_idem.symm
      ring_nf
      simp only [hf_pow, hf2]
      ring
    -- So span{e, f} = span{g}
    have hspan_ef_eq_g : Ideal.span ({e} : Set A) ⊔ Ideal.span {f} = Ideal.span {g} := by
      apply le_antisymm
      · rw [sup_le_iff]
        constructor
        · rw [Ideal.span_le, Set.singleton_subset_iff]; exact he_in_g
        · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hf_in_g
      · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hg_in_ef
    -- Now put it together
    -- I = span(insert a s) = span{a} ⊔ span(s) = span{e} ⊔ span{f} = span{g}
    have hI_eq : I = Ideal.span ({e} : Set A) ⊔ Ideal.span {f} := by
      rw [← hs, Ideal.span_insert, hspan_a_eq_e, hf_span]
    rw [hI_eq, hspan_ef_eq_g]
    exact ⟨g, hg_sq, rfl⟩

lemma aux' (A : Type) [CommRing A] (e : A) (he : e = e ^ 2) :
    Ideal.span {e} ⊔ Ideal.span {1 - e} = ⊤ ∧ Ideal.span {e} ⊓ Ideal.span {1 - e} = ⊥ := by
  have he' : e * e = e := by
    have : e ^ 2 = e * e := sq e
    rw [← this, ← he]
  have he'' : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - 2*e + e*e := by ring
      _ = 1 - 2*e + e := by rw [he']
      _ = 1 - e := by ring
  refine ⟨?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have he_mem : e ∈ Ideal.span {e} ⊔ Ideal.span {1 - e} :=
      Submodule.mem_sup_left (Ideal.subset_span rfl)
    have h1e_mem : (1 - e) ∈ Ideal.span {e} ⊔ Ideal.span {1 - e} :=
      Submodule.mem_sup_right (Ideal.subset_span rfl)
    convert Submodule.add_mem _ he_mem h1e_mem using 1
    ring
  · rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
    have hxe : x * e = x := by rw [ha]; rw [mul_assoc, mul_comm a e, ← mul_assoc, he']
    have hx1e : x * (1 - e) = x := by rw [hb]; rw [mul_assoc, mul_comm b (1 - e), ← mul_assoc, he'']
    have key : x = x * e + x * (1 - e) := by ring
    rw [hxe, hx1e] at key
    have hxx : x + x = x := key.symm
    have h0 : x = 0 := by
      have := sub_eq_of_eq_add' hxx.symm
      simp at this
      exact this.symm
    simp only [h0, Submodule.zero_mem]

/--
Let \\( A \\) be a commutative ring. Prove that every principal ideal of \\( A \\) is idempotent
if and only if every finitely generated ideal is a direct summand of \\( A \\).
-/
theorem principal_ideal_idempotent_iff_fg_ideal_is_direct_summand (A : Type) [CommRing A] :
    (∀ I : Ideal A, I.IsPrincipal → I ^ 2 = I) ↔
    (∀ I : Ideal A, I.FG → (∃ J : Ideal A, I ⊔ J = ⊤ ∧ I ⊓ J = ⊥ )) := by
  constructor
  · -- Forward direction: principal idempotent implies FG ideals are direct summands
    intro h I hFG
    have h1 := aux A h I hFG
    obtain ⟨e, he_idem, he_span⟩ := h1
    use Ideal.span ({1 - e} : Set A)
    rw [he_span]
    exact aux' A e he_idem
  · -- Backward direction: FG direct summand implies principal idempotent
    intro hDS I hPrinc
    obtain ⟨a, ha⟩ := hPrinc
    subst ha
    have hFG : (Ideal.span {a}).FG := ⟨{a}, by simp⟩
    obtain ⟨J, hTop, hBot⟩ := hDS _ hFG
    ext x
    constructor
    · intro hx
      exact Ideal.pow_le_self (by norm_num) hx
    · intro hx
      have h1 : (1 : A) ∈ (⊤ : Ideal A) := Submodule.mem_top
      rw [← hTop] at h1
      rw [Submodule.mem_sup] at h1
      obtain ⟨u, hu, v, hv, huv⟩ := h1
      have hxv : x * v ∈ J := Ideal.mul_mem_left _ _ hv
      have hxvI : x * v ∈ Ideal.span {a} := Ideal.mul_mem_right _ _ hx
      have hxvIJ : x * v ∈ Ideal.span {a} ⊓ J := ⟨hxvI, hxv⟩
      rw [hBot] at hxvIJ
      simp only [Submodule.mem_bot] at hxvIJ
      have hx_eq : x = x * u := by
        calc x = x * 1 := by ring
          _ = x * (u + v) := by rw [huv]
          _ = x * u + x * v := by ring
          _ = x * u + 0 := by rw [hxvIJ]
          _ = x * u := by ring
      have : Ideal.span {a} = Submodule.span A {a} := rfl
      rw [this] at hu
      rw [hx_eq, sq]
      exact Ideal.mul_mem_mul hx hu
