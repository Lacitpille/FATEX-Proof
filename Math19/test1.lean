import Mathlib

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem main (N : Submodule A B) :
    FaithfulSMul A (B ⧸ N) ↔ (∀ a : A, (∀ b : B, a • b ∈ N) → a = 0) := by
  constructor
  · intro hfaith a ha
    have hq : (∀ x : B ⧸ N, a • x = (0 : A) • x) := by
      intro x
      refine Quotient.inductionOn' x ?_
      intro b
      -- rewrite scalar action on quotient via `mk_smul`
      -- and use `mk_eq_zero` to turn membership into equality in the quotient
      have : (Submodule.Quotient.mk (p := N) (a • b)) = 0 := by
        exact (Submodule.Quotient.mk_eq_zero (p := N)).2 (ha b)
      -- `a • mk b = mk (a • b)` and `0 • mk b = 0`
      -- so this is immediate
      simpa [Submodule.Quotient.mk_smul] using this
    exact (show a = (0 : A) from hfaith.eq_of_smul_eq_smul hq)
  · intro hprop
    refine ⟨?_⟩
    intro a₁ a₂ hsmul
    have hmem : ∀ b : B, (a₁ - a₂) • b ∈ N := by
      intro b
      -- evaluate the hypothesis at `mk b`
      have hq : a₁ • (Submodule.Quotient.mk (p := N) b) =
          a₂ • (Submodule.Quotient.mk (p := N) b) := hsmul _
      -- turn this into `mk ((a₁ - a₂) • b) = 0`
      have : (Submodule.Quotient.mk (p := N) ((a₁ - a₂) • b)) = 0 := by
        -- `mk ((a₁ - a₂) • b) = (a₁ - a₂) • mk b`
        -- then expand `sub_smul` and use `hq`
        calc
          Submodule.Quotient.mk (p := N) ((a₁ - a₂) • b)
              = (a₁ - a₂) • (Submodule.Quotient.mk (p := N) b) := by
                  symm
                  simp [Submodule.Quotient.mk_smul]
          _ = (a₁ • (Submodule.Quotient.mk (p := N) b)) -
                (a₂ • (Submodule.Quotient.mk (p := N) b)) := by
                  simp [sub_smul]
          _ = 0 := by
                  simpa [sub_eq_zero] using (sub_eq_zero.2 hq)
      exact (Submodule.Quotient.mk_eq_zero (p := N)).1 this
    have : a₁ - a₂ = 0 := hprop (a₁ - a₂) hmem
    exact sub_eq_zero.mp this
