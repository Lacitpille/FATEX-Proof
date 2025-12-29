import Mathlib
open DirectSum

def shiftEquiv (R M N : Type*) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    (⨁ _ : ℕ, M × N) ≃ₗ[R] (⨁ _ : ℕ, N × M) := by
  apply DFinsupp.mapRange.linearEquiv (fun i => LinearEquiv.prodComm R M N)
