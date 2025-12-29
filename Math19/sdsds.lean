import Mathlib

variable (R M : Type) [CommRing R] [AddCommGroup M]
    [Module R M]

def e : (PUnit →₀ M) ≃ₗ[R] M := by exact?
