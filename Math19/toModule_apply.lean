import Mathlib
open DirectSum

def toModule_apply (R M N P : Type*) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] P) (g : N →ₗ[R] P) (s : M × N →ₗ[R] P) (h : ∀ x : M, LinearMap.coprod f g () :

  simp only [toModule_lof]
