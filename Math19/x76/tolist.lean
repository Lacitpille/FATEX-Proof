import Mathlib

variable {A : Type} [CommRing A]

theorem main (l₀ : LTSeries (PrimeSpectrum A)) (x : PrimeSpectrum A) (hxl : l₀.last < x) :
    (l₀.snoc x hxl).toList = l₀.toList ++ [x] := by
  simp only [RelSeries.snoc, RelSeries.append, RelSeries.toList, RelSeries.singleton]
  rw [List.ofFn_add]
  congr 1
  · ext i
    simp [Fin.append, Fin.addCases]
  · ext i
    simp [Fin.append, Fin.addCases]
