import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic

namespace HatanoNelsonOrdering

noncomputable def centerOffset (N j : ℕ) : ℝ :=
  2 * Real.pi * (j : ℝ) - ((N : ℝ) + 1) * Real.pi / 2

noncomputable def g_lobe (N : ℕ) (b : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  -Real.sin u + b * Real.cos u / Real.cos ((centerOffset N j - u) / (N : ℝ))

noncomputable def H_lobe (N : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  sSup (g_lobe N b j '' Set.Icc (-(Real.pi / 2)) (Real.pi / 2))

def intOffset (N j : ℕ) : ℤ :=
  4 * (j : ℤ) - ((N : ℤ) + 1)

def lobeBefore (N j l : ℕ) : Prop :=
  (intOffset N j).natAbs < (intOffset N l).natAbs ∨
    ((intOffset N j).natAbs = (intOffset N l).natAbs ∧ intOffset N j < intOffset N l)

def jFirst (N : ℕ) : ℕ :=
  (N + 2) / 4

def jLast (N : ℕ) : ℕ :=
  if N % 2 = 1 then (N - 1) / 2 else 1

noncomputable def mod4Dist (α : ℝ) (r : Fin 4) : ℝ :=
  match r with
  | ⟨0, _⟩ => α
  | ⟨1, _⟩ => Real.pi / 2 + α
  | ⟨2, _⟩ => Real.pi - α
  | ⟨3, _⟩ => Real.pi / 2 - α

end HatanoNelsonOrdering
