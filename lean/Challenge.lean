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

theorem lobe_cos_rewrite (N : ℕ) (hN : N ≠ 0) (j : ℕ) (u : ℝ) :
    Real.sin ((2 * Real.pi * (j : ℝ) - (u + Real.pi / 2)) / (N : ℝ)) =
      Real.cos ((centerOffset N j - u) / (N : ℝ)) := by
  sorry

theorem lobe_denom_pos (N j : ℕ) (hN : 3 ≤ N) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N - 1)
    (u : ℝ) (hu1 : -(Real.pi / 2) ≤ u) (hu2 : u ≤ Real.pi / 2) :
    |(centerOffset N j - u) / (N : ℝ)| < Real.pi / 2 ∧
      0 < Real.cos ((centerOffset N j - u) / (N : ℝ)) := by
  sorry

theorem strict_secant_pair_order (N j l : ℕ) (b : ℝ) (hN : 3 ≤ N) (hb : 0 < b)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N - 1) (hl1 : 1 ≤ l) (hl2 : 2 * l ≤ N - 1)
    (habs : (intOffset N j).natAbs < (intOffset N l).natAbs)
    (u : ℝ) (hu1 : -(Real.pi / 2) < u) (hu2 : u < Real.pi / 2) :
    g_lobe N b j u < g_lobe N b l u := by
  sorry

theorem strict_secant_tie_order (N j₁ j₂ : ℕ) (b : ℝ) (hN : 3 ≤ N) (hb : 0 < b)
    (hj₁1 : 1 ≤ j₁) (hj₁2 : 2 * j₁ ≤ N - 1) (hj₂1 : 1 ≤ j₂) (hj₂2 : 2 * j₂ ≤ N - 1)
    (hsum : intOffset N j₁ = -intOffset N j₂) (hneg : intOffset N j₁ < 0) :
    H_lobe N b j₁ < H_lobe N b j₂ := by
  sorry

theorem strict_lobe_ordering (N j l : ℕ) (b : ℝ) (hN : 3 ≤ N) (hb : 0 < b)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N - 1) (hl1 : 1 ≤ l) (hl2 : 2 * l ≤ N - 1)
    (hord : lobeBefore N j l) :
    H_lobe N b j < H_lobe N b l := by
  sorry

theorem j_first_and_last_extremal (N : ℕ) (hN : 3 ≤ N) :
    (1 ≤ jFirst N ∧ 2 * jFirst N ≤ N - 1) ∧
    (1 ≤ jLast N ∧ 2 * jLast N ≤ N - 1) ∧
    (∀ j : ℕ, 1 ≤ j → 2 * j ≤ N - 1 → j ≠ jFirst N → lobeBefore N (jFirst N) j) ∧
    (∀ j : ℕ, 1 ≤ j → 2 * j ≤ N - 1 → j ≠ jLast N → lobeBefore N j (jLast N)) := by
  sorry

theorem mod4_exact_dist (N : ℕ) (α : ℝ) (hα1 : 0 < α) (hα2 : α < Real.pi / 2) :
    (∀ k : ℤ, mod4Dist α ⟨N % 4, Nat.mod_lt N (by decide)⟩ ≤
      |(N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (k : ℝ)|) ∧
    (∃ k : ℤ, |(N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (k : ℝ)| =
      mod4Dist α ⟨N % 4, Nat.mod_lt N (by decide)⟩) := by
  sorry

theorem mod4_b1_degeneracy (α : ℝ) (hα1 : 0 < α) (hα2 : α < Real.pi / 2) :
    (α = Real.pi / 4 →
      mod4Dist α 0 = mod4Dist α 3 ∧
      mod4Dist α 1 = mod4Dist α 2 ∧
      mod4Dist α 0 ≠ mod4Dist α 1) ∧
    (α ≠ Real.pi / 4 →
      ∀ r s : Fin 4, r ≠ s → mod4Dist α r ≠ mod4Dist α s) := by
  sorry

end HatanoNelsonOrdering
