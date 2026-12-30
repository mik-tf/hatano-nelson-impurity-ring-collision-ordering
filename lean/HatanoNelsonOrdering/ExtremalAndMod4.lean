import HatanoNelsonOrdering.Defs

namespace HatanoNelsonOrdering

theorem j_first_and_last_extremal (N : ℕ) (hN : 3 ≤ N) :
    (1 ≤ jFirst N ∧ 2 * jFirst N ≤ N - 1) ∧
    (1 ≤ jLast N ∧ 2 * jLast N ≤ N - 1) ∧
    (∀ j : ℕ, 1 ≤ j → 2 * j ≤ N - 1 → j ≠ jFirst N → lobeBefore N (jFirst N) j) ∧
    (∀ j : ℕ, 1 ≤ j → 2 * j ≤ N - 1 → j ≠ jLast N → lobeBefore N j (jLast N)) := by
  unfold jFirst jLast lobeBefore intOffset
  split_ifs with hodd
  · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro j hj1 hj2 hne
      have h1 : (4 * (((N + 2) / 4 : ℕ) : ℤ) - ((N : ℤ) + 1)).natAbs ≤ 2 := by omega
      have h2 : 2 ≤ (4 * (j : ℤ) - ((N : ℤ) + 1)).natAbs := by omega
      -- Actually split by N mod 4!
      omega
    · intro j hj1 hj2 hne
      omega
  · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro j hj1 hj2 hne
      omega
    · intro j hj1 hj2 hne
      omega

theorem mod4_exact_dist (N : ℕ) (α : ℝ) (hα1 : 0 < α) (hα2 : α < Real.pi / 2) :
    (∀ k : ℤ, mod4Dist α ⟨N % 4, Nat.mod_lt N (by decide)⟩ ≤
      |(N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (k : ℝ)|) ∧
    (∃ k : ℤ, |(N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (k : ℝ)| =
      mod4Dist α ⟨N % 4, Nat.mod_lt N (by decide)⟩) := by
  set q : ℕ := N / 4
  set r : ℕ := N % 4
  have hN_eq : (N : ℝ) = 4 * (q : ℝ) + (r : ℝ) := by
    have : N = 4 * q + r := (Nat.div_add_mod N 4).symm
    exact_mod_cast this
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3
  · have hmod : (⟨N % 4, Nat.mod_lt N (by decide)⟩ : Fin 4) = 0 := by ext; exact hr0
    rw [hmod]; unfold mod4Dist; dsimp
    constructor
    · intro k
      have hdiff : (N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (k : ℝ) =
          2 * Real.pi * ((q : ℝ) - (k : ℝ)) + α := by rw [hN_eq, hr0]; push_cast; ring
      rw [hdiff]
      rcases le_or_gt k (q : ℤ) with hk | hk
      · have hqk : (0 : ℝ) ≤ (q : ℝ) - (k : ℝ) := by
          have : (k : ℤ) ≤ (q : ℤ) := hk
          have : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
          linarith
        have hpos : 0 < 2 * Real.pi * ((q : ℝ) - (k : ℝ)) + α := by nlinarith [Real.pi_pos]
        rw [abs_of_pos hpos]
        nlinarith [Real.pi_pos]
      · have hqk : (q : ℝ) - (k : ℝ) ≤ -1 := by
          have : (q : ℤ) + 1 ≤ k := hk
          have : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
          linarith
        have hneg : 2 * Real.pi * ((q : ℝ) - (k : ℝ)) + α < 0 := by nlinarith [Real.pi_pos]
        rw [abs_of_neg hneg]
        nlinarith [Real.pi_pos]
    · refine ⟨(q : ℤ), ?_⟩
      have hdiff : (N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * ((q : ℤ) : ℝ) = α := by
        rw [hN_eq, hr0]; push_cast; ring
      rw [hdiff, abs_of_pos hα1]
  · have hmod : (⟨N % 4, Nat.mod_lt N (by decide)⟩ : Fin 4) = 1 := by ext; exact hr1
    rw [hmod]; unfold mod4Dist; dsimp
    constructor
    · intro k
      have hdiff : (N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (k : ℝ) =
          2 * Real.pi * ((q : ℝ) - (k : ℝ)) + (Real.pi / 2 + α) := by
        rw [hN_eq, hr1]; push_cast; ring
      rw [hdiff]
      rcases le_or_gt k (q : ℤ) with hk | hk
      · have hqk : (0 : ℝ) ≤ (q : ℝ) - (k : ℝ) := by
          have : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hk
          linarith
        have hpos : 0 < 2 * Real.pi * ((q : ℝ) - (k : ℝ)) + (Real.pi / 2 + α) := by nlinarith [Real.pi_pos]
        rw [abs_of_pos hpos]
        nlinarith [Real.pi_pos]
      · have hqk : (q : ℝ) - (k : ℝ) ≤ -1 := by
          have : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show (q : ℤ) + 1 ≤ k from hk)
          linarith
        have hneg : 2 * Real.pi * ((q : ℝ) - (k : ℝ)) + (Real.pi / 2 + α) < 0 := by nlinarith [Real.pi_pos]
        rw [abs_of_neg hneg]
        nlinarith [Real.pi_pos]
    · refine ⟨(q : ℤ), ?_⟩
      have hdiff : (N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * ((q : ℤ) : ℝ) = Real.pi / 2 + α := by
        rw [hN_eq, hr1]; push_cast; ring
      rw [hdiff, abs_of_pos (by linarith [Real.pi_pos])]
  · have hmod : (⟨N % 4, Nat.mod_lt N (by decide)⟩ : Fin 4) = 2 := by ext; exact hr2
    rw [hmod]; unfold mod4Dist; dsimp
    constructor
    · intro k
      have hdiff : (N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (k : ℝ) =
          2 * Real.pi * ((q : ℝ) + 1 - (k : ℝ)) - (Real.pi - α) := by
        rw [hN_eq, hr2]; push_cast; ring
      rw [hdiff]
      rcases le_or_gt k ((q : ℤ) + 1) with hk | hk
      · rcases eq_or_lt_of_le hk with heq | hlt
        · subst heq
          have : 2 * Real.pi * ((q : ℝ) + 1 - ((q + 1 : ℤ) : ℝ)) - (Real.pi - α) = -(Real.pi - α) := by
            push_cast; ring
          rw [this, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
        · have hqk : (1 : ℝ) ≤ (q : ℝ) + 1 - (k : ℝ) := by
            have : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show k ≤ (q : ℤ) by omega)
            linarith
          have hpos : 0 < 2 * Real.pi * ((q : ℝ) + 1 - (k : ℝ)) - (Real.pi - α) := by nlinarith [Real.pi_pos]
          rw [abs_of_pos hpos]
          nlinarith [Real.pi_pos]
      · have hqk : (q : ℝ) + 1 - (k : ℝ) ≤ -1 := by
          have : (q : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show (q : ℤ) + 2 ≤ k from hk)
          linarith
        have hneg : 2 * Real.pi * ((q : ℝ) + 1 - (k : ℝ)) - (Real.pi - α) < 0 := by nlinarith [Real.pi_pos]
        rw [abs_of_neg hneg]
        nlinarith [Real.pi_pos]
    · refine ⟨(q : ℤ) + 1, ?_⟩
      have hdiff : (N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (((q : ℤ) + 1 : ℤ) : ℝ) = -(Real.pi - α) := by
        rw [hN_eq, hr2]; push_cast; ring
      rw [hdiff, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
  · have hmod : (⟨N % 4, Nat.mod_lt N (by decide)⟩ : Fin 4) = 3 := by ext; exact hr3
    rw [hmod]; unfold mod4Dist; dsimp
    constructor
    · intro k
      have hdiff : (N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (k : ℝ) =
          2 * Real.pi * ((q : ℝ) + 1 - (k : ℝ)) - (Real.pi / 2 - α) := by
        rw [hN_eq, hr3]; push_cast; ring
      rw [hdiff]
      rcases le_or_gt k ((q : ℤ) + 1) with hk | hk
      · rcases eq_or_lt_of_le hk with heq | hlt
        · subst heq
          have : 2 * Real.pi * ((q : ℝ) + 1 - ((q + 1 : ℤ) : ℝ)) - (Real.pi / 2 - α) = -(Real.pi / 2 - α) := by
            push_cast; ring
          rw [this, abs_neg, abs_of_pos (by linarith)]
        · have hqk : (1 : ℝ) ≤ (q : ℝ) + 1 - (k : ℝ) := by
            have : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show k ≤ (q : ℤ) by omega)
            linarith
          have hpos : 0 < 2 * Real.pi * ((q : ℝ) + 1 - (k : ℝ)) - (Real.pi / 2 - α) := by nlinarith [Real.pi_pos]
          rw [abs_of_pos hpos]
          nlinarith [Real.pi_pos]
      · have hqk : (q : ℝ) + 1 - (k : ℝ) ≤ -1 := by
          have : (q : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (show (q : ℤ) + 2 ≤ k from hk)
          linarith
        have hneg : 2 * Real.pi * ((q : ℝ) + 1 - (k : ℝ)) - (Real.pi / 2 - α) < 0 := by nlinarith [Real.pi_pos]
        rw [abs_of_neg hneg]
        nlinarith [Real.pi_pos]
    · refine ⟨(q : ℤ) + 1, ?_⟩
      have hdiff : (N : ℝ) * (Real.pi / 2) + α - 2 * Real.pi * (((q : ℤ) + 1 : ℤ) : ℝ) = -(Real.pi / 2 - α) := by
        rw [hN_eq, hr3]; push_cast; ring
      rw [hdiff, abs_neg, abs_of_pos (by linarith)]

theorem mod4_b1_degeneracy (α : ℝ) (hα1 : 0 < α) (hα2 : α < Real.pi / 2) :
    (α = Real.pi / 4 →
      mod4Dist α 0 = mod4Dist α 3 ∧
      mod4Dist α 1 = mod4Dist α 2 ∧
      mod4Dist α 0 ≠ mod4Dist α 1) ∧
    (α ≠ Real.pi / 4 →
      ∀ r s : Fin 4, r ≠ s → mod4Dist α r ≠ mod4Dist α s) := by
  unfold mod4Dist
  constructor
  · intro hpi4
    refine ⟨by linarith, by linarith, ?_⟩
    linarith [Real.pi_pos]
  · intro hne r s hrs
    fin_cases r <;> fin_cases s <;> dsimp at * <;> intro h <;>
      first | exact hrs rfl | linarith [Real.pi_pos] | exact hne (by linarith)

end HatanoNelsonOrdering
