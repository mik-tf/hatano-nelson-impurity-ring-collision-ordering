import HatanoNelsonOrdering.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace HatanoNelsonOrdering

lemma centerOffset_eq (N j : ℕ) :
    centerOffset N j = (intOffset N j : ℝ) * (Real.pi / 2) := by
  unfold centerOffset intOffset
  push_cast
  ring

theorem lobe_cos_rewrite (N : ℕ) (hN : N ≠ 0) (j : ℕ) (u : ℝ) :
    Real.sin ((2 * Real.pi * (j : ℝ) - (u + Real.pi / 2)) / (N : ℝ)) =
      Real.cos ((centerOffset N j - u) / (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have harg : (2 * Real.pi * (j : ℝ) - (u + Real.pi / 2)) / (N : ℝ) =
      (centerOffset N j - u) / (N : ℝ) + Real.pi / 2 := by
    unfold centerOffset
    field_simp [hN']
    ring
  rw [harg, Real.sin_add_pi_div_two]

lemma centerOffset_sub_abs_lt (N j : ℕ) (hN : 3 ≤ N) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N - 1)
    (u : ℝ) (hu1 : -(Real.pi / 2) ≤ u) (hu2 : u ≤ Real.pi / 2) :
    |centerOffset N j - u| < (N : ℝ) * (Real.pi / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hj2' : (2 : ℝ) * (j : ℝ) ≤ (N : ℝ) - 1 := by
    have : 2 * j + 1 ≤ N := by omega
    have : (2 : ℝ) * (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hlo : -((N : ℝ) * (Real.pi / 2)) < centerOffset N j - u := by
    unfold centerOffset
    nlinarith
  have hhi : centerOffset N j - u < (N : ℝ) * (Real.pi / 2) := by
    unfold centerOffset
    nlinarith
  exact abs_lt.mpr ⟨hlo, hhi⟩

theorem lobe_denom_pos (N j : ℕ) (hN : 3 ≤ N) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N - 1)
    (u : ℝ) (hu1 : -(Real.pi / 2) ≤ u) (hu2 : u ≤ Real.pi / 2) :
    |(centerOffset N j - u) / (N : ℝ)| < Real.pi / 2 ∧
      0 < Real.cos ((centerOffset N j - u) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have habs : |centerOffset N j - u| < (N : ℝ) * (Real.pi / 2) :=
    centerOffset_sub_abs_lt N j hN hj1 hj2 u hu1 hu2
  have hdiv : |(centerOffset N j - u) / (N : ℝ)| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
    linarith
  refine ⟨hdiv, ?_⟩
  have hmem : (centerOffset N j - u) / (N : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp hdiv
  exact Real.cos_pos_of_mem_Ioo hmem

lemma cos_lt_cos_of_abs_lt (x y : ℝ) (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (hxy : |x| < |y|) : Real.cos y < Real.cos x := by
  rw [← Real.cos_abs x, ← Real.cos_abs y]
  exact Real.strictAntiOn_cos ⟨abs_nonneg x, hx⟩ ⟨abs_nonneg y, hy⟩ hxy

lemma int_abs_cast_natAbs (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

lemma abs_centerOffset_gap (N j l : ℕ)
    (habs : (intOffset N j).natAbs < (intOffset N l).natAbs) :
    |centerOffset N j| + Real.pi ≤ |centerOffset N l| := by
  have h1 : (intOffset N j).natAbs + 2 ≤ (intOffset N l).natAbs ∨
      (intOffset N j).natAbs + 1 = (intOffset N l).natAbs := by omega
  have hgap : ((intOffset N j).natAbs : ℝ) + 2 ≤ ((intOffset N l).natAbs : ℝ) ∨
      ((intOffset N j).natAbs : ℝ) + 1 = ((intOffset N l).natAbs : ℝ) := by
    rcases h1 with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hdj : |centerOffset N j| = ((intOffset N j).natAbs : ℝ) * (Real.pi / 2) := by
    rw [centerOffset_eq, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
      int_abs_cast_natAbs]
  have hdl : |centerOffset N l| = ((intOffset N l).natAbs : ℝ) * (Real.pi / 2) := by
    rw [centerOffset_eq, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2),
      int_abs_cast_natAbs]
  -- Because N is fixed, intOffset N l - intOffset N j = 4 * (l - j), so their natAbs differ by at least 2;
  -- in units of pi/2 this gives an absolute offset gap of at least pi.
  have hmod : (intOffset N l - intOffset N j) % 4 = 0 := by
    unfold intOffset
    omega
  have hdiff2 : (intOffset N j).natAbs + 2 ≤ (intOffset N l).natAbs := by
    omega
  have hdiff2r : ((intOffset N j).natAbs : ℝ) + 2 ≤ ((intOffset N l).natAbs : ℝ) := by
    exact_mod_cast hdiff2
  rw [hdj, hdl]
  nlinarith [Real.pi_pos]

theorem strict_secant_pair_order (N j l : ℕ) (b : ℝ) (hN : 3 ≤ N) (hb : 0 < b)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N - 1) (hl1 : 1 ≤ l) (hl2 : 2 * l ≤ N - 1)
    (habs : (intOffset N j).natAbs < (intOffset N l).natAbs)
    (u : ℝ) (hu1 : -(Real.pi / 2) < u) (hu2 : u < Real.pi / 2) :
    g_lobe N b j u < g_lobe N b l u := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have huabs : |u| < Real.pi / 2 := abs_lt.mpr ⟨hu1, hu2⟩
  have hgap : |centerOffset N j| + Real.pi ≤ |centerOffset N l| :=
    abs_centerOffset_gap N j l habs
  have hjl_abs : |centerOffset N j - u| < |centerOffset N l - u| := by
    have h1 : |centerOffset N j - u| ≤ |centerOffset N j| + |u| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (centerOffset N j) (-u)
    have h2 : |centerOffset N l| - |u| ≤ |centerOffset N l - u| :=
      abs_sub_abs_le_abs_sub (centerOffset N l) u
    linarith
  have hjdiv : |(centerOffset N j - u) / (N : ℝ)| < Real.pi / 2 :=
    (lobe_denom_pos N j hN hj1 hj2 u hu1.le hu2.le).1
  have hldiv : |(centerOffset N l - u) / (N : ℝ)| < Real.pi / 2 :=
    (lobe_denom_pos N l hN hl1 hl2 u hu1.le hu2.le).1
  have hdiv_lt : |(centerOffset N j - u) / (N : ℝ)| < |(centerOffset N l - u) / (N : ℝ)| := by
    rw [abs_div, abs_div, abs_of_pos hNpos]
    exact div_lt_div_of_pos_right hjl_abs hNpos
  have hcos_lt : Real.cos ((centerOffset N l - u) / (N : ℝ)) <
      Real.cos ((centerOffset N j - u) / (N : ℝ)) :=
    cos_lt_cos_of_abs_lt _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hdiv_lt
  have hcos_l_pos : 0 < Real.cos ((centerOffset N l - u) / (N : ℝ)) :=
    (lobe_denom_pos N l hN hl1 hl2 u hu1.le hu2.le).2
  have hcos_u_pos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨hu1, hu2⟩
  have hbcos : 0 < b * Real.cos u := mul_pos hb hcos_u_pos
  unfold g_lobe
  have hfrac : b * Real.cos u / Real.cos ((centerOffset N j - u) / (N : ℝ)) <
      b * Real.cos u / Real.cos ((centerOffset N l - u) / (N : ℝ)) :=
    div_lt_div_of_pos_left hbcos hcos_l_pos hcos_lt
  linarith

lemma g_lobe_continuous (N : ℕ) (b : ℝ) (j : ℕ) (hN : 3 ≤ N) (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N - 1) :
    ContinuousOn (g_lobe N b j) (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  unfold g_lobe
  refine ContinuousOn.add (Continuous.continuousOn (Real.continuous_sin.neg)) ?_
  refine ContinuousOn.div (Continuous.continuousOn (continuous_const.mul Real.continuous_cos)) ?_ ?_
  · refine Continuous.continuousOn ?_
    exact Real.continuous_cos.comp ((continuous_const.sub continuous_id).div_const _)
  · intro u hu
    exact ne_of_gt (lobe_denom_pos N j hN hj1 hj2 u hu.1 hu.2).2

lemma exists_g_lobe_max (N : ℕ) (b : ℝ) (j : ℕ) (hN : 3 ≤ N) (hb : 0 < b)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N - 1) :
    ∃ ustar ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      g_lobe N b j ustar = H_lobe N b j ∧
      ∀ u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), g_lobe N b j u ≤ g_lobe N b j ustar := by
  have hne : (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)).Nonempty :=
    ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨ustar, hustar_mem, hustar_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (g_lobe_continuous N b j hN hj1 hj2)
  have hbnd : BddAbove (g_lobe N b j '' Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (isCompact_Icc.image_of_continuousOn (g_lobe_continuous N b j hN hj1 hj2)).bddAbove
  have hH_eq : g_lobe N b j ustar = H_lobe N b j := by
    unfold H_lobe
    apply le_antisymm
    · exact le_csSup hbnd ⟨ustar, hustar_mem, rfl⟩
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hustar_max hu
  -- Show ustar != -(pi/2) and ustar != pi/2
  have h_not_right : ustar ≠ Real.pi / 2 := by
    intro heq
    have hval_r : g_lobe N b j (Real.pi / 2) = -1 := by
      unfold g_lobe
      rw [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, zero_div, add_zero]
    have hval_l : g_lobe N b j (-(Real.pi / 2)) = 1 := by
      unfold g_lobe
      rw [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_div, add_zero, neg_neg]
    have hle := hustar_max ⟨le_refl _, by linarith [Real.pi_pos]⟩
    dsimp at hle
    rw [heq, hval_r, hval_l] at hle
    linarith
  have h_not_left : ustar ≠ -(Real.pi / 2) := by
    intro heq
    have hval_l : g_lobe N b j (-(Real.pi / 2)) = 1 := by
      unfold g_lobe
      rw [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_div, add_zero, neg_neg]
    -- Choose t > 0 small so that g_lobe(-(pi/2) + t) = cos t + b sin t / cos(...) > 1
    -- Since cos(...) <= 1, it suffices that cos t + b sin t > 1.
    -- Using sin t >= (2/pi)*t and 1 - cos t = 2 sin^2(t/2) <= t^2/2, we need b*(2/pi)*t > t^2/2, i.e., t < 4*b/pi.
    set t := min (Real.pi / 4) (b / Real.pi)
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos hb Real.pi_pos)
    have ht_le_pi4 : t ≤ Real.pi / 4 := min_le_left _ _
    have ht_le_bpi : t ≤ b / Real.pi := min_le_right _ _
    have hmem : -(Real.pi / 2) + t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_pos]
    have hsin : (2 / Real.pi) * t ≤ Real.sin t :=
      Real.mul_le_sin (by linarith) (by linarith [Real.pi_pos])
    have hcos_lb : 1 - t ^ 2 / 2 ≤ Real.cos t := by
      have := Real.one_sub_sq_div_two_le_cos (x := t)
      linarith
    have hdenom_pos : 0 < Real.cos ((centerOffset N j - (-(Real.pi / 2) + t)) / (N : ℝ)) :=
      (lobe_denom_pos N j hN hj1 hj2 (-(Real.pi / 2) + t) hmem.1 hmem.2).2
    have hdenom_le : Real.cos ((centerOffset N j - (-(Real.pi / 2) + t)) / (N : ℝ)) ≤ 1 :=
      Real.cos_le_one _
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
    have hfrac_ge : b * Real.sin t ≤
        b * Real.sin t / Real.cos ((centerOffset N j - (-(Real.pi / 2) + t)) / (N : ℝ)) :=
      (le_div_iff₀ hdenom_pos).mpr (mul_le_of_le_one_right (mul_pos hb hsin_pos).le hdenom_le)
    have hval_t : g_lobe N b j (-(Real.pi / 2) + t) =
        Real.cos t + b * Real.sin t / Real.cos ((centerOffset N j - (-(Real.pi / 2) + t)) / (N : ℝ)) := by
      unfold g_lobe
      have harg : -(Real.pi / 2) + t = t - Real.pi / 2 := by ring
      rw [harg, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
      ring
    have hgt : 1 < g_lobe N b j (-(Real.pi / 2) + t) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have htb : t * Real.pi ≤ b := (le_div_iff₀ hpi).mp ht_le_bpi
      have hnum : t ^ 2 * Real.pi < 4 * b * t := by nlinarith
      have h1 : t ^ 2 / 2 < b * (2 / Real.pi * t) := by
        calc
          t ^ 2 / 2 = (t ^ 2 * Real.pi) / (2 * Real.pi) := by field_simp
          _ < (4 * b * t) / (2 * Real.pi) := div_lt_div_of_pos_right hnum (by positivity)
          _ = b * (2 / Real.pi * t) := by field_simp; ring
      nlinarith
    have hle := hustar_max hmem
    dsimp at hle
    rw [heq, hval_l] at hle
    linarith
  refine ⟨ustar, ⟨lt_of_le_of_ne hustar_mem.1 h_not_left.symm,
    lt_of_le_of_ne hustar_mem.2 h_not_right⟩, hH_eq, fun u hu => hustar_max hu⟩

theorem strict_secant_tie_order (N j₁ j₂ : ℕ) (b : ℝ) (hN : 3 ≤ N) (hb : 0 < b)
    (hj₁1 : 1 ≤ j₁) (hj₁2 : 2 * j₁ ≤ N - 1) (hj₂1 : 1 ≤ j₂) (hj₂2 : 2 * j₂ ≤ N - 1)
    (hsum : intOffset N j₁ = -intOffset N j₂) (hneg : intOffset N j₁ < 0) :
    H_lobe N b j₁ < H_lobe N b j₂ := by
  obtain ⟨ustar, hu_ioo, hH1, _⟩ := exists_g_lobe_max N b j₁ hN hb hj₁1 hj₁2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hD_rel : centerOffset N j₁ = -centerOffset N j₂ := by
    rw [centerOffset_eq, centerOffset_eq, hsum]
    push_cast
    ring
  have hD2_ge : Real.pi / 2 ≤ centerOffset N j₂ := by
    rw [centerOffset_eq]
    have h2pos : (1 : ℤ) ≤ intOffset N j₂ := by omega
    have h2r : (1 : ℝ) ≤ (intOffset N j₂ : ℝ) := by exact_mod_cast h2pos
    nlinarith [Real.pi_pos]
  have hD2_pos : 0 < centerOffset N j₂ := by linarith [Real.pi_pos]
  have hhbnd : BddAbove (g_lobe N b j₂ '' Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    (isCompact_Icc.image_of_continuousOn (g_lobe_continuous N b j₂ hN hj₂1 hj₂2)).bddAbove
  have hle_H2 : ∀ u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), g_lobe N b j₂ u ≤ H_lobe N b j₂ :=
    fun u hu => le_csSup hhbnd ⟨u, hu, rfl⟩
  rw [← hH1]
  rcases lt_trichotomy ustar 0 with hu_neg | hu_zero | hu_pos
  · -- Case 1: u* < 0. Compare g_lobe j1 u* < g_lobe j2 u* directly!
    have hdiff_abs : |centerOffset N j₁ - ustar| < |centerOffset N j₂ - ustar| := by
      rw [hD_rel]
      have h1 : |-centerOffset N j₂ - ustar| = |centerOffset N j₂ + ustar| := by
        rw [← abs_neg (-centerOffset N j₂ - ustar)]; ring_nf
      rw [h1]
      have hpos1 : 0 < centerOffset N j₂ + ustar := by linarith [hu_ioo.1]
      have hpos2 : 0 < centerOffset N j₂ - ustar := by linarith
      rw [abs_of_pos hpos1, abs_of_pos hpos2]
      linarith
    have h1div : |(centerOffset N j₁ - ustar) / (N : ℝ)| < Real.pi / 2 :=
      (lobe_denom_pos N j₁ hN hj₁1 hj₁2 ustar hu_ioo.1.le hu_ioo.2.le).1
    have h2div : |(centerOffset N j₂ - ustar) / (N : ℝ)| < Real.pi / 2 :=
      (lobe_denom_pos N j₂ hN hj₂1 hj₂2 ustar hu_ioo.1.le hu_ioo.2.le).1
    have hdiv_lt : |(centerOffset N j₁ - ustar) / (N : ℝ)| <
        |(centerOffset N j₂ - ustar) / (N : ℝ)| := by
      rw [abs_div, abs_div, abs_of_pos hNpos]
      exact div_lt_div_of_pos_right hdiff_abs hNpos
    have hcos_lt : Real.cos ((centerOffset N j₂ - ustar) / (N : ℝ)) <
        Real.cos ((centerOffset N j₁ - ustar) / (N : ℝ)) :=
      cos_lt_cos_of_abs_lt _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hdiv_lt
    have hcos_2_pos : 0 < Real.cos ((centerOffset N j₂ - ustar) / (N : ℝ)) :=
      (lobe_denom_pos N j₂ hN hj₂1 hj₂2 ustar hu_ioo.1.le hu_ioo.2.le).2
    have hbcos : 0 < b * Real.cos ustar := mul_pos hb (Real.cos_pos_of_mem_Ioo hu_ioo)
    have hgt : g_lobe N b j₁ ustar < g_lobe N b j₂ ustar := by
      unfold g_lobe
      have := div_lt_div_of_pos_left hbcos hcos_2_pos hcos_lt
      linarith
    exact lt_of_lt_of_le hgt (hle_H2 ustar ⟨hu_ioo.1.le, hu_ioo.2.le⟩)
  · -- Case 2: u* = 0. Show g_lobe j2 (-t) > g_lobe j2 0 = g_lobe j1 0 for small t > 0!
    rw [hu_zero]
    have heq0 : g_lobe N b j₁ 0 = g_lobe N b j₂ 0 := by
      unfold g_lobe
      rw [hD_rel]
      simp [neg_div, Real.cos_neg]
    rw [heq0]
    have hcos0_pos : 0 < Real.cos (centerOffset N j₂ / (N : ℝ)) := by
      simpa using (lobe_denom_pos N j₂ hN hj₂1 hj₂2 0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).2
    have hval0 : g_lobe N b j₂ 0 = b / Real.cos (centerOffset N j₂ / (N : ℝ)) := by
      unfold g_lobe; simp
    -- Pick t > 0 small: t < min (pi/4) ((2/pi) * cos0 / b), using cos((d+t)/N) < cos(d/N) since d > 0 and t > 0.
    -- Even better: 1/cos((d+t)/N) > 1/cos(d/N)! So cos t / cos((d+t)/N) > cos t / cos(d/N)!
    -- Thus g_lobe j2 (-t) - g_lobe j2 0 > sin t - b*(1 - cos t)/cos(d/N) >= (2/pi)*t - (b/(2*cos(d/N)))*t^2 > 0!
    set C := Real.cos (centerOffset N j₂ / (N : ℝ))
    set t := min (Real.pi / 4) (2 * C / (Real.pi * b))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos (by positivity) (mul_pos Real.pi_pos hb))
    have ht_mem : -t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have : t ≤ Real.pi / 4 := min_le_left _ _
      constructor <;> linarith [Real.pi_pos]
    have hsin : (2 / Real.pi) * t ≤ Real.sin t :=
      Real.mul_le_sin (by linarith) (by linarith [Real.pi_pos, min_le_left (Real.pi / 4) (2 * C / (Real.pi * b))])
    have hcos_lb : 1 - t ^ 2 / 2 ≤ Real.cos t := by
      have := Real.one_sub_sq_div_two_le_cos (x := t); linarith
    have harg_lt : |(centerOffset N j₂) / (N : ℝ)| < |(centerOffset N j₂ - (-t)) / (N : ℝ)| := by
      rw [abs_div, abs_div, abs_of_pos hNpos]
      apply div_lt_div_of_pos_right _ hNpos
      rw [abs_of_pos hD2_pos, abs_of_pos (by linarith)]
      linarith
    have hdt_bnd : |(centerOffset N j₂ - (-t)) / (N : ℝ)| < Real.pi / 2 :=
      (lobe_denom_pos N j₂ hN hj₂1 hj₂2 (-t) ht_mem.1 ht_mem.2).1
    have hd0_bnd : |centerOffset N j₂ / (N : ℝ)| < Real.pi / 2 := by
      simpa using (lobe_denom_pos N j₂ hN hj₂1 hj₂2 0 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1
    have hcos_dt_lt : Real.cos ((centerOffset N j₂ - (-t)) / (N : ℝ)) < C :=
      cos_lt_cos_of_abs_lt _ _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) harg_lt
    have hcos_dt_pos : 0 < Real.cos ((centerOffset N j₂ - (-t)) / (N : ℝ)) :=
      (lobe_denom_pos N j₂ hN hj₂1 hj₂2 (-t) ht_mem.1 ht_mem.2).2
    have hcos_t_pos : 0 < Real.cos t := by
      have : t ≤ Real.pi / 4 := min_le_left _ _
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hfrac_gt : b * Real.cos t / C <
        b * Real.cos t / Real.cos ((centerOffset N j₂ - (-t)) / (N : ℝ)) :=
      div_lt_div_of_pos_left (mul_pos hb hcos_t_pos) hcos_dt_pos hcos_dt_lt
    have hval_nt : g_lobe N b j₂ (-t) =
        Real.sin t + b * Real.cos t / Real.cos ((centerOffset N j₂ - (-t)) / (N : ℝ)) := by
      unfold g_lobe
      rw [Real.sin_neg, neg_neg, Real.cos_neg]
    have hstrict : g_lobe N b j₂ 0 < g_lobe N b j₂ (-t) := by
      rw [hval0, hval_nt]
      have h1 : b * (1 - t ^ 2 / 2) / C ≤ b * Real.cos t / C :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_lb hb.le) hcos0_pos.le
      have h2 : t ≤ 2 * C / (Real.pi * b) := min_le_right _ _
      have h3 : t * (Real.pi * b) ≤ 2 * C := (le_div_iff₀ (mul_pos Real.pi_pos hb)).mp h2
      have h4 : b * (t ^ 2 / 2) / C ≤ (1 / Real.pi) * t := by
        rw [div_le_iff₀ hcos0_pos]
        have hpi_t : b * (t ^ 2 / 2) * Real.pi ≤ t * C := by nlinarith [Real.pi_pos]
        calc
          b * (t ^ 2 / 2) = (b * (t ^ 2 / 2) * Real.pi) / Real.pi := by field_simp [Real.pi_pos.ne']
          _ ≤ (t * C) / Real.pi := div_le_div_of_nonneg_right hpi_t Real.pi_pos.le
          _ = 1 / Real.pi * t * C := by ring
      have h_pi_step : (1 / Real.pi) * t < (2 / Real.pi) * t := by
        have hpos_step : 0 < (1 / Real.pi) * t := mul_pos (by positivity) ht_pos
        have hdiff_step : (2 / Real.pi) * t - (1 / Real.pi) * t = (1 / Real.pi) * t := by ring
        linarith
      have h5 : b / C < (2 / Real.pi) * t + b * (1 - t ^ 2 / 2) / C := by
        have hdiff : b / C - b * (1 - t ^ 2 / 2) / C = b * (t ^ 2 / 2) / C := by ring
        linarith
      linarith
    exact lt_of_lt_of_le hstrict (hle_H2 (-t) ht_mem)
  · -- Case 3: u* > 0. Compare g_lobe j1 u* < g_lobe j2 (-u*) directly!
    have hmem_neg : -ustar ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [hu_ioo.1, hu_ioo.2]
    have hcos_eq : Real.cos ((centerOffset N j₁ - ustar) / (N : ℝ)) =
        Real.cos ((centerOffset N j₂ - (-ustar)) / (N : ℝ)) := by
      rw [hD_rel, ← Real.cos_neg]
      congr 1
      ring
    have hgt : g_lobe N b j₁ ustar < g_lobe N b j₂ (-ustar) := by
      unfold g_lobe
      rw [Real.sin_neg, neg_neg, Real.cos_neg, hcos_eq]
      have hsin_pos : 0 < Real.sin ustar := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [hu_ioo.2])
      linarith
    exact lt_of_lt_of_le hgt (hle_H2 (-ustar) hmem_neg)

theorem strict_lobe_ordering (N j l : ℕ) (b : ℝ) (hN : 3 ≤ N) (hb : 0 < b)
    (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ N - 1) (hl1 : 1 ≤ l) (hl2 : 2 * l ≤ N - 1)
    (hord : lobeBefore N j l) :
    H_lobe N b j < H_lobe N b l := by
  rcases hord with habs | ⟨heq, hlt⟩
  · obtain ⟨ustar, hu_ioo, hHj, _⟩ := exists_g_lobe_max N b j hN hb hj1 hj2
    have hhbnd : BddAbove (g_lobe N b l '' Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
      (isCompact_Icc.image_of_continuousOn (g_lobe_continuous N b l hN hl1 hl2)).bddAbove
    have hle : g_lobe N b l ustar ≤ H_lobe N b l :=
      le_csSup hhbnd ⟨ustar, ⟨hu_ioo.1.le, hu_ioo.2.le⟩, rfl⟩
    have hstrict : g_lobe N b j ustar < g_lobe N b l ustar :=
      strict_secant_pair_order N j l b hN hb hj1 hj2 hl1 hl2 habs ustar hu_ioo.1 hu_ioo.2
    rw [← hHj]
    exact lt_of_lt_of_le hstrict hle
  · have hcases : intOffset N j = intOffset N l ∨ intOffset N j = -intOffset N l := by omega
    rcases hcases with h1 | h2
    · omega
    · exact strict_secant_tie_order N j l b hN hb hj1 hj2 hl1 hl2 h2 (by omega)

end HatanoNelsonOrdering
