import Target

open Filter Topology

noncomputable def KT.sum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, 1 / ((k : ℝ) + 1)^3

noncomputable def KT.bound (c : ℝ) (m : ℕ) : ℝ :=
  1 / (2 * (m : ℝ) * (m + 1) + c)

theorem KT.limit (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun m => KT.sum m + KT.bound c m) atTop (𝓝 (riemannZeta 3).re) := by
  have hz : ((∑' n : ℕ, 1 / (n : ℝ)^3 : ℝ) : ℂ) = riemannZeta 3 := by
    rw [Complex.ofReal_tsum]
    simpa using (zeta_nat_eq_tsum_of_gt_one (show 1 < 3 by decide)).symm
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 3 by decide)).hasSum
  have hz' := congrArg Complex.re hz
  rw [Complex.ofReal_re] at hz'
  rw [hz'] at hs
  have h : HasSum (fun k : ℕ => 1 / ((k : ℝ)+1)^3) (riemannZeta 3).re := by
    simpa using (hasSum_nat_add_iff' 1).mpr hs
  have ht : Tendsto (fun m : ℕ => 2 * (m : ℝ) * (m+1) + c) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro m
    change (m : ℝ) ≤ 2 * m * (m+1) + c
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hb : Tendsto (KT.bound c) atTop (𝓝 0) := by
    unfold KT.bound
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp ht)
  simpa only [KT.sum, add_zero] using h.tendsto_sum_nat.add hb

theorem KT.up (m : ℕ) (hm : 0 < m) :
    KT.sum (m+1) + KT.bound 0 (m+1) < KT.sum m + KT.bound 0 m := by
  unfold KT.sum KT.bound
  rw [Finset.sum_range_succ, add_assoc, add_lt_add_iff_left]
  push_cast
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [add_zero]
  field_simp
  nlinarith

theorem KT.down (m : ℕ) :
    KT.sum m + KT.bound 1 m < KT.sum (m+1) + KT.bound 1 (m+1) := by
  unfold KT.sum KT.bound
  rw [Finset.sum_range_succ, add_assoc, add_lt_add_iff_left]
  push_cast
  field_simp
  ring_nf
  linarith

theorem KT.squeeze (m : ℕ) :
    KT.sum (m+1) + KT.bound 1 (m+1) ≤ (riemannZeta 3).re ∧
    (riemannZeta 3).re ≤ KT.sum (m+1) + KT.bound 0 (m+1) := by
  constructor
  · apply ge_of_tendsto (KT.limit 1 zero_le_one)
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    exact (strictMono_nat_of_lt_succ KT.down).monotone hn
  · apply le_of_tendsto (KT.limit 0 le_rfl)
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact (KT.up n (by omega)).le.trans ih

theorem KT.rounding (n : ℕ) (hn : 1 ≤ n) :
    let m := (round ((n : ℝ) / Real.sqrt 2)).toNat
    0 < m ∧ n^2 ≤ 2*m*(m+1) ∧ 2*m*m+1 ≤ n^2 + 2*m := by
  intro m
  let x : ℝ := n / Real.sqrt 2
  have hx : 2 * x^2 = (n : ℝ)^2 := by
    unfold x
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hpos : (1 : ℝ)/2 < x := by
    have hx0 : 0 ≤ x := by unfold x; positivity
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  obtain ⟨hl,hu⟩ := abs_le.mp (abs_sub_round x)
  have hr : (0 : ℤ) < round x := by
    have : (0 : ℝ) < (round x : ℝ) := by linarith
    exact_mod_cast this
  have hm : 0 < m := by change 0 < (round x).toNat; omega
  have he : (m : ℝ) = (round x : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hr.le)
  rw [← he] at hl hu
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have U : 2*n^2 ≤ 4*m*(m+1)+1 := by
    have h : (2 : ℝ)*n^2 ≤ 4*m*(m+1)+1 := by
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ)+1/2-x by linarith)
        (show 0 ≤ (m : ℝ)+1/2+x by linarith)]
    exact_mod_cast h
  have L : 4*m*m+1 ≤ 2*n^2+4*m := by
    have h : (4 : ℝ)*m*m+1 ≤ 2*n^2+4*m := by
      nlinarith [mul_nonneg (show 0 ≤ x-((m : ℝ)-1/2) by linarith)
        (show 0 ≤ x+((m : ℝ)-1/2) by linarith)]
    exact_mod_cast h
  refine ⟨hm, ?_, ?_⟩
  · rw [show 4*m*(m+1) = 2*(2*m*(m+1)) by ring] at U
    omega
  · rw [show 4*m*m = 2*(2*m*m) by ring] at L
    omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  let m := (round ((n : ℝ) / Real.sqrt 2)).toNat
  obtain ⟨hm,hU,hL⟩ := KT.rounding n hn
  change 0 < m at hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have u : (n : ℝ)^2 ≤ 2*m*(m+1) := by exact_mod_cast hU
  have l : 2*(m : ℝ)*m+1 ≤ (n : ℝ)^2 + 2*m := by exact_mod_cast hL
  change (riemannZeta 3).re - KT.sum m < 1 / (n : ℝ)^2 ∧
    1 / (n : ℝ)^2 < (riemannZeta 3).re - KT.sum (m-1)
  constructor
  · have ht := (KT.squeeze m).2.trans_lt (KT.up m hm)
    have he : KT.bound 0 m ≤ 1 / (n : ℝ)^2 := by
      unfold KT.bound
      rw [add_zero]
      exact one_div_le_one_div_of_le (by positivity) u
    linarith
  · have ht := (KT.down (m-1)).trans_le (KT.squeeze (m-1)).1
    have he : 1 / (n : ℝ)^2 ≤ KT.bound 1 (m-1) := by
      unfold KT.bound
      apply one_div_le_one_div_of_le (by positivity)
      rw [Nat.cast_sub hm, Nat.cast_one]
      nlinarith
    linarith
