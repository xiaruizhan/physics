module

public import AA_WronskianPerturb
public import AA_WronskianUniform
public import AA_WronskianInitial
public import AA_CenterDistortion

/-! # Uniform log-Lipschitz control of rational center slopes (Q10) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix RotationJet ConeBridge Chambers Filter
open Tangent (Jet Mat)
open Complex (I)
open scoped Matrix.Norms.Elementwise Topology NNReal

variable {q : ℕ} {h k : ℝ} {L : ℝ≥0}

theorem slope_input (hL : (Energy.chart 1).SlopeBound Energy.box L)
    (hq : 0 < q) (hη : IsPrimitiveRoot (root h) q)
    (hk : |k| ≤ 1/8) {g : ℝ → ℝ} (hd : DifferentiableAt ℝ g k)
    (hz : ∀ᶠ t in 𝓝 k, (t,g t) ∈ locus (Energy.chart 1) h q)
    (ζ : ℂ) (hζ : ζ = I ∨ ζ = -I) :
    |g k| ≤ 8 ∧ |deriv g k| ≤ L ∧
      ∃ c : Cycle (twice q) h (g k) (Energy.phase 1 (g k) k) k,
        c.Responds ((Energy.chart 1).velocity (g k) k (deriv g k)) ∧ c.AtPhase q ζ := by
  have hv := hz.self_of_nhds
  have h8 : |g k| ≤ 8 := by
    simpa [Energy.chart] using
      (center_energy_lt_eight hq hη (hk.trans (by norm_num)) hv.1.2 hv.2).le
  have hr := Energy.regular (ε:=1) (by simp) (Energy.box_regular h8 hk)
  have hy : ∀ᶠ t in 𝓝 k, center (root h) q (g t) (Energy.phase 1 (g t) t) (I*t) = 0 :=
    hz.mono fun _ ht => ht.2
  have hc := Chart.center_of_local hq hη hd.hasDerivAt hr hy
  exact ⟨h8,hL ⟨abs_le.mp h8,abs_le.mp hk⟩ hc,
    exists_initial hq hη hd.hasDerivAt hr hy ζ hζ⟩

theorem slope_combine {x y m n : ℝ}
    (hd : 0 < x) (hx : x ≤ 16) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hs : x ≤ 1 → y ≤ 24*(m*x*Real.log (32/x) + n*x)) (hb : y ≤ 2*L) :
    y ≤ (24*m + (24*n + 2*L + 1)/Real.log 2)*x*Real.log (32/x) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    ((le_div_iff₀ hd).mpr (show 2*x ≤ 32 by linarith))
  have hg : 0 ≤ Real.log (32/x) := hl.le.trans ht
  have hn' : 0 ≤ 24*n + 2*L + 1 := by positivity
  have ha : (24*n + 2*L + 1)*x ≤ (24*n + 2*L + 1)/Real.log 2*x*Real.log (32/x) := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hl]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  by_cases h : x ≤ 1
  · linarith only [hs h,ha,show 0 ≤ (2*L + (1:ℝ))*x by positivity]
  have hs' := mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity : 0 ≤ 2*(L:ℝ))
  linarith only [ha,hb,hs',hd,show 0 ≤ n*x by positivity,show 0 ≤ m*x*Real.log (32/x) by positivity]

/-- The constant is uniform over all primitive rational rotations satisfying the
same weighted arithmetic estimate, and over both local center graphs. -/
theorem Q10 (M : ℝ) (_hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (q : ℕ), 0 < q → IsPrimitiveRoot (root r) q →
      Arithmetic r q M → Distortion.SlopeControl r q C := by
  obtain ⟨L,hL⟩ := Energy.box_bound (ε:=1) (by norm_num)
  obtain ⟨D,hD,ht⟩ := F_bound
  obtain ⟨B,hB,hm⟩ := basis_bound
  obtain ⟨R,hR,hr⟩ := responseMatrix_lip L B
  let m := |kernelCost (8*D*D) M|
  have hm' : 0 ≤ m := abs_nonneg _
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨24*m + (24*(4*R) + 2*L + 1)/Real.log 2,by positivity,?_⟩
  intro h q hq hη ha g f k hk hg hgy hf hfy hne
  obtain ⟨he,hb,c,hc,hz⟩ := slope_input hL hq hη hk hg hgy I (.inl rfl)
  obtain ⟨he',hb',d,hd,hw⟩ := slope_input hL hq hη hk hf hfy (-I) (.inr rfl)
  have hδ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h₁₆ := (abs_sub (g k) (f k)).trans ((add_le_add he he').trans (by norm_num : (8:ℝ)+8 ≤ 16))
  apply slope_combine (L:=L) hδ h₁₆ hm' (by positivity : 0 ≤ 4*R)
  · intro h₁
    have hs := Energy.box_regular he hk
    have hs' : Surface (g k) (Energy.phase 1 (g k) k) k :=
      (Energy.surface (ε:=1) (by norm_num) hs.le).2
    let H := basis (g k) (Energy.phase 1 (g k) k) (I*k) c.U c.X (root h)
    have hH : ‖H‖ ≤ B := hm he hk c.U_bound c.X_bound (Circle.norm_coe _)
    have hh : c.jet = compete (g k) k (deriv g k) H := c.velocity_basis hs hc
    have hsub := c.replace d hR hh (hr he he' hk hb hH)
    have hmix := c.mixed_le d hs' ha hz hw (ht he he' hk) hδ h₁
    have hlog : 0 ≤ Real.log (32 / |g k - f k|) :=
      Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
    have huge := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self (kernelCost (8*D*D) M)) hδ.le) hlog
    refine (d.slope_le he' hk hd (deriv g k) H).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hu := norm_sub_norm_le (d.L (compete (f k) k (deriv g k) H)) (c.mixed d)
    rw [norm_sub_rev] at hu
    exact (sub_le_iff_le_add'.mp (hu.trans hsub)).trans (add_le_add_left (hmix.trans huge) _)
  · exact (abs_sub _ _).trans ((add_le_add hb hb').trans_eq (two_mul _).symm)

end CriticalAMO.Wronskian
