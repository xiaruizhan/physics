module

public import AA_AntiDecayHarper

/-! # From scalar coercivity to ordinary frames on finite charts

The shear is fixed at the center of the parameter chart. The small
error on the ratio excludes a zero of its denominator. To eliminate
the second coordinate we only use unimodularity at the previous step.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Matrix Filter RealUpper Monodromy FrameSection HalfShift HalfShift.Chart
open Tangent (Mat)
open Complex (I)
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate Real

variable {h e k m ε δ : ℝ} {s l : ℂ} {u : ℂ → Vec}

def shearBase (l : ℂ) : Mat := !![1,l;0,1]

@[simp] theorem shear_det (l : ℂ) : (shearBase l).det = 1 := by simp [shearBase,det_fin_two]

theorem shear_cancel (l : ℂ) : shearBase (-l) * shearBase l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearBase,Matrix.mul_apply,Fin.sum_univ_two]

def system (e : ℝ) (s : ℂ) (k : ℝ) (l : ℂ) (h : ℝ) (y : ℂ) :=
  shearBase l * (-raw e s k (point h y)) * shearBase (-l)

theorem system_eq (e : ℝ) (s : ℂ) (k : ℝ) (l : ℂ) (h : ℝ) (y : ℂ) :
    system e s k l h y =
      !![Harper.diagonal h e y - (D s (I*k) l).val h y, (B e s (I*k) l).val h y;
        s + (I*k) * Harper.ray h y, (D s (I*k) l).val h y] := by
  rw [system,raw_point]
  exact shear _ _ _ _ _ _

theorem system_det (hs : Surface e s k) (l : ℂ) (h : ℝ) (y : ℂ) :
    (system e s k l h y).det = 1 := by
  have hd : (raw e s k (point h y)).det = 1 :=
    PositiveCycle.det_laurent (z := id) (a := GaussianEnd.phase (point h y))
      hs (GaussianEnd.phase_ne _)
  simp [system,det_mul,det_neg,hd]

theorem recover_prev {A : Mat} {x y : Vec} (hd : A.det = 1) (he : x = A *ᵥ y) :
    y 0 = A 1 1 * x 0 - A 0 1 * x 1 := by
  rw [det_fin_two] at hd
  rw [he]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  linear_combination -(y 0) * hd

theorem eliminate {a b c d x y z v : ℂ} (hc : c ≠ 0)
    (hy : y = a*x + b*v) (hz : z = d*x - c*v) :
    y + b/c*z - (a + b/c*d)*x = 0 := by
  rw [hy,hz]
  field_simp
  ring

variable (p : Construction h e s k)

theorem sheared_shift (u : ℂ → Vec) (l y : ℂ) :
    wave p u (shearBase l) (y + pt 0 (-h)) =
      system e s k l h y *ᵥ wave p u (shearBase l) y :=
  wave_shift p u (shear_cancel l) y

theorem sheared_first (u : ℂ → Vec) (l y : ℂ) :
    first p u (shearBase l) (y + pt 0 (-h)) =
      (Harper.diagonal h e y - (D s (I*k) l).val h y) * first p u (shearBase l) y +
      (B e s (I*k) l).val h y * wave p u (shearBase l) y 1 := by
  simp [first,sheared_shift,system_eq,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem sheared_prev (hs : Surface e s k) (u : ℂ → Vec) (l y : ℂ) :
    first p u (shearBase l) (y + pt 0 h) =
      (D s (I*k) l).val h (y + pt 0 h) * first p u (shearBase l) y -
      (B e s (I*k) l).val h (y + pt 0 h) * wave p u (shearBase l) y 1 := by
  have hx := sheared_shift p u l (y + pt 0 h)
  rw [succ_prev] at hx
  simpa [first,system_eq] using recover_prev (system_det hs _ _ _) hx

theorem sheared_difference (hs : Surface e s k) (u : ℂ → Vec) (l : ℂ) (x : ℝ)
    (hb : (B e s (I*k) l).val h (x + pt 0 h) ≠ 0) :
    Chart.difference h (ratio (B e s (I*k) l) h 0)
      (companion (B e s (I*k) l) (D s (I*k) l) h 0 e) (first p u (shearBase l)) x = 0 := by
  have hx := eliminate hb (sheared_first p u l x) (sheared_prev p hs u l x)
  rw [pt_add,pt_add] at hx
  simpa only [Chart.difference,companion,ratio,prev,Harper.coeff,pt_zero,
    Complex.ofReal_zero,add_zero,pt_add] using hx

theorem denominator {U : Laurent} {E : ℂ → ℂ} {ζ : ℂ}
    (ha : Approx h 0 ζ (ratio U h 0) E ε) (hd : δ ≤ 4)
    (hb : ε + 2*π*h ≤ δ/8) (x : ℝ) : U.val h (x + pt 0 h) ≠ 0 := by
  intro hx
  have h₀ := ha.near_one x (by simp)
  simp [ratio,prev,hx] at h₀
  linarith [mul_nonneg (by positivity : 0 ≤ 2*π) ha.h_nonneg]

theorem chart_no_vanishing (hh : 0 < h) (hsmall : h < 1/8) (hs : Surface e s k)
    (hδ : 0 < δ) (hd : δ ≤ 4) (he : -4 + δ ≤ e)
    (ha : Approx h 0 e (ratio (B e s (I*k) l) h 0)
      (companion (B e s (I*k) l) (D s (I*k) l) h 0 e) ε)
    (hb : ε + 2*π*h ≤ δ/8) :
    ¬ CriticalAMO.Frame.HasVanishingSection p.D.atlas := by
  rintro ⟨u,n,hu,hn,h₁,hi⟩
  obtain ⟨c,hc⟩ := first_strip p hh hsmall hu (hi.vanishes h₁) (shearBase l)
  have hz := ha.kernel_eq_zero hc (by linarith [Real.pi_pos]) hδ hd (by simpa using he) hb
    (fun x => sheared_difference p hs u l x (denominator ha hd hb x))
  have hfirst := real_zero (first_entire p hu (shearBase l)) hz
  let z := (↑(0:ℝ) : ℂ) + pt 0 h
  have hx := sheared_first p u l z
  rw [hfirst,hfirst,mul_zero,zero_add] at hx
  have hy := (mul_eq_zero.mp hx.symm).resolve_left (denominator ha hd hb 0)
  apply wave_ne p hn (L := shearBase l) (by simp) z
  funext i
  fin_cases i
  · exact hfirst z
  · exact hy

theorem chart_framed (hh : 0 < h) (hsmall : h < 1/8) (hs : Surface e s k)
    (hδ : 0 < δ) (hd : δ ≤ 4) (he : -4 + δ ≤ e)
    (ha : Approx h 0 e (ratio (B e s (I*k) l) h 0)
      (companion (B e s (I*k) l) (D s (I*k) l) h 0 e) ε)
    (hb : ε + 2*π*h ≤ δ/8) : CriticalAMO.Frame.Framed p.D.atlas :=
  (p.D.dichotomy p.N.freq p.N.entire).resolve_left
    (chart_no_vanishing p hh hsmall hs hδ hd he ha hb)

theorem surface_im (hs : ‖s‖ = 1) (he : Surface e s k) :
    2*(1+k^2)*s.im = -(k*e) := by
  have hn : s ≠ 0 := norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)
  have h₁ : s * conj s = 1 := by rw [Complex.mul_conj',hs]; simp
  have h₂ : (e:ℂ)*(I*k) + (1-(I*k)^2)*(s-conj s) = 0 := by
    apply mul_left_cancel₀ hn
    unfold Surface at he
    linear_combination he - (1-(I*k)^2) * h₁
  have hx := congrArg Complex.im h₂
  simp [sq,Complex.mul_re,Complex.mul_im] at hx
  linear_combination hx

abbrev RealParams := ℝ × ℂ × ℝ

def complexify (v : RealParams) : Params := ((v.1:ℂ),v.2.1,I*v.2.2)

def OrdinaryBelow (v : RealParams) (a : ℝ) : Prop :=
  Surface v.1 v.2.1 v.2.2 → ∀ h : ℝ, 0 < h → h < a →
    ∀ q : Construction h v.1 v.2.1 v.2.2, CriticalAMO.Frame.Framed q.D.atlas

/-- The shear is chosen once at the center (e,s,k), even at k = 0.
The same threshold works for all actual constructions nearby. -/
theorem local_framed (he : -4 < e) (hk : |k| ≤ 1) (hs : ‖s‖ = 1) (hp : Surface e s k) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ v in 𝓝 (e,s,k), OrdinaryBelow v a := by
  obtain ⟨ha,hb,hu⟩ := slope_avoids he hk hs (surface_im hs hp)
  obtain ⟨δ,H,hδ,hd,hH,hnb⟩ := local_window (l := I*slope k)
    (w := complexify (e,s,k)) (by simpa [complexify] using he) ha hb hu
  have hc : Continuous complexify := by unfold complexify; fun_prop
  refine ⟨min (1/8) H,lt_min (by norm_num) hH,?_⟩
  filter_upwards [(hc.tendsto _).eventually hnb] with v hv
  intro hsurf h hh hsmall q
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨ε,hε,hε'⟩ := hv.2 h h₂.le 0 (by rw [abs_zero]; positivity)
  exact chart_framed q hh h₁ hsurf hδ hd (by simpa [complexify] using hv.1)
    (l := I*slope k) hε hε'

theorem OrdinaryBelow.mono {v : RealParams} {a b : ℝ} (ha : OrdinaryBelow v a) (hb : b ≤ a) :
    OrdinaryBelow v b :=
  fun hp h hh hsmall => ha hp h hh (hsmall.trans_le hb)

open Set

theorem compact_framed {K : Set RealParams} (hK : IsCompact K)
    (hgood : ∀ v ∈ K, -4 < v.1 ∧ |v.2.2| ≤ 1 ∧ ‖v.2.1‖ = 1 ∧ Surface v.1 v.2.1 v.2.2) :
    ∃ a : ℝ, 0 < a ∧ ∀ v ∈ K, OrdinaryBelow v a := by
  apply hK.induction_on (p := fun S => ∃ a : ℝ, 0 < a ∧ ∀ v ∈ S, OrdinaryBelow v a)
  · exact ⟨1,one_pos,by simp⟩
  · rintro S T hs ⟨a,ha,ht⟩
    exact ⟨a,ha,fun v hv => ht v (hs hv)⟩
  · rintro S T ⟨a,ha,hs⟩ ⟨b,hb,ht⟩
    refine ⟨min a b,lt_min ha hb,fun v hv => ?_⟩
    rcases hv with h|h
    · exact (hs v h).mono (min_le_left _ _)
    · exact (ht v h).mono (min_le_right _ _)
  · intro v hv
    obtain ⟨he,hk,hs,hp⟩ := hgood v hv
    obtain ⟨a,ha,hnb⟩ := local_framed he hk hs hp
    exact ⟨{w | OrdinaryBelow w a},mem_nhdsWithin_of_mem_nhds hnb,a,ha,fun _ hw => hw⟩

theorem surface_closed : IsClosed {v : RealParams | Surface v.1 v.2.1 v.2.2} := by
  unfold Surface
  exact isClosed_eq (by fun_prop) continuous_const

/-- Uniform over the real parameter window in ReviewHalfPlane §1,
with an arbitrary finite upper energy cutoff. -/
theorem uniform_framed (hδ : 0 < δ) (E : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ h : ℝ, 0 < h → h < a → ∀ (e : ℝ) (s : ℂ) (k : ℝ),
      -4 + δ ≤ e → e ≤ E → |k| ≤ 1 → ‖s‖ = 1 → Surface e s k →
      ∀ p : Construction h e s k, CriticalAMO.Frame.Framed p.D.atlas := by
  let K : Set RealParams := (Icc (-4+δ) E ×ˢ Metric.sphere (0:ℂ) 1 ×ˢ Icc (-1) 1) ∩
    {v | Surface v.1 v.2.1 v.2.2}
  have hK : IsCompact K :=
    (isCompact_Icc.prod ((isCompact_sphere _ _).prod isCompact_Icc)).inter_right surface_closed
  have hm (v : RealParams) : v ∈ K ↔
      ((-4+δ ≤ v.1 ∧ v.1 ≤ E) ∧ ‖v.2.1‖ = 1 ∧ |v.2.2| ≤ 1) ∧ Surface v.1 v.2.1 v.2.2 := by
    simp [K,abs_le]
  obtain ⟨a,ha,ha'⟩ := compact_framed hK (fun v hv => by
    obtain ⟨⟨⟨he,-⟩,hs,hk⟩,hp⟩ := (hm v).mp hv
    exact ⟨by linarith,hk,hs,hp⟩)
  refine ⟨a,ha,fun h hh hsmall e s k he he' hk hs hp =>
    ha' (e,s,k) ((hm _).mpr ⟨⟨⟨he,he'⟩,hs,hk⟩,hp⟩) hp h hh hsmall⟩

theorem uniform_solution (hδ : 0 < δ) (E : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ h : ℝ, 0 < h → h < a → Gauss.SmallDivisor h →
      ∀ (e : ℝ) (s : ℂ) (k : ℝ), -4 + δ ≤ e → e ≤ E → |k| ≤ 1 →
      ‖s‖ = 1 → Surface e s k → ∃ B A P Q, FirstSolution h (realTransfer e s k) B A P Q := by
  obtain ⟨a,ha,hf⟩ := uniform_framed hδ E
  refine ⟨a,ha,fun h hh hsmall hd e s k he he' hk hs hp => ?_⟩
  obtain ⟨q⟩ := construct hs hp hh hd
  have hq := hf h hh hsmall e s k he he' hk hs hp q
  obtain ⟨W,p⟩ := SmoothCylinder.Frame.ordinary_exists hq
  exact ⟨_,_,_,_,first_solution hs hp hh q.N hq p⟩

end CriticalAMO.AntiDecay
