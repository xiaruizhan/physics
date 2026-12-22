module

public import AA_GermDirection

/-! # Uniform normalization of the Laurent end -/

@[expose] public section
noncomputable section
namespace CriticalAMO.EndParam
open Filter Set LaurentEnd Cohomology
open Tangent (Mat q0)
open scoped Topology

variable {x : Data} {h : ℝ} {g u v b : Data → ℂ → ℂ}

theorem Control.solve_mul (hg : Control x g) (hs : Gauss.SmallDivisor h)
    (h₀ : ∀ᶠ p in 𝓝 x, g p 0 = 1) :
    ∃ b : Data → ℂ → ℂ, Control x b ∧ (∀ᶠ p in 𝓝 x, b p 0 = 1) ∧
      (∀ p z, b p z ≠ 0) ∧
      ∀ᶠ p : Data × ℂ in 𝓝 (x,0), b p.1 (rotation h*p.2) = g p.1 p.2 * b p.1 p.2 := by
  have ha : AnalyticAt ℂ Complex.log (g x 0) :=
    analyticAt_id.clog (by simp [h₀.self_of_nhds, Complex.one_mem_slitPlane])
  obtain ⟨μ,hμ,hz,he⟩ := (hg.apply ha).solve hs (h₀.mono fun _ hp => by simp [hp])
  refine ⟨fun p z => Complex.exp (μ p z),hμ.apply analyticAt_id.cexp',
    hz.mono (fun _ hp => by simp [hp]),fun _ _ => Complex.exp_ne_zero _,?_⟩
  filter_upwards [he,hg.cont.eventually_ne (h₀.self_of_nhds.trans_ne one_ne_zero)] with p hp hn
  apply (div_eq_iff (Complex.exp_ne_zero _)).mp
  rw [← Complex.exp_sub,hp]
  exact Complex.exp_log hn

theorem Control.frame (hu : Control x u) (hv : Control x v) (hb : Control x b)
    (hv₀ : v x 0 = 0) (hb₀ : b x 0 = 1) (i j : Fin 2) :
    Control x (fun p z => LaurentEnd.frame (u p z) (v p z) (b p z) i j) := by
  apply (hu.pair (hv.pair hb)).apply (A := fun y => LaurentEnd.frame y.1 y.2.1 y.2.2 i j)
  have hd : AnalyticAt ℂ (fun y : Data => (1 - y.1*y.2.1)*y.2.2) (u x 0,v x 0,b x 0) :=
    (analyticAt_const.sub (analyticAt_fst.mul (analyticAt_fst.comp analyticAt_snd))).mul
      (analyticAt_snd.comp analyticAt_snd)
  have hn : (1 - u x 0*v x 0)*b x 0 ≠ 0 := by simp [hv₀,hb₀]
  fin_cases i <;> fin_cases j <;> simp [LaurentEnd.frame,-one_div]
  · exact analyticAt_fst.div hd hn
  · exact analyticAt_snd.comp analyticAt_snd
  · exact analyticAt_const.div hd hn
  · exact (analyticAt_fst.comp analyticAt_snd).mul (analyticAt_snd.comp analyticAt_snd)


def Surface (p : Data) := p.1*p.2.1*p.2.2 + (1-p.2.2^2)*(p.2.1^2-1) = 0

def Law (h : ℝ) (F : Data → ℂ → Mat) (w : Data × ℂ) :=
  Surface w.1 → w.2 ≠ 0 →
    transfer w.1.1 w.1.2.1 w.1.2.2 w.2 * F w.1 w.2 =
      F w.1 (rotation h*w.2) * !![-w.2,0;0,-1/w.2]

structure Germ (x : Data) (h : ℝ) (F : Data → ℂ → Mat) : Prop where
  bound : ∀ i j, Control x (fun p z => F p z i j)
  center : ∀ᶠ p in 𝓝 x, F p 0 = !![p.2.2,1;1,0]
  det : ∀ᶠ p : Data × ℂ in 𝓝 (x,0), (F p.1 p.2).det = -1
  law : ∀ᶠ p in 𝓝 (x,0), Law h F p

theorem normalized (x : Data) (hs : Gauss.SmallDivisor h) :
    ∃ F, Germ x h F := by
  obtain ⟨u,v,hu,hv,h₀,hd⟩ := directions x (norm_rotation h)
  let g : Data → ℂ → ℂ := fun p z => pointD (p,z) 0 0 + pointD (p,z) 0 1 * v p z
  have hg : Control x g := by
    apply (((parameter x).pair (coordinate x)).pair hv).apply
      (A := fun p => pointD p.1 0 0 + pointD p.1 0 1 * p.2)
    exact ((entries _ 0 0).comp analyticAt_fst).add
      (((entries _ 0 1).comp analyticAt_fst).mul analyticAt_snd)
  obtain ⟨b,hb,hb₀,hbn,he⟩ := hg.solve_mul hs
    (h₀.mono fun p hp => by simp [g,pointD,q0,hp.2])
  have hn : ∀ᶠ p : Data × ℂ in 𝓝 (x,0), 1 - u p.1 p.2*v p.1 p.2 ≠ 0 :=
    (continuousAt_const.sub (hu.cont.mul hv.cont)).eventually_ne
      (by simp [h₀.self_of_nhds.2])
  refine ⟨fun p z => frame (u p z) (v p z) (b p z),
    hu.frame hv hb h₀.self_of_nhds.2 hb₀.self_of_nhds,?_,
    hn.mono fun _ hp => det_frame hp (hbn _ _),?_⟩
  · filter_upwards [h₀,hb₀] with p hp hq
    simp [frame,hp.1,hp.2,hq]
  filter_upwards [hd,he,hn,(rotate x (rotation h)).eventually hn] with p hD hE h₁ h₂
  intro hM hz
  exact unscale hz (map_frame (det_D₀ hM hz) hD.1 hD.2 hE h₁ h₂ (hbn _ _) (hbn _ _))

end CriticalAMO.EndParam
