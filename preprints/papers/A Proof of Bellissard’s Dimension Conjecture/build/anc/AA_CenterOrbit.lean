module

public import AA_Floquet
public import AA_CenterDistortion
public import AA_BoundedOrbit

/-! # Normalized two-sided vector states from rational centers, at any height -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Distortion
open Chambers RotationJet Monodromy Matrix Periodic RealUpper Set
open FrameSection (Vec)
open Tangent (Mat)
open Complex (I)
open scoped Matrix.Norms.Elementwise Real Topology

variable {q : ℕ} {r k e : ℝ} {s : ℂ}

def stateBox : Set (ℝ × (ℤ → Vec)) := Icc 0 1 ×ˢ {u | ∀ i, ‖u i‖ ≤ 1}

theorem compact_stateBox : IsCompact stateBox := by
  refine isCompact_Icc.prod (isCompact_pi_infinite (s := fun _ : ℤ =>
    {v : Vec | ‖v‖ ≤ 1}) fun i => ?_)
  simpa [Metric.closedBall] using isCompact_closedBall (0 : Vec) 1

theorem peak {θ : ℝ} {u : ℤ → Vec} {j : ℤ} {F : ℂ → Mat}
    (hper : Function.Periodic F 1) (ho : Orbit r θ F u)
    (hmax : ∀ n, ‖u n‖ ≤ ‖u j‖) (h0 : u 0 ≠ 0) :
    ∃ v ∈ stateBox, ‖v.2 0‖ = 1 ∧ Orbit r v.1 F v.2 := by
  let φ := θ + j*r
  let w (n : ℤ) := ((‖u j‖ : ℂ)⁻¹) • u (j+n)
  have hp := (norm_pos_iff.mpr h0).trans_le (hmax 0)
  have hw (n : ℤ) : ‖w n‖ = ‖u (j+n)‖ / ‖u j‖ := by
    unfold w
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_eq_inv_mul]
  refine ⟨(Int.fract φ,w),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩,?_,?_⟩
  · intro n
    exact (hw n).trans_le ((div_le_one hp).mpr (hmax _))
  · exact (hw 0).trans (by rw [add_zero,div_self hp.ne'])
  intro n
  have hh : F ((Int.fract φ + n*r : ℝ) : ℂ) = F ((θ + (j+n:ℤ)*r : ℝ) : ℂ) := by
    rw [Int.fract, sub_add_eq_add_sub,Complex.ofReal_sub,Complex.ofReal_intCast,
      ← mul_one (⌊φ⌋:ℂ), hper.sub_int_mul_eq]
    congr 2
    dsimp [φ]
    push_cast
    ring
  change w (n+1) = F ((Int.fract φ + n*r : ℝ) : ℂ) *ᵥ w n
  unfold w
  rw [← add_assoc,ho,hh,mulVec_smul]

theorem center_state (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hs : Surface e s k) (hc : center (root r) q e s (I*k) = 0) :
    ∃ v ∈ stateBox, ‖v.2 0‖ = 1 ∧ Orbit r v.1 (raw e s k) v.2 := by
  let θ : ℝ := ((π/2)/q)/(2*π)
  let x := Circle.exp (2*π*θ)
  have hx : x = centerPhase q := by
    unfold x θ centerPhase
    rw [mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity)]
  let M := factors e s (I*k) (phases r x)
  have hp : ∀ n, M (n+q) = M n := by
    intro n
    simp only [M, factors, Function.comp_apply, periodic_phase hη]
  have hd : (leftProduct M q).det = 1 := factors_det hs _ _
  have ht : (leftProduct M q).trace = 0 := by
    unfold M
    rw [hx, factors_trace hq hη, hc]
  have h4 : 0 < 4*q := by omega
  let a : Vec := ![1,0]
  let w (n : ℕ) := leftProduct M n *ᵥ a
  let u (i : ℤ) := w (representative (4*q) i)
  have ho : Orbit r θ (raw e s k) u := by
    intro i
    have hv : M (representative (4*q) i) = raw e s k ((θ+i*r:ℝ):ℂ) := by
      change LaurentEnd.transfer e s (I*k) (phases r x (representative (4*q) i)) = _
      rw [phase_at hq hη, Circle.coe_exp,add_comm (i*r)]
      simp [raw,GaussianEnd.phase]
    unfold u w
    rw [extend_frame h4 (period_frame hp hd ht),hv,← mulVec_mulVec]
  obtain ⟨j,hj,hmax⟩ := (Finset.range (4*q)).exists_max_image
    (fun n => ‖w n‖) (Finset.nonempty_range_iff.mpr h4.ne')
  have hj' : representative (4*q) (j:ℤ) = j := by
    rw [representative,Int.emod_eq_of_lt (by omega) (by exact_mod_cast Finset.mem_range.mp hj)]
    simp
  refine peak (j := j) (fun z => by simp only [raw,GaussianEnd.phase_unit]) ho ?_ ?_
  · intro n
    unfold u
    rw [hj']
    exact hmax _ (Finset.mem_range.mpr (representative_lt h4 n))
  · intro hu
    simpa [u,w,representative,leftProduct,a] using congrFun hu 0

def chartMatrix (e k : ℝ) := raw e (Energy.phase 1 e k) k

theorem continuous_chartMatrix :
    Continuous (fun p : (ℝ × ℝ) × ℝ => chartMatrix p.1.1 p.1.2 p.2) := by
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => GaussianEnd.phase p.2) := by
    unfold GaussianEnd.phase
    fun_prop
  have hs := (Energy.ct_s 1).comp (continuous_fst (Y := ℝ))
  have hi := hc.inv₀ fun p => GaussianEnd.phase_ne _
  unfold chartMatrix raw LaurentEnd.transfer ConePairing.laurent
  simp only [id_eq]
  refine Continuous.sub (Continuous.sub ?_ (hc.smul ?_)) (hi.smul ?_)
  all_goals
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Tangent.c0,Tangent.p0,Tangent.q0] <;> fun_prop

open Filter in
theorem spectrum_limit {r' e' k' : ℕ → ℝ} {q' : ℕ → ℕ} {U : Ultrafilter ℕ}
    (hr : Tendsto r' (U : Filter ℕ) (𝓝 r))
    (he : Tendsto e' (U : Filter ℕ) (𝓝 e))
    (hk : Tendsto k' (U : Filter ℕ) (𝓝 k))
    (hq : ∀ n, 0 < q' n) (hη : ∀ n, IsPrimitiveRoot (root (r' n)) (q' n))
    (hl : ∀ n, (k' n,e' n) ∈ locus (Energy.chart 1) (r' n) (q' n)) :
    Spectrum r (chartMatrix e k) := by
  choose v hv hv₀ ho using fun n =>
    center_state (e := e' n) (k := k' n) (s := Energy.phase 1 (e' n) (k' n))
      (hq n) (hη n) (hl n).1.2 (hl n).2
  obtain ⟨p,hp,ht⟩ := compact_stateBox.ultrafilter_le_nhds' (U.map v)
    (Ultrafilter.mem_map.mpr (Eventually.of_forall hv))
  rw [Ultrafilter.coe_map] at ht
  change Tendsto v (U : Filter ℕ) (𝓝 p) at ht
  have ht' (i : ℤ) : Tendsto (fun n => (v n).2 i) (U : Filter ℕ) (𝓝 (p.2 i)) :=
    tendsto_pi_nhds.mp ht.snd_nhds i
  refine ⟨p.1,p.2,1,?_,hp.2,?_⟩
  · intro i
    have hmv : Continuous (fun w : Mat × Vec => w.1 *ᵥ w.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have hm := continuous_chartMatrix.continuousAt.tendsto.comp
      ((he.prodMk_nhds hk).prodMk_nhds (ht.fst_nhds.add (hr.const_mul (i:ℝ))))
    refine tendsto_nhds_unique_of_eventuallyEq (ht' (i+1))
      (hmv.continuousAt.tendsto.comp (hm.prodMk_nhds (ht' i))) ?_
    exact Eventually.of_forall fun n => ho n i
  · have hh : ‖p.2 0‖ = 1 := tendsto_nhds_unique_of_eventuallyEq (ht' 0).norm
      tendsto_const_nhds (Eventually.of_forall hv₀)
    exact norm_ne_zero_iff.mp (hh.trans_ne one_ne_zero)

end CriticalAMO.Distortion
