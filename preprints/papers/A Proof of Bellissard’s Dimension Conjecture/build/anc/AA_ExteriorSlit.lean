module

public import AA_ExteriorNormalize
public import AA_SlitBarrier

/-! # Propagating (A6) to a fixed real neighborhood of e = 4 -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.Exterior
open WindowAnchors HalfShift.Chart Filter Set
open AntiDecay (RealParams complexify)
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise

variable {p : Point}

def Outside : Prop :=
  ∀ v : Point, 4 < v.e → v.e ≤ 5 → |v.k| ≤ 1 → Source v

/-- A fixed complex domain, with a fixed open neighborhood of real
parameters on which every actual point has exponentially small height.
There is no phase normalization on the Harper axis. -/
def RealControl (p : Point) : Prop :=
  ∃ (S : Set Params) (U : Set RealParams), S ∈ 𝓝 p.params ∧ U ∈ 𝓝 (realData p) ∧
    ∃ B K : ℝ, 0 < B ∧ ∀ h : ℝ, 0 < h → h < B → Gauss.SmallDivisor h →
      ∃ A P Q : Params → Mat, Bound h K S (height P Q) ∧
        (∀ v : Point, v.params ∈ S → ∃ q, Output h v A P Q q) ∧
        ∀ v : Point, realData v ∈ U → v.params ∈ S ∧
          ‖height P Q v.params‖ ≤ Real.exp (-(1/(8*h)))

theorem real_control (hw : Outside) (a : Source p) (he : p.e = 4) (hk : |p.k| ≤ 1) :
    RealControl p := by
  obtain ⟨S,hs,B,K,hB,hf⟩ := a
  obtain ⟨R,hR,hD⟩ := within hs he
  obtain ⟨r,hr,hsl⟩ := Barrier.slit K hR
  obtain ⟨η,hη,hn⟩ := enters he hk hr.1 R
  obtain ⟨δ,hδ,ha⟩ := a6_height hη (fun v hv => hw v (by linarith))
  let T : Set RealParams := {v | S ∈ 𝓝 (complexify v) ∧
      ((∀ z : ℂ, ‖z‖ ≤ R → ray v z ∈ S) ∧
        ∀ t : ℝ, |t| ≤ R → liftE v.1 v.2.2 t ≤ 5) ∧
      ∀ t ∈ Icc r R, 4 + η ≤ liftE v.1 v.2.2 t ∧ |v.2.2 * Real.exp (-t)| ≤ 1}
  have ht : T ∈ 𝓝 (realData p) := by
    have hc : Continuous complexify := by unfold complexify; fun_prop
    have h₀ : ∀ᶠ v in 𝓝 p.params, S ∈ 𝓝 v := eventually_mem_nhds_iff.mpr hs
    exact ((hc.tendsto (realData p)).eventually h₀).and (hD.and hn)
  refine ⟨S,interior T,hs,interior_mem_nhds.mpr ht,min B δ,K,lt_min hB hδ,?_⟩
  intro h hh hb hd
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  obtain ⟨A,P,Q,hb',ho⟩ := hf h hh hb₁ hd
  refine ⟨A,P,Q,hb',ho,fun v hv => ?_⟩
  have hs' : S ∈ 𝓝 v.params := (show realData v ∈ T from interior_subset hv).1
  refine ⟨mem_of_mem_nhds hs',restore (hb'.continuousAt hs') (mem_interior_iff_mem_nhds.mp hv)
    (fun w hw' hw₀ => ?_)⟩
  obtain ⟨-,⟨hin,hup⟩,hlo⟩ := hw'
  let f := height P Q ∘ ray (realData w)
  have hc : ‖f 0‖ ≤ Real.exp (-(1/(8*h))) := by
    apply hsl hh
    · intro z hz
      exact ⟨(hb'.hol _ (ray_entire _) z (hin z hz)).differentiableAt,hb'.norm _ (hin z hz)⟩
    intro x hx
    have hm : |x| ≤ R := by rw [abs_of_pos (hr.1.trans_le hx.1)]; exact hx.2
    have hi : ray (realData w) x ∈ S := hin _ (by simpa using hm)
    rw [along_params] at hi
    obtain ⟨q,hq⟩ := ho _ hi
    obtain ⟨hl,hk'⟩ := hlo x hx
    dsimp only [f,Function.comp_apply]
    rw [along_params]
    exact ha h hh hb₂ hd (along w x) hl (hup x hm) hk' (along_normal hw₀ _) A P Q q hq
  simpa only [f,Function.comp_apply,ray_zero,Point.params,realData] using hc

end CriticalAMO.Monodromy.Exterior
