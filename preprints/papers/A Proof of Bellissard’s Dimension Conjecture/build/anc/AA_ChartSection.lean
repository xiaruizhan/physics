module

public import AA_WindingLocal
public import AA_W4Ends
import Mathlib.Tactic.Linarith

/-! # Local inverses of the signed chart modulo even translations -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Filter LabelLattice PlaneWind
open Monodromy (Point)
open CriticalAMO.Orientation (params)
open scoped Topology Stability

variable {h : ℝ} {p : Point} {x : P}

private theorem move_J (h : ℝ) (a : ℤ) :
    ∃ g : Point → Point, Continuous g ∧
      ∀ q, same (pos h (g q)) (pos h q + embed (a,0)) := by
  by_cases ha : a % 2 = 0
  · refine ⟨id,continuous_id,fun q => ?_⟩
    have he : (a:ℝ) = 2*↑(a/2 : ℤ) := by exact_mod_cast (show a = 2*(a/2) by omega)
    refine same_of_parity (-(a/2)) 0 ?_ ?_
    · simp [embed,he]
    simp [embed]
  have hc : Continuous J := by
    apply Stability.isom.isUniformInducing.isInducing.continuous_iff.mpr
    have hp := Stability.isom.continuous
    exact hp.fst.neg.prodMk (hp.snd.fst.neg.prodMk hp.snd.snd)
  refine ⟨J,hc,fun q => ?_⟩
  have he : (a:ℝ) = 1+2*↑(a/2 : ℤ) := by
    exact_mod_cast (show a = 1+2*(a/2) by omega)
  obtain ⟨j,hj⟩ := J_pos h q
  rw [hj]
  refine same_of_parity (j.1-a/2) j.2 ?_ ?_
  · simp [evenGrid,embed,he]
    ring
  simp [evenGrid,embed]

private theorem move_D (h : ℝ) (b : ℤ) (hk : b % 2 ≠ 0 → p.k ≠ 0) :
    ∃ g : Point → Point, ContinuousAt g p ∧
      ∀ᶠ q in 𝓝 p, same (pos h (g q)) (pos h q + embed (0,b)) := by
  by_cases hb : b % 2 = 0
  · refine ⟨id,continuousAt_id,Eventually.of_forall fun q => ?_⟩
    have he : (b:ℝ) = 2*↑(b/2 : ℤ) := by exact_mod_cast (show b = 2*(b/2) by omega)
    refine same_of_parity 0 (-(b/2)) ?_ ?_
    · simp [embed]
    simp [embed,he]
  let g (q : Point) := if hq : q.k ≠ 0 then D h q hq else q
  have hp : ContinuousAt params p := Stability.isom.continuous.continuousAt
  have hn : ∀ᶠ q in 𝓝 p, q.k ≠ 0 := hp.snd.snd.eventually_ne (hk hb)
  refine ⟨g,?_,?_⟩
  · apply Stability.isom.isUniformInducing.isInducing.continuousAt_iff.mpr
    let s := fun q : Point => RotationJet.Angle.phase (Real.pi*h) / q.s
    let k := fun q : Point => -q.k⁻¹
    have hs : ContinuousAt s p := continuousAt_const.div hp.snd.fst
      (norm_ne_zero_iff.mp (p.phase_unit.trans_ne one_ne_zero))
    have hc : ContinuousAt k p := (hp.snd.snd.inv₀ (hk hb)).neg
    have he : ContinuousAt (fun q => -(2*(1+(k q)^2)*(s q).im)/k q) p :=
      ((continuousAt_const.mul (continuousAt_const.add (hc.pow 2))).mul hs.im).neg.div hc
        (by simp [k,hk hb])
    refine (he.prodMk (hs.prodMk hc)).congr ?_
    filter_upwards [hn] with q hq
    simp only [Function.comp_apply,g,dite_eq_left hq]
    rfl
  filter_upwards [hn] with q hq
  have he : (b:ℝ) = 1+2*↑(b/2 : ℤ) := by
    exact_mod_cast (show b = 1+2*(b/2) by omega)
  obtain ⟨j,hj⟩ := D_pos h hq
  rw [show g q = D h q hq from dite_eq_left hq,hj]
  refine same_of_parity j.1 (j.2-b/2) ?_ ?_
  · simp [evenGrid,embed]
  simp [evenGrid,embed,he]
  ring

private theorem move (h : ℝ) (j : Z) (hk : j.2 % 2 ≠ 0 → p.k ≠ 0) :
    ∃ g : Point → Point, ContinuousAt g p ∧
      ∀ᶠ q in 𝓝 p, same (pos h (g q)) (pos h q + embed j) := by
  obtain ⟨f,hf,he⟩ := move_D h j.2 hk
  obtain ⟨g,hg,ht⟩ := move_J h j.1
  refine ⟨g ∘ f,hg.continuousAt.comp hf,?_⟩
  filter_upwards [he] with q hq
  obtain ⟨a,ha⟩ := ht (f q)
  obtain ⟨b,hb⟩ := hq
  refine ⟨a+b,?_⟩
  rw [Function.comp_apply,ha,hb]
  ext <;> simp [evenGrid,embed] <;> ring

private theorem finite_pos (h : ℝ) (p : Point) (j : Z) : pos h p ≠ embed j := by
  intro he
  obtain ⟨z,hz,ho⟩ := orbit_cell h p
  obtain ⟨i,hi|hi⟩ := orbit_forward ho
  · rw [pos_point,he] at hi
    exact not_lattice hz (j+i) (by rw [hi]; ext <;> simp [embed])
  rw [pos_point,he] at hi
  exact not_lattice hz (-j+i) (by rw [hi]; ext <;> simp [embed])

private theorem in_panel {j : Z} (hz : pos h p - embed j ∈ panel) :
    pos h p - embed j ∈ cell := by
  by_contra hn
  obtain ⟨hy,hx|hx⟩ := missing hz hn
  · exact finite_pos h p j (sub_eq_zero.mp (Prod.ext hx hy))
  apply finite_pos h p (j+(1,0))
  have he : pos h p - embed j = ((1:ℝ),(0:ℝ)) := Prod.ext hx hy
  rw [sub_eq_iff_eq_add.mp he]
  ext <;> simp [embed,add_comm]

private theorem branch (U : Set Point) (hu : U ∈ 𝓝 p) (h : ℝ) (j : Z) :
    ∀ᶠ y in 𝓝 (pos h p), y - embed j ∈ panel → ∃ q ∈ U, same y (pos h q) := by
  let z := pos h p - embed j
  have hz : Tendsto (fun y => y - embed j) (𝓝 (pos h p)) (𝓝 z) :=
    (continuous_id.sub continuous_const).tendsto _
  by_cases hm : z ∈ panel
  case neg =>
    have hc : IsClosed panel := isClosed_Icc.prod isClosed_Icc
    filter_upwards [hz.eventually (hc.isOpen_compl.mem_nhds hm)] with y hy
    exact fun h => (hy h).elim
  have hc : z ∈ cell := in_panel hm
  let a := point h z hc
  have hk : j.2 % 2 ≠ 0 → a.k ≠ 0 := by
    intro hj ha
    have ht : height p.k = j.2 := sub_eq_zero.mp ((coupling_zero_iff hc.2.1).mp ha)
    have hn := height_mem p.k
    rw [ht] at hn
    have hi : (-1:ℤ) < j.2 ∧ j.2 < 1 :=
      by exact_mod_cast (show (-1:ℝ) < j.2 ∧ (j.2:ℝ) < 1 from hn)
    omega
  obtain ⟨g,hg,he⟩ := move h j hk
  have ha : g a = p := by
    apply pos_inj (h:=h)
    have ht := he.self_of_nhds
    rw [show pos h a = z from pos_point hc,show z + embed j = pos h p from sub_add_cancel _ _] at ht
    exact ht
  have hu' : ∀ᶠ q in 𝓝 a, g q ∈ U := hg.preimage_mem_nhds (by rwa [ha])
  classical
  let k (v : P) := if hv : v ∈ cell then point h v hv else a
  have hk' : Tendsto k (𝓝[cell] z) (𝓝 a) := by
    apply Stability.isom.tendsto_nhds_iff.mpr
    have hf := (chart_cont (z:=(h,z)) hc).comp (f:=fun y : P => (h,y))
      (continuousAt_const.prodMk continuousAt_id)
    refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp_apply,k,dite_eq_left hy]
    rfl
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ panel → w ∈ cell := by
    by_cases h₀ : z.2 = 0
    · filter_upwards [(continuous_fst.tendsto z).eventually
        (isOpen_Ioo.mem_nhds (hc.2.2 h₀))] with w hw hm'
      exact ⟨hm'.1,abs_le.mpr hm'.2,fun _ => hw⟩
    filter_upwards [continuous_snd.continuousAt.eventually_ne h₀] with w hw hm'
    exact ⟨hm'.1,abs_le.mpr hm'.2,fun h => (hw h).elim⟩
  filter_upwards [hz.eventually (eventually_nhdsWithin_iff.mp
    (hk'.eventually (he.and hu'))),hz.eventually hnear] with y hy hw hv
  have hc' : y - embed j ∈ cell := hw hv
  obtain ⟨ht,hu''⟩ := hy hc'
  refine ⟨_,hu'',same_iff.mpr ?_⟩
  have hpos : pos h (k (y - embed j)) = y - embed j := by
    rw [show k (y - embed j) = point h _ hc' from dite_eq_left hc',pos_point]
  rw [hpos,sub_add_cancel] at ht
  exact (same_iff.mp ht).symm

/- Near a finite point we need only finitely many closed panels. Each
branch reaches the specified neighborhood, including on both seams. -/
private theorem nearby (U : Set Point) (hu : U ∈ 𝓝 p) (h : ℝ) :
    ∀ᶠ y in 𝓝 (pos h p), ∃ q ∈ U, same y (pos h q) := by
  let S := Icc (-2:ℤ) 1
  let T := Icc (-1:ℤ) 1
  have hb : ∀ᶠ y in 𝓝 (pos h p), ∀ a ∈ S, ∀ b ∈ T,
      y - embed (a,b) ∈ panel → ∃ q ∈ U, same y (pos h q) :=
    (eventually_all_finite (finite_Icc _ _)).mpr fun a _ =>
      (eventually_all_finite (finite_Icc _ _)).mpr fun b _ => branch U hu h (a,b)
  have hx : (pos h p).1 ∈ Ioo (-2:ℝ) 2 := by
    have hm := abs_le.mp ((xi_abs h p).le.trans (xi_mem h p).2)
    exact ⟨by change -2 < signX h p; linarith,by change signX h p < 2; linarith⟩
  filter_upwards [hb,(continuous_fst.tendsto _).eventually (isOpen_Ioo.mem_nhds hx),
    (continuous_snd.tendsto _).eventually (isOpen_Ioo.mem_nhds (height_mem p.k))]
    with y hy ha hb'
  let a := ⌊y.1⌋
  let b := ⌊y.2+1/2⌋
  have ha' : a ∈ S := by
    have hl : (-2:ℤ) ≤ a := Int.le_floor.mpr (by push_cast; exact ha.1.le)
    have hr : a < (2:ℤ) := by exact_mod_cast ((Int.floor_le y.1).trans_lt ha.2)
    exact ⟨hl,by omega⟩
  have ht : b ∈ T := by
    have hl : (-1:ℤ) ≤ b := Int.le_floor.mpr (by push_cast; linarith [hb'.1])
    have hr : b < (2:ℤ) := by
      exact_mod_cast ((Int.floor_le (y.2+1/2)).trans_lt
        (show y.2+1/2 < 2 by linarith [hb'.2]))
    exact ⟨hl,by omega⟩
  apply hy a ha' b ht
  change y.1 - (a:ℝ) ∈ Icc (0:ℝ) 1 ∧ y.2 - (b:ℝ) ∈ Icc (-(1/2):ℝ) (1/2)
  unfold a b
  constructor <;> constructor <;>
    linarith [Int.floor_le y.1,Int.lt_floor_add_one y.1,
      Int.floor_le (y.2+1/2),Int.lt_floor_add_one (y.2+1/2)]

/-- Keep the chosen period-two representative through a neighborhood
of a finite point. In particular there is no change of deck sign. -/
theorem section_at (hx : same x (pos h p)) :
    ∃ f : P → Point, f x = p ∧ ContinuousAt f x ∧ ∀ᶠ y in 𝓝 x, same y (pos h (f y)) := by
  classical
  let f (y : P) := if hu : ∃ q, same y (pos h q) then hu.choose else p
  have hf (y : P) (q : Point) (he : same y (pos h q)) : f y = q := by
    have hu : ∃ q, same y (pos h q) := ⟨q,he⟩
    rw [show f y = hu.choose from dite_eq_left hu]
    exact pos_inj (h:=h) (same_iff.mpr ((same_iff.mp hu.choose_spec).symm.trans (same_iff.mp he)))
  have hn (U : Set Point) (hu : U ∈ 𝓝 p) : ∀ᶠ y in 𝓝 x, ∃ q ∈ U, same y (pos h q) := by
    obtain ⟨j,hj⟩ := hx
    have he : Tendsto (fun y => y - evenGrid j) (𝓝 x) (𝓝 (pos h p)) := by
      have hc : Continuous (fun y : P => y - evenGrid j) := by fun_prop
      simpa only [hj,add_sub_cancel_right] using hc.tendsto x
    filter_upwards [he.eventually (nearby U hu h)] with y hy
    obtain ⟨q,hq,i,hi⟩ := hy
    refine ⟨q,hq,i+j,?_⟩
    rw [sub_eq_iff_eq_add.mp hi]
    ext <;> simp [evenGrid,embed] <;> ring
  refine ⟨f,hf x p hx,?_,?_⟩
  · change Tendsto f (𝓝 x) (𝓝 (f x))
    rw [hf x p hx]
    intro U hu
    change ∀ᶠ y in 𝓝 x, f y ∈ U
    filter_upwards [hn U hu] with y hy
    obtain ⟨q,hq,he⟩ := hy
    rwa [hf y q he]
  filter_upwards [hn univ univ_mem] with y hy
  obtain ⟨q,_,he⟩ := hy
  rwa [hf y q he]

end CriticalAMO.Winding.Decode
