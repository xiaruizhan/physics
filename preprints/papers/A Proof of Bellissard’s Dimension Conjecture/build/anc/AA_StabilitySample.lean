module

public import AA_StabilityNear
public import AA_StabilitySelect

/-! # Local Lipschitz control at real evaluation points and their unit translates -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy Matrix
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

variable {p : Point} {A : Family} {B : Point → Family} {h : ℝ}

theorem Near.const (p : Point) (X : Mat) : Near p (fun _ => X) :=
  ⟨0,univ,univ_mem,(LipschitzWith.const X).lipschitzOnWith⟩

theorem Actual.base (a : Actual h p A) (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hb : ∀ᶠ q in 𝓝 p, Actual h q (B q)) (x : ℝ) (hx : x ∈ Icc 0 h) :
    Near p (fun q => B q x) := by
  obtain ⟨C,Y,hC,hY,he⟩ := a.bound hh hd hb
  have hz : (x:ℂ) ∈ box h Y := inside_box _ _ (core_inside hh _ (by
    simpa [core,hY.le] using hx))
  have hc : Near p (fun q => change A (B q) x) := by
    apply near_of_pair (K := ⟨C,hC.le⟩)
    filter_upwards [he] with q hq
    rw [dist_eq_norm]
    exact hq _ hz
  apply ((Near.const p (A x)).mul hc).congr
  exact Eventually.of_forall fun q => by
    change A x * change A (B q) x = B q x
    rw [change,← Matrix.mul_assoc,adj_right (a.det _),one_mul]

theorem Actual.advance (a : Actual h p A) (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hb : ∀ᶠ q in 𝓝 p, Actual h q (B q)) (x : ℝ) (hx : x ∈ Icc 0 h) (n : ℕ) :
    Near p (fun q => B q (↑(x+n*h) : ℂ)) := by
  induction n with
  | zero => simpa using a.base hh hd hb x hx
  | succ n ih =>
    apply ((local_system p (x+n*h : ℝ)).near.mul ih).congr
    filter_upwards [hb] with q hq
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,Complex.ofReal_add (x+n*h) h,hq.shift]

theorem Actual.sample (a : Actual h p A) (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hb : ∀ᶠ q in 𝓝 p, Actual h q (B q)) (x : ℝ) (hx : 0 ≤ x) :
    Near p (fun q => B q x) := by
  let n := ⌊x/h⌋₊
  have hl : n*h ≤ x := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le))
  have hu : x < (n+1:ℝ)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x/h))
  simpa using a.advance hh hd hb (x-n*h) ⟨by linarith,by linarith⟩ n

theorem Actual.right (a : Actual h p A) (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hb : ∀ᶠ q in 𝓝 p, Actual h q (B q)) (x : ℝ) (hx : 0 ≤ x) :
    Near p (fun q => Orientation.right (B q) x) := by
  have hu := (a.sample hh hd hb x hx).smooth (cdAdj _)
  have hv := a.sample hh hd hb (x+1) (by linarith)
  have ht (X : Mat) : ContDiffAt ℝ 1 (fun Y : Mat => Yᵀ) X := by
    have hi : ContDiffAt ℝ 1 (fun M : Mat => M) X := contDiffAt_id
    exact cdMat (fun i j => cdEntry hi j i)
  apply ((hu.mul hv).smooth (ht _)).congr
  filter_upwards [hb] with q hq
  rw [Orientation.right,adj_inv (hq.det _),Complex.ofReal_add,Complex.ofReal_one]

theorem Actual.samples (a : Actual h p A) (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hb : ∀ᶠ q in 𝓝 p, Actual h q (B q)) :
    Near p (fun q => Orientation.samples h (B q)) := by
  have hr := a.right hh hd hb
  simpa only [Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_ofNat,Orientation.samples]
    using (hr 0 le_rfl).pair ((hr (h/2) (by positivity)).pair (hr (h/4) (by positivity)))

end CriticalAMO.Stability
