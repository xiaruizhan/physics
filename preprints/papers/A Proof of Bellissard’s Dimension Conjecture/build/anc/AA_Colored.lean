module

public import AA_Bellissard
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

variable {K L : Set ℝ} {C r : ℝ≥0}

/-- The color can change with the approximation. The same color must control
all pairs within a class, not just the two sides of an individual gap. -/
def ColoredAt (K L : Set ℝ) (C r : ℝ≥0) (ε : ℝ≥0∞) : Prop :=
  ∃ (b : ℝ → Bool) (f : ℝ → ℝ), MapsTo f K L ∧
    ∀ x ∈ K, ∀ y ∈ K, b x = b y →
      edist x y ≤ C * edist (f x) (f y) ^ (r : ℝ) + ε

private theorem dimH_of_embedding {f : ℝ → ℝ} (hr : 0 < r) (h : MapsTo f K L)
    (hp : ∀ x ∈ K, ∀ y ∈ K, edist x y ≤ C * edist (f x) (f y) ^ (r : ℝ)) :
    dimH K ≤ dimH L / r := by
  have hi : InjOn f K := by
    intro x hx y hy he
    have hxy := hp x hx y hy
    rw [he, edist_self, ENNReal.zero_rpow_of_pos (NNReal.coe_pos.mpr hr),
      mul_zero] at hxy
    exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp hxy)
  have hh : HolderOnWith C r (Function.invFunOn f K) (f '' K) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hi.leftInvOn_invFunOn hx, hi.leftInvOn_invFunOn hy]
    exact hp x hx y hy
  have hl := hh.dimH_image_le hr
  rw [hi.invFunOn_image (Subset.refl K)] at hl
  exact hl.trans (ENNReal.div_le_div_right (dimH_mono h.image_subset) _)

theorem ColoredAt.dimH_le (h : ColoredAt K L C r 0) (hr : 0 < r) :
    dimH K ≤ dimH L / r := by
  obtain ⟨b, f, hf, hp⟩ := h
  let S (i : Bool) := {x ∈ K | b x = i}
  have he : K = ⋃ i, S i := by
    ext x
    simp [S]
  rw [he, dimH_iUnion]
  refine iSup_le fun i => dimH_of_embedding (C := C) hr (f := f)
    (fun _ hx => hf hx.1) ?_
  intro x hx y hy
  simpa using hp x hx.1 y hy.1 (hx.2.trans hy.2.symm)

theorem ColoredAt.close (hL : IsCompact L)
    {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n, ColoredAt K L C r (ε n)) : ColoredAt K L C r 0 := by
  classical
  choose b f hf hp using h
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hb (x : ℝ) : ∃ i, ∀ᶠ n in (u : Filter ℕ), b n x = i := by
    obtain ⟨i, -, hi⟩ := isCompact_univ.ultrafilter_le_nhds'
      (u.map fun n => b n x) univ_mem
    rw [Ultrafilter.coe_map] at hi
    exact ⟨i, hi (isOpen_discrete ({i} : Set Bool) |>.mem_nhds (mem_singleton i))⟩
  have hy (x : ℝ) : ∃ y, x ∈ K → y ∈ L ∧
      Tendsto (fun n => f n x) (u : Filter ℕ) (𝓝 y) := by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, ht⟩ := hL.ultrafilter_le_nhds' (u.map fun n => f n x)
        (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall (fun n => hf n hx)))
      rw [Ultrafilter.coe_map] at ht
      exact ⟨y, fun _ => ⟨hy, ht⟩⟩
    · exact ⟨0, fun h' => False.elim (hx h')⟩
  choose color hc using hb
  choose g hg using hy
  refine ⟨color, g, fun x hx => (hg x hx).1, ?_⟩
  intro x hx y hy he
  have ht := (hg x hx).2.edist (hg y hy).2
  have ht' := (ENNReal.continuous_rpow_const (y := (r : ℝ))).continuousAt.tendsto.comp ht
  refine ge_of_tendsto ((ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) ht'
    (Or.inr ENNReal.coe_ne_top)).add (hε.mono_left hu)) ?_
  filter_upwards [hc x, hc y] with n h₁ h₂
  exact hp n x hx y hy (h₁.trans (he.trans h₂.symm))

/-- The power and the constant can depend on the frequency, the constant
also on the power. No uniformity of the rate of convergence is required. -/
theorem bellissard_of_colored (h : ∀ᵐ x ∂frequencies,
    ∀ r : ℝ≥0, 0 < r → r < 1 →
      ∃ (C : ℝ≥0) (ε : ℕ → ℝ≥0∞), Tendsto ε atTop (𝓝 0) ∧
        ∀ n, ColoredAt (energies x) (energies (shear x)) C r (ε n)) :
    Bellissard := by
  apply bellissard_iff_shear.mpr
  filter_upwards [h] with x hx
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ≥0) < 1)
  have ht' : Tendsto (fun n => (r n : ℝ≥0∞)) atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_coe.mpr ht
  rw [← mul_one (dimension x)]
  apply le_of_tendsto' (ENNReal.Tendsto.const_mul ht' (Or.inl one_ne_zero))
  intro n
  obtain ⟨C, ε, hε, hs⟩ := hx (r n) (hr n).1 (hr n).2
  exact ENNReal.mul_le_of_le_div
    ((ColoredAt.close (compact_energies (shear x)) hε hs).dimH_le (hr n).1)

end CriticalAMO
