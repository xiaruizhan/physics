module

public import AA_GreenLimit
public import AA_TwistGreen
public import AA_CenterPhaseApprox
public import AA_CenterCount

/-! # Every irrational Harper spectral point is approximated by rational centers -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Filter Topology Harper

variable {α E ε : ℝ} {r : ℕ → ℝ} {q : ℕ → ℕ}

theorem no_persistent_gap (hα : Irrational α) (hE : E ∈ energies α)
    (hr : Tendsto r atTop (𝓝 α)) (hq : ∀ n, 0 < q n)
    (hη : ∀ n, IsPrimitiveRoot (root (r n)) (q n)) (hε : 0 < ε)
    (hg : ∀ n, ∀ e : ℝ, center (root (r n)) (q n) e 1 0 = 0 → ε ≤ |E-e|) :
    False := by
  have : ∀ n, NeZero (q n) := fun n => ⟨(hq n).ne'⟩
  obtain ⟨p,hp,h0,hs⟩ := (energies_iff hα E).mp hE
  have hdiv := tendsto_denominator hα hr hq hη
  have hex (n : ℕ) : ∃ v : Cyclic (q n), ‖v‖ ≤ ε⁻¹ ∧
      CyclicGreen (r n) (approxPhase p.1 (q n)) E (centerPhase (q n)) v :=
    twist_green (hq n) (hη n) (approxPhase_pow (hq n) p.1) hε (hg n)
  choose v hb hv using hex
  obtain ⟨w,hw⟩ := limit_green hdiv hr (tendsto_approxPhase hdiv p.1) (tendsto_centerPhase hdiv)
    v hb hv
  exact no_green_column hs hp.2 (show p.2 0 ≠ 0 by simp [h0]) w hw

theorem eventually_center_near (hα : Irrational α) (hE : E ∈ energies α)
    (hr : Tendsto r atTop (𝓝 α)) (hq : ∀ n, 0 < q n)
    (hη : ∀ n, IsPrimitiveRoot (root (r n)) (q n)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ e : ℝ, center (root (r n)) (q n) e 1 0 = 0 ∧ |E-e| < ε := by
  by_contra h
  obtain ⟨φ,hφ,hg⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  apply no_persistent_gap hα hE (hr.comp hφ.tendsto_atTop)
    (q := q ∘ φ) (fun n => hq _) (fun n => hη _) hε
  exact fun n e he => le_of_not_gt (fun hn => hg n ⟨e,he,hn⟩)

theorem energies_iff_center_limit (hα : Irrational α) (hr : Tendsto r atTop (𝓝 α))
    (hq : ∀ n, 0 < q n) (hη : ∀ n, IsPrimitiveRoot (root (r n)) (q n)) :
    E ∈ energies α ↔ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 E) ∧
      ∀ n, center (root (r n)) (q n) (e n) 1 0 = 0 := by
  constructor
  · intro hE
    choose U hc hu using fun n => harper_centers (hq n) (hη n) (s := 1) (by simp)
    choose e he hmin using fun n => (U n).exists_min_image (fun x => |E-x|)
      (Finset.card_pos.mp (by rw [hc]; exact hq n))
    refine ⟨e,Metric.tendsto_nhds.mpr ?_,fun n => (hu n _).mp (he n)⟩
    intro δ hδ
    filter_upwards [eventually_center_near hα hE hr hq hη hδ] with n hn
    obtain ⟨x,hx,hd⟩ := hn
    rw [dist_comm,Real.dist_eq]
    exact (hmin n x ((hu n x).mpr hx)).trans_lt hd
  · rintro ⟨e,he,hc⟩
    exact mem_energies_of_centers hα hr he hq hη hc

end CriticalAMO.Chambers
