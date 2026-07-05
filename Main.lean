import Mathlib

open scoped BigOperators
open scoped Real
open scoped Classical
open scoped ENNReal

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

/-!
# Logarithmic capacity and polar sets

We formalize the logarithmic capacity of a compact set `E ⊆ ℂ` and prove that adding
or removing a compact polar set `P` does not change the capacity:
`cap E = cap (E ∪ P) = cap (E \ P)`.

## Design

The logarithmic energy of a (Borel) measure `μ` is
`I(μ) = ∬ log (1/|z-w|) dμ dμ`.
The kernel `log (1/|z-w|)` is `+∞` on the diagonal and can be negative when `|z-w| > 1`.
To handle this cleanly with Mathlib's `ℝ≥0∞`-valued `lintegral`, we split the kernel into
its positive and negative parts:

* `logKernelPos z w = log⁺ (1/|z-w|)` with value `⊤` on the diagonal, and
* `logKernelNeg z w = log⁺ |z-w|`,

so that (in the extended reals) `log (1/|z-w|) = logKernelPos - logKernelNeg`.
The corresponding energies `Epos`, `Eneg : Measure ℂ → ℝ≥0∞` give the total energy
`energy μ = (Epos μ : EReal) - (Eneg μ : EReal)`.

The (negative logarithm of the) capacity is the *Robin constant*
`robin A = ⨅ μ, energy μ`, the infimum over probability measures `μ` with `μ Aᶜ = 0`
(i.e. carried by `A`).  The capacity is `cap A = exp (- robin A)`, with the convention
that `robin A = ⊤` gives `cap A = 0`.  A set is *polar* when `cap P = 0`.

The diagonal singularity `⊤` is exactly what forces atomic (and, more generally, polar)
measures to have infinite energy, so that single points and countable compact sets are
polar, matching the classical theory.
-/

namespace LogCapacity

open MeasureTheory Metric

/-- Positive part of the logarithmic kernel `log (1/|z-w|)`, with the diagonal singularity
`+∞`.  Off the diagonal it is `ENNReal.ofReal (log (1/|z-w|))`, which equals
`log (1/|z-w|)` when `|z-w| ≤ 1` and `0` otherwise. -/
noncomputable def logKernelPos (z w : ℂ) : ℝ≥0∞ :=
  if z = w then ⊤ else ENNReal.ofReal (Real.log ((dist z w)⁻¹))

/-- Negative part of the logarithmic kernel: `log⁺ |z-w| = max (log |z-w|) 0`. -/
noncomputable def logKernelNeg (z w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (dist z w))

/-- Positive part of the logarithmic energy of `μ`. -/
noncomputable def Epos (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ w, logKernelPos z w ∂μ ∂μ

/-- Negative part of the logarithmic energy of `μ`. -/
noncomputable def Eneg (μ : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ w, logKernelNeg z w ∂μ ∂μ

/-- The logarithmic energy of `μ`, valued in `EReal = [-∞, +∞]`. -/
noncomputable def energy (μ : Measure ℂ) : EReal :=
  (Epos μ : EReal) - (Eneg μ : EReal)

/-- `μ` is a probability measure carried by `A` (i.e. `μ Aᶜ = 0`). -/
def IsProbOn (μ : Measure ℂ) (A : Set ℂ) : Prop :=
  IsProbabilityMeasure μ ∧ μ Aᶜ = 0

/-- The Robin constant of `A`: the infimum of the logarithmic energy over probability
measures carried by `A`.  Equal to `-∞·` ... in the classical normalization this is
`- log (cap A)`. -/
noncomputable def robin (A : Set ℂ) : EReal :=
  ⨅ (μ : Measure ℂ) (_ : IsProbOn μ A), energy μ

/-- The logarithmic capacity of `A`. -/
noncomputable def cap (A : Set ℂ) : ℝ :=
  if robin A = ⊤ then 0 else Real.exp (-(robin A).toReal)

/-- A set is polar when its logarithmic capacity is zero. -/
def IsPolar (P : Set ℂ) : Prop := cap P = 0

/-! ## EReal arithmetic helpers -/

lemma top_sub_coe_ennreal (b : ℝ≥0∞) (hb : b ≠ ⊤) :
    (⊤ : EReal) - (b : EReal) = ⊤ := by
  convert EReal.top_add_of_ne_bot _ using 1;
  rw [ ne_eq, EReal.neg_eq_bot_iff ] ; aesop

lemma coe_sub_coe_ne_top (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (a : EReal) - (b : EReal) ≠ ⊤ := by
  cases a <;> cases b <;> norm_cast at *;
  exact ne_of_lt ( EReal.coe_lt_top _ )

/-
If the negative energy is finite, the total energy is `+∞` iff the positive energy is.
-/
lemma energy_eq_top_iff {μ : Measure ℂ} (h : Eneg μ ≠ ⊤) :
    energy μ = ⊤ ↔ Epos μ = ⊤ := by
  unfold energy
  constructor
  · intro htop
    by_contra h'
    exact coe_sub_coe_ne_top (Epos μ) (Eneg μ) h' h htop
  · intro h'
    rw [h', EReal.coe_ennreal_top, top_sub_coe_ennreal _ h]

/-! ## Scaling and monotonicity of `Epos` -/

/-
The positive energy scales quadratically: `Epos (c • μ) = c² • Epos μ`.
-/
lemma Epos_smul (c : ℝ≥0∞) (hc : c ≠ ⊤) (μ : Measure ℂ) :
    Epos (c • μ) = c ^ 2 * Epos μ := by
  unfold Epos;
  simp +decide [ pow_two, mul_assoc, MeasureTheory.lintegral_const_mul', hc ]

/-
The positive energy is monotone in the measure.
-/
lemma Epos_mono {μ ν : Measure ℂ} (h : μ ≤ ν) : Epos μ ≤ Epos ν := by
  apply_rules [ MeasureTheory.lintegral_mono' ];
  exact fun x => MeasureTheory.lintegral_mono' h ( fun y => by aesop )

/-! ## Finiteness of the negative energy on bounded sets -/

/-
For a probability measure carried by a ball, the negative energy is finite.
-/
lemma Eneg_lt_top_of_subset_ball (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : μ (closedBall (0 : ℂ) R)ᶜ = 0) : Eneg μ ≠ ⊤ := by
  refine' ne_of_lt ( lt_of_le_of_lt ( MeasureTheory.lintegral_mono_ae _ ) _ );
  refine' fun z => ENNReal.ofReal ( Real.log ( 2 * |R| + 1 ) );
  · filter_upwards [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hR ] with z hz ; simp_all +decide [ logKernelNeg ];
    refine' le_trans ( MeasureTheory.lintegral_mono_ae _ ) _;
    refine' fun w => ENNReal.ofReal ( Real.log ( 2 * |R| + 1 ) );
    · filter_upwards [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hR ] with w hw ; simp_all +decide [ dist_eq_norm ];
      by_cases h : ‖z - w‖ = 0 <;> simp_all +decide;
      exact ENNReal.ofReal_le_ofReal ( Real.log_le_log ( norm_pos_iff.mpr h ) ( by cases abs_cases R <;> linarith [ norm_sub_le z w ] ) );
    · norm_num;
  · simp

/-- For a probability measure carried by a compact set, the negative energy is finite. -/
lemma Eneg_ne_top_of_supp {μ : Measure ℂ} [IsProbabilityMeasure μ] {A : Set ℂ}
    (hA : IsCompact A) (hsupp : μ Aᶜ = 0) : Eneg μ ≠ ⊤ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hA.isBounded
  have hball : μ (closedBall (0 : ℂ) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 hR) hsupp
  exact Eneg_lt_top_of_subset_ball μ R hball

/-! ## Polar sets have infinite Robin constant -/

lemma robin_eq_top_of_polar {P : Set ℂ} (hpol : IsPolar P) : robin P = ⊤ := by
  by_contra h
  have : cap P = Real.exp (-(robin P).toReal) := by
    unfold cap; rw [if_neg h]
  have hpos : 0 < cap P := by rw [this]; exact Real.exp_pos _
  exact absurd hpol (by unfold IsPolar; exact ne_of_gt hpos)

/-! ## The key lemma: positive mass on a polar set forces infinite energy -/

/-
If `μ` gives positive mass to a compact polar set `P` (and `μ` has finite negative
energy), then `μ` has infinite total energy.
-/
lemma energy_top_of_measure_pos {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {P : Set ℂ} (hP : IsCompact P) (hpolar : robin P = ⊤)
    (hEneg : Eneg μ ≠ ⊤) (hpos : 0 < μ P) : energy μ = ⊤ := by
  -- By assumption, $P$ is compact and polar, so we can apply the key lemma `energy_eq_top_iff`.
  have hEpos_infty : ⨅ (ν : Measure ℂ) (hν : IsProbOn ν P), Epos ν = ⊤ := by
    convert hpolar using 1;
    constructor <;> intro h <;> simp_all +decide [ robin ];
    intro ν hν; specialize hpolar ν hν; rw [ energy_eq_top_iff ] at hpolar; aesop;
    convert Eneg_ne_top_of_supp hP hν.2 using 1;
    exact hν.1;
  -- Since `μ P` is positive, we can apply the lemma about scaling and monotonicity.
  have hEpos_mu : Epos (μ.restrict P) = ((μ P) : ℝ≥0∞) ^ 2 * ⨅ (ν : Measure ℂ) (hν : IsProbOn ν P), Epos ν := by
    convert Epos_smul ( μ P ) _ ( ( μ P ) ⁻¹ • μ.restrict P ) using 1;
    · rw [ smul_smul, ENNReal.mul_inv_cancel ] <;> aesop;
    · refine' congr_arg _ ( le_antisymm _ _ );
      · refine' iInf₂_le _ _;
        constructor;
        · constructor;
          simp +decide [ MeasureTheory.Measure.smul_apply ];
          rw [ ENNReal.inv_mul_cancel ] <;> aesop;
        · simp +decide [ MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply, hP.measurableSet.compl ];
      · refine' le_iInf fun ν => le_iInf fun hν => _;
        refine' le_trans _ ( hEpos_infty ▸ iInf₂_le ν hν );
        exact le_top;
    · exact MeasureTheory.measure_ne_top _ _;
  simp_all +decide;
  rw [ ENNReal.mul_top ] at hEpos_mu;
  · exact energy_eq_top_iff hEneg |>.2 <| le_top.antisymm <| hEpos_mu ▸ Epos_mono ( Measure.restrict_le_self );
  · aesop

/-! ## Monotonicity of the Robin constant -/

lemma IsProbOn.mono {μ : Measure ℂ} {A B : Set ℂ} (hAB : A ⊆ B) (h : IsProbOn μ A) :
    IsProbOn μ B :=
  ⟨h.1, measure_mono_null (Set.compl_subset_compl.2 hAB) h.2⟩

lemma robin_mono {A B : Set ℂ} (hAB : A ⊆ B) : robin B ≤ robin A :=
  le_iInf₂ fun μ h => iInf₂_le μ (h.mono hAB)

/-! ## Sanity check: singletons are polar

This confirms the definition of `IsPolar` is non-degenerate: any single point (and hence
by `capacity_eq` any compact set together with it) is polar, exactly as in the classical
theory.  It also witnesses that the hypotheses of the main theorem are simultaneously
satisfiable for genuinely different sets `E`, `E ∪ P`, `E \ P`. -/

lemma isPolar_singleton (a : ℂ) : IsPolar ({a} : Set ℂ) := by
  -- By definition of `IsPolar`, we need to show that `robin {a} = ⊤`.
  unfold IsPolar
  rw [cap];
  split_ifs <;> simp_all +decide [ robin ];
  rename_i h; obtain ⟨ μ, hμ₁, hμ₂ ⟩ := h; have := hμ₁.2; simp_all +decide [ IsProbOn ] ;
  -- Since $\mu(\{a\}) = 1$, we have $\mu = \delta_a$, the Dirac measure at $a$.
  have h_dirac : μ = MeasureTheory.Measure.dirac a := by
    ext s; by_cases hs : a ∈ s <;> simp_all +decide ;
    · exact le_antisymm ( le_trans ( MeasureTheory.measure_mono ( Set.subset_univ _ ) ) ( by norm_num ) ) ( this ▸ MeasureTheory.measure_mono ( Set.singleton_subset_iff.mpr hs ) );
    · exact MeasureTheory.measure_mono_null ( fun x hx => by aesop ) ( show μ { a }ᶜ = 0 from by rw [ MeasureTheory.measure_compl ( by aesop ) ( by aesop ) ] ; aesop );
  unfold energy at hμ₂; simp_all +decide [ Epos, Eneg ] ;
  unfold logKernelPos logKernelNeg at hμ₂; simp_all +decide ;

/-! ## Main results -/

/-- Adjoining a compact polar set does not change the Robin constant. -/
theorem robin_union (E P : Set ℂ) (hE : IsCompact E) (hP : IsCompact P)
    (hpol : IsPolar P) : robin E = robin (E ∪ P) := by
  have hpolTop : robin P = ⊤ := robin_eq_top_of_polar hpol
  refine le_antisymm ?_ (robin_mono (Set.subset_union_left))
  refine le_iInf₂ fun μ hμ => ?_
  haveI := hμ.1
  have hEneg : Eneg μ ≠ ⊤ := Eneg_ne_top_of_supp (hE.union hP) hμ.2
  by_cases hPpos : 0 < μ P
  · rw [energy_top_of_measure_pos hP hpolTop hEneg hPpos]; exact le_top
  · have hP0 : μ P = 0 := by simpa using le_antisymm (not_lt.1 hPpos) (zero_le _)
    have hEsupp : μ Eᶜ = 0 := by
      have : μ Eᶜ ≤ μ (E ∪ P)ᶜ + μ P := by
        refine le_trans (measure_mono ?_) (measure_union_le _ _)
        intro x hx
        by_cases hxP : x ∈ P
        · exact Or.inr hxP
        · exact Or.inl (by simp [hx, hxP])
      rw [hμ.2, hP0] at this
      simpa using this
    exact iInf₂_le μ ⟨hμ.1, hEsupp⟩

/-- Removing a compact polar set does not change the Robin constant. -/
theorem robin_diff (E P : Set ℂ) (hE : IsCompact E) (hP : IsCompact P)
    (hpol : IsPolar P) : robin E = robin (E \ P) := by
  have hpolTop : robin P = ⊤ := robin_eq_top_of_polar hpol
  refine le_antisymm (robin_mono Set.diff_subset) ?_
  refine le_iInf₂ fun μ hμ => ?_
  haveI := hμ.1
  have hEneg : Eneg μ ≠ ⊤ := Eneg_ne_top_of_supp hE hμ.2
  by_cases hPpos : 0 < μ P
  · rw [energy_top_of_measure_pos hP hpolTop hEneg hPpos]; exact le_top
  · have hP0 : μ P = 0 := by simpa using le_antisymm (not_lt.1 hPpos) (zero_le _)
    have hEsupp : μ (E \ P)ᶜ = 0 := by
      have : μ (E \ P)ᶜ ≤ μ Eᶜ + μ P := by
        refine le_trans (measure_mono ?_) (measure_union_le _ _)
        intro x hx
        by_cases hxE : x ∈ E
        · exact Or.inr (by by_contra hxP; exact hx ⟨hxE, hxP⟩)
        · exact Or.inl hxE
      rw [hμ.2, hP0] at this
      simpa using this
    exact iInf₂_le μ ⟨hμ.1, hEsupp⟩

/-- Equal Robin constants give equal capacities. -/
theorem cap_congr {A B : Set ℂ} (h : robin A = robin B) : cap A = cap B := by
  unfold cap; rw [h]

/-- **Main theorem.**  For compact `E` and a compact polar set `P`, the logarithmic
capacity is unchanged by adjoining or removing `P`:
`cap E = cap (E ∪ P) = cap (E \ P)`. -/
theorem capacity_eq (E P : Set ℂ) (hE : IsCompact E) (hP : IsCompact P)
    (hpol : IsPolar P) :
    cap E = cap (E ∪ P) ∧ cap E = cap (E \ P) :=
  ⟨cap_congr (robin_union E P hE hP hpol), cap_congr (robin_diff E P hE hP hpol)⟩

end LogCapacity