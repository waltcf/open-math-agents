import OMAReductions.R_atoms_bind_at_most_one_extra_electron_R1

/-!
# Monotonicity of `E(N, Z)` in `N`, and Lieb's bound `N < 2Z + 1`

Known result: E. H. Lieb, Bound on the maximum negative ionization of atoms and molecules,
Phys. Rev. A 29 (1984) 3018. The proof here works with the quadratic form only (no operator, no minimiser).

* `lieb_lower`. Let `ψ` be a near-minimiser and suppose the last electron is bound. Multiply `ψ` by
  `√(1 - t ∑ φ(x_i))` with the bounded weight `φ = 1/(ε + 1/√(|x|² + η²))`, for which `1/φ` is superharmonic. The
  variational principle bounds `Re ⟨φψ, (H - E)ψ⟩` from above; Lieb's identity and the triangle inequality bound it
  from below by a multiple of the mass away from the nucleus, which stays positive by the Coulomb bound `stab`.
* `E_succ_le`. Put one more electron far away in a wide bump and antisymmetrise.
-/


section
namespace IonLieb
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Pos (N : ℕ) := Fin N → E3
abbrev Spin (N : ℕ) := Fin N → Fin 2
def IsTrialState {N : ℕ} (ψ : Spin N → Pos N → ℂ) : Prop :=
  (∀ s, ContDiff ℝ 1 (ψ s) ∧ HasCompactSupport (ψ s)) ∧
  (∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
    ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x) ∧
  ∑ s, ∫ x, ‖ψ s x‖ ^ 2 = 1
noncomputable def gradSq {N : ℕ} (f : Pos N → ℂ) (x : Pos N) : ℝ :=
  ∑ i, ∑ α : Fin 3, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single α 1))‖ ^ 2
noncomputable def energyForm {N : ℕ} (V : E3 → ℝ) (ψ : Spin N → Pos N → ℂ) : ℝ :=
  ∑ s, ∫ x, (gradSq (ψ s) x / 2 + ∑ i, V (x i) * ‖ψ s x‖ ^ 2 +
    ∑ i, ∑ j, if i < j then ‖ψ s x‖ ^ 2 / dist (x i) (x j) else 0)
noncomputable def groundEnergy (N : ℕ) (V : E3 → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : Spin N → Pos N → ℂ, IsTrialState ψ ∧ energyForm V ψ = e}
noncomputable def atomEnergy (N Z : ℕ) : ℝ :=
  groundEnergy N fun y => -(Z : ℝ) / ‖y‖
end IonLieb
end

section
open MeasureTheory
open scoped RealInnerProductSpace
namespace IonLieb
variable {N : ℕ}

/-- coordinate direction -/
noncomputable abbrev e (i : Fin N) (α : Fin 3) : Pos N := Pi.single i (EuclideanSpace.single α 1)

lemma int_cc {f : Pos N → ℝ} (h : Continuous f) (hc : HasCompactSupport f) : Integrable f :=
  h.integrable_of_hasCompactSupport hc

lemma cs_normsq {Ψ : Pos N → ℂ} (hc : HasCompactSupport Ψ) :
    HasCompactSupport (fun x => ‖Ψ x‖ ^ 2) :=
  hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)

lemma fderiv_normsq {Ψ : Pos N → ℂ} (h : ContDiff ℝ 1 Ψ) (x v : Pos N) :
    fderiv ℝ (fun x => ‖Ψ x‖ ^ 2) x v = 2 * ⟪Ψ x, fderiv ℝ Ψ x v⟫ := by
  have := ((h.differentiable (by norm_num)) x).hasFDerivAt.norm_sq
  rw [this.fderiv]; simp; ring

lemma ibp_field (U : Pos N →L[ℝ] E3) (i : Fin N)
    (hU : ∀ α, U (e i α) = EuclideanSpace.single α 1) (K K' : Pos N → ℝ)
    (hK : ContDiff ℝ 1 K) (hK' : ∀ x v, fderiv ℝ K x v = K' x * (2 * ⟪U x, U v⟫))
    (Ψ : Pos N → ℂ) (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) :
    ∫ x, (3 * K x + 2 * ‖U x‖ ^ 2 * K' x) * ‖Ψ x‖ ^ 2 =
      -∫ x, ∑ α, (U x α * K x) * (2 * ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫) := by
  have hUα : ∀ α, ContDiff ℝ 1 (fun x => U x α) := fun α =>
    ((EuclideanSpace.proj (𝕜 := ℝ) α).comp U).contDiff
  have hf : ∀ α, ContDiff ℝ 1 (fun x => U x α * K x) := fun α => (hUα α).mul hK
  have hg : ContDiff ℝ 1 (fun x => ‖Ψ x‖ ^ 2) := hΨ.norm_sq ℝ
  have hgc := cs_normsq hc
  have hdf : ∀ α x, fderiv ℝ (fun x => U x α * K x) x (e i α) = K x + 2 * (U x α) ^ 2 * K' x := by
    intro α x
    have h1 : HasFDerivAt (fun x => U x α) ((EuclideanSpace.proj (𝕜 := ℝ) α).comp U) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) α).comp U).hasFDerivAt
    have h2 := ((hK.differentiable (by norm_num)) x).hasFDerivAt
    have h4 : HasFDerivAt (fun x => U x α * K x) _ x := h1.mul h2
    rw [h4.fderiv]
    have h3 : ⟪U x, EuclideanSpace.single α (1:ℝ)⟫ = U x α := by
      simp [EuclideanSpace.inner_single_right]
    simp [hK', hU, h3]
    ring
  have key : ∀ α, ∫ x, (U x α * K x) * (2 * ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫) =
      -∫ x, (K x + 2 * (U x α) ^ 2 * K' x) * ‖Ψ x‖ ^ 2 := by
    intro α
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Pos N)))
      (f := fun x => U x α * K x) (g := fun x => ‖Ψ x‖ ^ 2) (v := e i α)
      (int_cc (((hf α).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.mul
        hg.continuous) hgc.mul_left)
      (int_cc ((hf α).continuous.mul ((hg.continuous_fderiv (by norm_num)).clm_apply
        continuous_const)) (hgc.fderiv_apply ℝ _ |>.mul_left))
      (int_cc ((hf α).continuous.mul hg.continuous) hgc.mul_left)
      (fun x _ => (hf α).differentiable (by norm_num) x)
      (fun x _ => hg.differentiable (by norm_num) x)
    simpa only [hdf, fderiv_normsq hΨ] using this
  have i1 : ∀ α, Integrable (fun x => (U x α * K x) * (2 * ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫)) := by
    intro α
    have : Integrable (fun x => (U x α * K x) * fderiv ℝ (fun x => ‖Ψ x‖ ^ 2) x (e i α)) :=
      int_cc ((hf α).continuous.mul ((hg.continuous_fderiv (by norm_num)).clm_apply
        continuous_const)) (hgc.fderiv_apply ℝ _ |>.mul_left)
    simpa only [fderiv_normsq hΨ] using this
  have i2 : ∀ α, Integrable (fun x => (K x + 2 * (U x α) ^ 2 * K' x) * ‖Ψ x‖ ^ 2) := by
    intro α
    have : Integrable (fun x => fderiv ℝ (fun x => U x α * K x) x (e i α) * ‖Ψ x‖ ^ 2) :=
      int_cc (((hf α).continuous_fderiv (by norm_num)).clm_apply continuous_const |>.mul
        hg.continuous) hgc.mul_left
    simpa only [hdf] using this
  rw [integral_finsetSum _ (fun α _ => i1 α)]
  simp only [key]
  rw [Finset.sum_neg_distrib, neg_neg, ← integral_finsetSum _ (fun α _ => i2 α)]
  congr 1; ext x
  have : ‖U x‖ ^ 2 = ∑ α, (U x α) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  rw [this]; simp [Fin.sum_univ_three]; ring

/-- regularised distance -/
noncomputable def rho (η : ℝ) (u : E3) : ℝ := √(‖u‖ ^ 2 + η ^ 2)

lemma rho_pos {η : ℝ} (hη : 0 < η) (u : E3) : 0 < rho η u := Real.sqrt_pos.2 (by positivity)
lemma rho_sq {η : ℝ} (u : E3) : rho η u ^ 2 = ‖u‖ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
lemma le_rho {η : ℝ} (u : E3) : ‖u‖ ≤ rho η u := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg η])
lemma rho_le {η : ℝ} (hη : 0 < η) (u : E3) : rho η u ≤ ‖u‖ + η :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg u]⟩

lemma contDiff_rho {η : ℝ} (hη : 0 < η) (U : Pos N →L[ℝ] E3) :
    ContDiff ℝ 1 (fun x => rho η (U x)) := by
  unfold rho
  exact ((U.contDiff.norm_sq ℝ).add contDiff_const).sqrt (fun x => by positivity)

lemma hasFDerivAt_rho {η : ℝ} (hη : 0 < η) (U : Pos N →L[ℝ] E3) (x : Pos N) :
    HasFDerivAt (fun x => rho η (U x)) ((rho η (U x))⁻¹ • (innerSL ℝ (U x)).comp U) x := by
  have h1 := (U.hasFDerivAt (x := x)).norm_sq.add_const (η ^ 2)
  have h2 := h1.sqrt (by positivity)
  refine HasFDerivAt.congr_fderiv (f := fun x => rho η (U x)) h2 (ContinuousLinearMap.ext fun v => ?_)
  have := (rho_pos hη (U x)).ne'
  unfold rho at this ⊢
  simp
  field_simp

end IonLieb
end

section
open MeasureTheory
open scoped RealInnerProductSpace
namespace IonLieb
variable {N : ℕ}

/-- kinetic density of electron `i` -/
noncomputable def kin (i : Fin N) (f : Pos N → ℂ) (x : Pos N) : ℝ :=
  ∑ α : Fin 3, ‖fderiv ℝ f x (e i α)‖ ^ 2

lemma gradSq_eq (f : Pos N → ℂ) (x : Pos N) : gradSq f x = ∑ i, kin i f x := rfl
lemma kin_nonneg (i : Fin N) (f : Pos N → ℂ) (x : Pos N) : 0 ≤ kin i f x :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma continuous_dir {Ψ : Pos N → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (v : Pos N) :
    Continuous (fun x => fderiv ℝ Ψ x v) :=
  (hΨ.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma continuous_kin (i : Fin N) {Ψ : Pos N → ℂ} (hΨ : ContDiff ℝ 1 Ψ) :
    Continuous (kin i Ψ) :=
  continuous_finsetSum _ fun _ _ => (continuous_dir hΨ _).norm.pow 2

lemma cs_of_zero {f : Pos N → ℝ} {Ψ : Pos N → ℂ} (hc : HasCompactSupport Ψ)
    (h : ∀ x, x ∉ tsupport Ψ → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro hc h

lemma fderiv_zero_off {Ψ : Pos N → ℂ} {x : Pos N} (h : x ∉ tsupport Ψ) : fderiv ℝ Ψ x = 0 := by
  by_contra h'
  exact h (support_fderiv_subset ℝ h')

lemma cs_kin (i : Fin N) {Ψ : Pos N → ℂ} (hc : HasCompactSupport Ψ) :
    HasCompactSupport (kin i Ψ) :=
  cs_of_zero hc fun x h => by simp [kin, fderiv_zero_off h]

lemma ae_ne (U : Pos N →L[ℝ] E3) (i : Fin N)
    (hU : ∀ α, U (e i α) = EuclideanSpace.single α 1) : ∀ᵐ x : Pos N, U x ≠ 0 := by
  have h : (LinearMap.ker (U : Pos N →ₗ[ℝ] E3)) ≠ ⊤ := by
    intro h
    have h1 : e i 0 ∈ LinearMap.ker (U : Pos N →ₗ[ℝ] E3) := h ▸ Submodule.mem_top
    have h2 : U (e i 0) = 0 := h1
    rw [hU] at h2
    have := congrArg (fun v : E3 => v 0) h2
    simp at this
  have := Measure.addHaar_submodule (volume : Measure (Pos N)) _ h
  rw [ae_iff]
  convert this using 2
  ext x; simp

lemma int3 {f g h : Pos N → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h)
    (a b : ℝ) : (∫ x, f x) + a * (∫ x, g x) + b * (∫ x, h x) = ∫ x, (f x + a * g x + b * h x) := by
  have h1 : Integrable (fun x => f x + a * g x) := hf.add (hg.const_mul a)
  rw [integral_add h1 (hh.const_mul b), integral_add hf (hg.const_mul a), integral_const_mul,
    integral_const_mul]

/-- regularised Coulomb stability -/
lemma stab_reg (U : Pos N →L[ℝ] E3) (i : Fin N)
    (hU : ∀ α, U (e i α) = EuclideanSpace.single α 1) {η : ℝ} (hη : 0 < η) {a : ℝ} (ha : 0 ≤ a)
    (Ψ : Pos N → ℂ) (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) :
    2 * a * ∫ x, ‖Ψ x‖ ^ 2 / rho η (U x) ≤ (∫ x, kin i Ψ x) + a ^ 2 * ∫ x, ‖Ψ x‖ ^ 2 := by
  have hρ := contDiff_rho hη U
  have hne : ∀ x, rho η (U x) ≠ 0 := fun x => (rho_pos hη _).ne'
  have h1 := ibp_field U i hU (fun x => (rho η (U x))⁻¹) (fun x => -(1/2) * (rho η (U x))⁻¹ ^ 3)
    (hρ.inv hne) (by
      intro x v
      have h : HasFDerivAt (fun x => (rho η (U x))⁻¹) _ x :=
        (hasDerivAt_inv (hne x)).comp_hasFDerivAt x (hasFDerivAt_rho hη U x)
      rw [h.fderiv]
      have := hne x
      simp
      field_simp) Ψ hΨ hc
  have cR : Continuous (fun x => rho η (U x)) := hρ.continuous
  have cU : ∀ α, Continuous (fun x => U x α) := fun α =>
    ((EuclideanSpace.proj (𝕜 := ℝ) α).comp U).continuous
  have cP := hΨ.continuous
  have cI : ∀ α, Continuous (fun x => ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫) := fun α =>
    cP.inner (continuous_dir hΨ _)
  have cRi : Continuous (fun x => (rho η (U x))⁻¹) := cR.inv₀ hne
  have cUn : Continuous (fun x => ‖U x‖) := U.continuous.norm
  have I1 : Integrable (fun x => ‖Ψ x‖ ^ 2 / rho η (U x)) :=
    int_cc ((cP.norm.pow 2).div cR hne) (cs_of_zero hc fun x h => by simp [image_eq_zero_of_notMem_tsupport h])
  have I2 : Integrable (fun x => (3 * (rho η (U x))⁻¹ + 2 * ‖U x‖ ^ 2 * (-(1/2) * (rho η (U x))⁻¹ ^ 3)) * ‖Ψ x‖ ^ 2) :=
    int_cc (by fun_prop) (cs_of_zero hc fun x h => by simp [image_eq_zero_of_notMem_tsupport h])
  have I3 : Integrable (fun x => ∑ α, (U x α * (rho η (U x))⁻¹) * (2 * ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫)) :=
    int_cc (by fun_prop) (cs_of_zero hc fun x h => by simp [image_eq_zero_of_notMem_tsupport h])
  have I4 : Integrable (kin i Ψ) := int_cc (continuous_kin i hΨ) (cs_kin i hc)
  have I5 : Integrable (fun x => ‖Ψ x‖ ^ 2) := int_cc (cP.norm.pow 2) (cs_normsq hc)
  have step1 : 2 * ∫ x, ‖Ψ x‖ ^ 2 / rho η (U x) ≤
      -∫ x, ∑ α, (U x α * (rho η (U x))⁻¹) * (2 * ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫) := by
    rw [← h1, ← integral_const_mul]
    refine integral_mono (I1.const_mul 2) I2 fun x => ?_
    have hp := rho_pos hη (U x)
    have hs := rho_sq (η := η) (U x)
    have : 2 / rho η (U x) ≤ 3 * (rho η (U x))⁻¹ + 2 * ‖U x‖ ^ 2 * (-(1/2) * (rho η (U x))⁻¹ ^ 3) := by
      have : ‖U x‖ ^ 2 ≤ rho η (U x) ^ 2 := by nlinarith [sq_nonneg η]
      have h3 : ‖U x‖ ^ 2 * (rho η (U x))⁻¹ ^ 3 ≤ (rho η (U x))⁻¹ := by
        calc ‖U x‖ ^ 2 * (rho η (U x))⁻¹ ^ 3 ≤ rho η (U x) ^ 2 * (rho η (U x))⁻¹ ^ 3 := by gcongr
          _ = _ := by field_simp
      rw [div_eq_mul_inv]; linarith
    calc 2 * (‖Ψ x‖ ^ 2 / rho η (U x)) = 2 / rho η (U x) * ‖Ψ x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have step2 : 0 ≤ (∫ x, kin i Ψ x) + a * (∫ x, ∑ α, (U x α * (rho η (U x))⁻¹) * (2 * ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫))
      + a ^ 2 * ∫ x, ‖Ψ x‖ ^ 2 := by
    rw [int3 I4 I3 I5]
    refine integral_nonneg fun x => ?_
    have hp := rho_pos hη (U x)
    have hs := rho_sq (η := η) (U x)
    have hsq : ∑ α, (U x α * (rho η (U x))⁻¹) ^ 2 ≤ 1 := by
      have : ‖U x‖ ^ 2 = ∑ α, (U x α) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
      simp_rw [mul_pow]
      rw [← Finset.sum_mul, ← this, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity), hs]
      nlinarith [sq_nonneg η]
    have hx : ∀ α, 0 ≤ ‖fderiv ℝ Ψ x (e i α)‖ ^ 2 + a * ((U x α * (rho η (U x))⁻¹) * (2 * ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫))
        + a ^ 2 * (U x α * (rho η (U x))⁻¹) ^ 2 * ‖Ψ x‖ ^ 2 := by
      intro α
      have := sq_nonneg ‖fderiv ℝ Ψ x (e i α) + (a * (U x α * (rho η (U x))⁻¹)) • Ψ x‖
      rw [norm_add_sq_real, norm_smul, inner_smul_right, real_inner_comm, mul_pow, Real.norm_eq_abs, sq_abs] at this
      nlinarith [this]
    have hsum := Finset.sum_nonneg fun α (_ : α ∈ Finset.univ) => hx α
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have : a ^ 2 * (∑ α, (U x α * (rho η (U x))⁻¹) ^ 2) * ‖Ψ x‖ ^ 2 ≤ a ^ 2 * 1 * ‖Ψ x‖ ^ 2 := by gcongr
    show 0 ≤ kin i Ψ x + a * _ + a ^ 2 * _
    unfold kin
    linarith
  nlinarith [mul_le_mul_of_nonneg_left step1 ha]

/-- Coulomb singularities are integrable, with the stability bound. -/
lemma stab (U : Pos N →L[ℝ] E3) (i : Fin N)
    (hU : ∀ α, U (e i α) = EuclideanSpace.single α 1)
    (Ψ : Pos N → ℂ) (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) :
    Integrable (fun x => ‖Ψ x‖ ^ 2 / ‖U x‖) ∧ ∀ a : ℝ, 0 ≤ a →
    2 * a * ∫ x, ‖Ψ x‖ ^ 2 / ‖U x‖ ≤ (∫ x, kin i Ψ x) + a ^ 2 * ∫ x, ‖Ψ x‖ ^ 2 := by
  set η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hη : ∀ n, 0 < η n := fun n => by positivity
  have hη0 : Filter.Tendsto η Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cP := hΨ.continuous
  have I1 : ∀ n, Integrable (fun x => ‖Ψ x‖ ^ 2 / rho (η n) (U x)) := fun n =>
    int_cc ((cP.norm.pow 2).div (contDiff_rho (hη n) U).continuous fun x => (rho_pos (hη n) _).ne')
      (cs_of_zero hc fun x h => by simp [image_eq_zero_of_notMem_tsupport h])
  have nn : ∀ x, 0 ≤ ‖Ψ x‖ ^ 2 / ‖U x‖ := fun x => by positivity
  have meas : Measurable (fun x => ‖Ψ x‖ ^ 2 / ‖U x‖) :=
    (cP.norm.pow 2).measurable.div U.continuous.norm.measurable
  have fatou : ∀ C : ℝ, (∀ n, ∫ x, ‖Ψ x‖ ^ 2 / rho (η n) (U x) ≤ C) →
      ∫⁻ x, ENNReal.ofReal (‖Ψ x‖ ^ 2 / ‖U x‖) ≤ ENNReal.ofReal C := by
    intro C hC
    calc ∫⁻ x, ENNReal.ofReal (‖Ψ x‖ ^ 2 / ‖U x‖)
        ≤ ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (‖Ψ x‖ ^ 2 / rho (η n) (U x))) Filter.atTop := by
          refine lintegral_mono fun x => ?_
          by_cases h0 : U x = 0
          · simp [h0]
          · have ht : Filter.Tendsto (fun n => rho (η n) (U x)) Filter.atTop (nhds ‖U x‖) := by
              have : Filter.Tendsto (fun n => √(‖U x‖ ^ 2 + (η n) ^ 2)) Filter.atTop
                  (nhds √(‖U x‖ ^ 2 + 0 ^ 2)) :=
                (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (hη0.pow 2))
              simpa [rho] using this
            have : Filter.Tendsto (fun n => ENNReal.ofReal (‖Ψ x‖ ^ 2 / rho (η n) (U x))) Filter.atTop
                (nhds (ENNReal.ofReal (‖Ψ x‖ ^ 2 / ‖U x‖))) :=
              (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div ht (by simpa using h0))
            exact this.liminf_eq.ge
      _ ≤ Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖Ψ x‖ ^ 2 / rho (η n) (U x))) Filter.atTop :=
          lintegral_liminf_le fun n => ((cP.norm.pow 2).measurable.div
            (contDiff_rho (hη n) U).continuous.measurable).ennreal_ofReal
      _ ≤ ENNReal.ofReal C := by
          refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨n, hn⟩ := hb.exists
          refine hn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (I1 n)
            (Filter.Eventually.of_forall fun x => div_nonneg (by positivity) (rho_pos (hη n) _).le)]
          exact ENNReal.ofReal_le_ofReal (hC n)
  have hint : Integrable (fun x => ‖Ψ x‖ ^ 2 / ‖U x‖) := by
    refine ⟨meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall nn)]
    refine (fatou (((∫ x, kin i Ψ x) + 1 ^ 2 * ∫ x, ‖Ψ x‖ ^ 2) / 2) fun n => ?_).trans_lt ENNReal.ofReal_lt_top
    have := stab_reg U i hU (hη n) (a := 1) (by norm_num) Ψ hΨ hc
    linarith
  refine ⟨hint, fun a ha => ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · simp; exact integral_nonneg fun x => kin_nonneg i Ψ x
  have hC : (0:ℝ) ≤ ((∫ x, kin i Ψ x) + a ^ 2 * ∫ x, ‖Ψ x‖ ^ 2) / (2 * a) := by
    have h1 : 0 ≤ ∫ x, kin i Ψ x := integral_nonneg fun x => kin_nonneg i Ψ x
    have h2 : 0 ≤ ∫ x, ‖Ψ x‖ ^ 2 := integral_nonneg fun x => by positivity
    positivity
  have h := fatou (((∫ x, kin i Ψ x) + a ^ 2 * ∫ x, ‖Ψ x‖ ^ 2) / (2 * a)) fun n => by
    rw [le_div_iff₀ (by positivity)]
    have := stab_reg U i hU (hη n) ha.le Ψ hΨ hc
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall nn),
    ENNReal.ofReal_le_ofReal_iff hC, le_div_iff₀ (by positivity)] at h
  linarith

end IonLieb
end

section
open MeasureTheory
open scoped RealInnerProductSpace
namespace IonLieb
variable {N : ℕ}

/-- the weight `φ = 1/(ε + 1/ρ)` : bounded, and `1/φ` is superharmonic -/
noncomputable def phi (ε η : ℝ) (u : E3) : ℝ := (ε + (rho η u)⁻¹)⁻¹

section
variable {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
include hε hη
lemma phi_pos (u : E3) : 0 < phi ε η u := by
  have := rho_pos hη u
  unfold phi; positivity
lemma phi_le (u : E3) : phi ε η u ≤ ε⁻¹ := by
  have := rho_pos hη u
  unfold phi; gcongr; linarith [inv_pos.2 this]
lemma phi_le_rho (u : E3) : phi ε η u ≤ rho η u := by
  have := rho_pos hη u
  unfold phi
  calc (ε + (rho η u)⁻¹)⁻¹ ≤ ((rho η u)⁻¹)⁻¹ := by gcongr; linarith
    _ = _ := inv_inv _

lemma hasFDerivAt_phi (U : Pos N →L[ℝ] E3) (x : Pos N) :
    HasFDerivAt (fun x => phi ε η (U x))
      ((phi ε η (U x) ^ 2 * (rho η (U x))⁻¹ ^ 3) • (innerSL ℝ (U x)).comp U) x := by
  have hp := rho_pos hη (U x)
  have h1 : HasFDerivAt (fun x => (rho η (U x))⁻¹) _ x :=
    (hasDerivAt_inv hp.ne').comp_hasFDerivAt x (hasFDerivAt_rho hη U x)
  have hne : ε + (rho η (U x))⁻¹ ≠ 0 := by positivity
  have h2 : HasFDerivAt (fun x => (ε + (rho η (U x))⁻¹)⁻¹) _ x :=
    (hasDerivAt_inv hne).comp_hasFDerivAt x (h1.const_add ε)
  refine HasFDerivAt.congr_fderiv (f := fun x => phi ε η (U x)) h2
    (ContinuousLinearMap.ext fun v => ?_)
  have := hp.ne'
  simp [phi]
  field_simp

lemma contDiff_phi (U : Pos N →L[ℝ] E3) : ContDiff ℝ 1 (fun x => phi ε η (U x)) := by
  unfold phi
  refine (contDiff_const.add ((contDiff_rho hη U).inv fun x => (rho_pos hη _).ne')).inv fun x => ?_
  have := rho_pos hη (U x)
  exact (add_pos hε (inv_pos.2 this)).ne'

lemma dphi (U : Pos N →L[ℝ] E3) (i : Fin N)
    (hU : ∀ α, U (e i α) = EuclideanSpace.single α 1) (x : Pos N) (α : Fin 3) :
    fderiv ℝ (fun x => phi ε η (U x)) x (e i α) =
      phi ε η (U x) ^ 2 * (rho η (U x))⁻¹ ^ 3 * U x α := by
  rw [(hasFDerivAt_phi hε hη U x).fderiv]
  simp [hU, EuclideanSpace.inner_single_right]

lemma sum_dphi_sq (U : Pos N →L[ℝ] E3) (i : Fin N)
    (hU : ∀ α, U (e i α) = EuclideanSpace.single α 1) (x : Pos N) :
    ∑ α, (fderiv ℝ (fun x => phi ε η (U x)) x (e i α)) ^ 2 ≤ 1 := by
  simp_rw [dphi hε hη U i hU, mul_pow, ← Finset.mul_sum]
  rw [← EuclideanSpace.real_norm_sq_eq]
  have hp := rho_pos hη (U x)
  have h1 := phi_le_rho hε hη (U x)
  have h0 := (phi_pos hε hη (U x)).le
  have h2 := le_rho (η := η) (U x)
  calc (phi ε η (U x) ^ 2) ^ 2 * ((rho η (U x))⁻¹ ^ 3) ^ 2 * ‖U x‖ ^ 2
      ≤ (rho η (U x) ^ 2) ^ 2 * ((rho η (U x))⁻¹ ^ 3) ^ 2 * rho η (U x) ^ 2 := by gcongr
    _ = 1 := by field_simp

/-- Lieb's kinetic inequality for the bounded weight. -/
lemma weight_nonneg (U : Pos N →L[ℝ] E3) (i : Fin N)
    (hU : ∀ α, U (e i α) = EuclideanSpace.single α 1)
    (Ψ : Pos N → ℂ) (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ) :
    0 ≤ ∫ x, (phi ε η (U x) * kin i Ψ x +
      ∑ α, fderiv ℝ (fun x => phi ε η (U x)) x (e i α) * ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫) := by
  have hρ := contDiff_rho hη U
  have hφ := contDiff_phi hε hη U
  have hne : ∀ x, rho η (U x) ≠ 0 := fun x => (rho_pos hη _).ne'
  set Θ : Pos N → ℂ := fun x => phi ε η (U x) • Ψ x with hΘ
  have hΘ1 : ContDiff ℝ 1 Θ := hφ.smul hΨ
  have hΘc : HasCompactSupport Θ := hc.smul_left (f := fun x => phi ε η (U x))
  have dΘ : ∀ x v, fderiv ℝ Θ x v = phi ε η (U x) • fderiv ℝ Ψ x v +
      (fderiv ℝ (fun x => phi ε η (U x)) x v) • Ψ x := by
    intro x v
    have h := ((hφ.differentiable (by norm_num) x).hasFDerivAt.smul
      (hΨ.differentiable (by norm_num) x).hasFDerivAt)
    have h' : HasFDerivAt Θ _ x := h
    rw [h'.fderiv]; simp
  have h1 := ibp_field U i hU (fun x => (rho η (U x))⁻¹ ^ 3)
    (fun x => -(3/2) * (rho η (U x))⁻¹ ^ 5) ((hρ.inv hne).pow 3) (by
      intro x v
      have h : HasFDerivAt (fun x => (rho η (U x))⁻¹) _ x :=
        (hasDerivAt_inv (hne x)).comp_hasFDerivAt x (hasFDerivAt_rho hη U x)
      have h' : HasFDerivAt (fun x => (rho η (U x))⁻¹ ^ 3) _ x := h.pow 3
      rw [h'.fderiv]
      have := hne x
      simp
      field_simp) Θ hΘ1 hΘc
  have h2 : 0 ≤ ∫ x, (3 * (rho η (U x))⁻¹ ^ 3 + 2 * ‖U x‖ ^ 2 * (-(3/2) * (rho η (U x))⁻¹ ^ 5)) * ‖Θ x‖ ^ 2 := by
    refine integral_nonneg fun x => mul_nonneg ?_ (by positivity)
    have hp := rho_pos hη (U x)
    have : ‖U x‖ ^ 2 ≤ rho η (U x) ^ 2 := by nlinarith [sq_nonneg η, rho_sq (η := η) (U x)]
    have h3 : ‖U x‖ ^ 2 * (rho η (U x))⁻¹ ^ 5 ≤ (rho η (U x))⁻¹ ^ 3 := by
      calc ‖U x‖ ^ 2 * (rho η (U x))⁻¹ ^ 5 ≤ rho η (U x) ^ 2 * (rho η (U x))⁻¹ ^ 5 := by gcongr
        _ = _ := by field_simp
    linarith
  rw [h1] at h2
  have cU : ∀ α, Continuous (fun x => U x α) := fun α =>
    ((EuclideanSpace.proj (𝕜 := ℝ) α).comp U).continuous
  have cRi : Continuous (fun x => (rho η (U x))⁻¹) := hρ.continuous.inv₀ hne
  have cI : ∀ α, Continuous (fun x => ⟪Θ x, fderiv ℝ Θ x (e i α)⟫) := fun α =>
    hΘ1.continuous.inner (continuous_dir hΘ1 _)
  have I3 : Integrable (fun x => ∑ α, (U x α * (rho η (U x))⁻¹ ^ 3) * (2 * ⟪Θ x, fderiv ℝ Θ x (e i α)⟫)) :=
    int_cc (by fun_prop) (cs_of_zero hΘc fun x h => by simp [image_eq_zero_of_notMem_tsupport h])
  have key : ∀ x, phi ε η (U x) * kin i Ψ x +
      ∑ α, fderiv ℝ (fun x => phi ε η (U x)) x (e i α) * ⟪Ψ x, fderiv ℝ Ψ x (e i α)⟫ =
      (phi ε η (U x))⁻¹ * kin i Θ x +
      (-(1/2)) * ∑ α, (U x α * (rho η (U x))⁻¹ ^ 3) * (2 * ⟪Θ x, fderiv ℝ Θ x (e i α)⟫) := by
    intro x
    have hp := (phi_pos hε hη (U x)).ne'
    unfold kin
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hd := dphi hε hη U i hU x α
    have hd' : U x α * (rho η (U x))⁻¹ ^ 3 =
        fderiv ℝ (fun x => phi ε η (U x)) x (e i α) / phi ε η (U x) ^ 2 := by
      rw [hd]; field_simp
    rw [hd', dΘ]
    generalize fderiv ℝ (fun x => phi ε η (U x)) x (e i α) = d
    simp only [hΘ]
    generalize fderiv ℝ Ψ x (e i α) = p
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm p (Ψ x), mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]
    field_simp
    ring
  have cφi : Continuous (fun x => (phi ε η (U x))⁻¹) :=
    hφ.continuous.inv₀ fun x => (phi_pos hε hη _).ne'
  have I4 : Integrable (fun x => (phi ε η (U x))⁻¹ * kin i Θ x) :=
    int_cc (cφi.mul (continuous_kin i hΘ1)) (cs_kin i hΘc).mul_left
  simp_rw [key]
  rw [integral_add I4 (I3.const_mul _), integral_const_mul]
  have : 0 ≤ ∫ x, (phi ε η (U x))⁻¹ * kin i Θ x := integral_nonneg fun x =>
    mul_nonneg (inv_nonneg.2 (phi_pos hε hη _).le) (kin_nonneg _ _ _)
  linarith
end
end IonLieb
end

section
open MeasureTheory
open scoped RealInnerProductSpace
namespace IonLieb
variable {N : ℕ}

noncomputable def Up (i : Fin N) : Pos N →L[ℝ] E3 := ContinuousLinearMap.proj i
lemma Up_apply (i : Fin N) (x : Pos N) : Up i x = x i := rfl
lemma Up_e (i : Fin N) (α : Fin 3) : Up i (e i α) = EuclideanSpace.single α 1 := by
  simp [Up_apply]
noncomputable def Ud (i j : Fin N) : Pos N →L[ℝ] E3 := Up i - Up j
lemma Ud_apply (i j : Fin N) (x : Pos N) : Ud i j x = x i - x j := rfl
lemma Ud_e {i j : Fin N} (h : i ≠ j) (α : Fin 3) : Ud i j (e i α) = EuclideanSpace.single α 1 := by
  simp [Ud_apply, h.symm]

/-- the total potential -/
noncomputable def pot (Z : ℝ) (x : Pos N) : ℝ :=
  ∑ i, -Z / ‖x i‖ + ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0

/-- the energy density -/
noncomputable def ed (Z : ℝ) (f : Pos N → ℂ) (x : Pos N) : ℝ :=
  gradSq f x / 2 + pot Z x * ‖f x‖ ^ 2

/-- the smoothness and symmetry requirements, without normalisation -/
structure Good (ψ : Spin N → Pos N → ℂ) : Prop where
  sm : ∀ s, ContDiff ℝ 1 (ψ s)
  cs : ∀ s, HasCompactSupport (ψ s)
  anti : ∀ (π : Equiv.Perm (Fin N)) (s : Spin N) (x : Pos N),
    ψ (s ∘ π) (x ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ψ s x

noncomputable def mass (ψ : Spin N → Pos N → ℂ) : ℝ := ∑ s, ∫ x, ‖ψ s x‖ ^ 2
noncomputable def en (Z : ℝ) (ψ : Spin N → Pos N → ℂ) : ℝ := ∑ s, ∫ x, ed Z (ψ s) x
noncomputable abbrev E (N : ℕ) (Z : ℝ) : ℝ := groundEnergy N fun y => -Z / ‖y‖

lemma energyForm_eq (Z : ℝ) (ψ : Spin N → Pos N → ℂ) :
    energyForm (fun y => -Z / ‖y‖) ψ = en Z ψ := by
  unfold energyForm en ed pot
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1; ext x
  rw [add_mul, Finset.sum_mul, Finset.sum_mul, add_assoc]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul, one_div_mul_eq_div]

lemma isTrial_iff (ψ : Spin N → Pos N → ℂ) : IsTrialState ψ ↔ Good ψ ∧ mass ψ = 1 :=
  ⟨fun h => ⟨⟨fun s => (h.1 s).1, fun s => (h.1 s).2, h.2.1⟩, h.2.2⟩,
   fun h => ⟨fun s => ⟨h.1.sm s, h.1.cs s⟩, h.1.anti, h.2⟩⟩

section single
variable {f : Pos N → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
include hf hc
lemma int_nuc (i : Fin N) : Integrable (fun x => ‖f x‖ ^ 2 / ‖x i‖) :=
  (stab (Up i) i (Up_e i) f hf hc).1
lemma int_rep {i j : Fin N} (h : i ≠ j) : Integrable (fun x => ‖f x‖ ^ 2 / dist (x i) (x j)) := by
  simpa only [Ud_apply, ← dist_eq_norm] using (stab (Ud i j) i (Ud_e h) f hf hc).1
lemma int_sq : Integrable (fun x => ‖f x‖ ^ 2) := int_cc (hf.continuous.norm.pow 2) (cs_normsq hc)
lemma int_kin (i : Fin N) : Integrable (kin i f) := int_cc (continuous_kin i hf) (cs_kin i hc)
lemma int_grad : Integrable (gradSq f) := by
  have : gradSq f = fun x => ∑ i, kin i f x := rfl
  rw [this]; exact integrable_finsetSum _ fun i _ => int_kin hf hc i
lemma int_repsum : Integrable (fun x => ∑ i, ∑ j, if i < j then ‖f x‖ ^ 2 / dist (x i) (x j) else 0) := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  by_cases h : i < j
  · simpa [h] using int_rep hf hc h.ne
  · simp [h]
lemma int_pot (Z : ℝ) : Integrable (fun x => pot Z x * ‖f x‖ ^ 2) := by
  have h1 : Integrable (fun x => ∑ i, -Z * (‖f x‖ ^ 2 / ‖x i‖)) :=
    integrable_finsetSum _ fun i _ => (int_nuc hf hc i).const_mul _
  refine (h1.add (int_repsum hf hc)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [pot, Pi.add_apply]
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul, one_div_mul_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring
lemma int_ed (Z : ℝ) : Integrable (ed Z f) := ((int_grad hf hc).div_const 2).add (int_pot hf hc Z)

lemma ed_lower {Z : ℝ} (hZ : 0 ≤ Z) :
    Z * (∑ i, ∫ x, ‖f x‖ ^ 2 / ‖x i‖) - 2 * N * Z ^ 2 * ∫ x, ‖f x‖ ^ 2 ≤ ∫ x, ed Z f x := by
  have h1 : ∫ x, ((∑ i, kin i f x) / 2 + ∑ i, -Z * (‖f x‖ ^ 2 / ‖x i‖)) ≤ ∫ x, ed Z f x := by
    refine integral_mono (((int_grad hf hc).div_const 2).add
      (integrable_finsetSum _ fun i _ => (int_nuc hf hc i).const_mul _)) (int_ed hf hc Z) fun x => ?_
    simp only [ed, pot, gradSq_eq]
    rw [add_mul, Finset.sum_mul]
    have : 0 ≤ (∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) * ‖f x‖ ^ 2 := by
      refine mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_) (by positivity)
      split_ifs <;> positivity
    have h2 : ∑ i, -Z * (‖f x‖ ^ 2 / ‖x i‖) = ∑ i, -Z / ‖x i‖ * ‖f x‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  refine le_trans ?_ h1
  have e1 : ∫ x, ((∑ i, kin i f x) / 2 + ∑ i, -Z * (‖f x‖ ^ 2 / ‖x i‖)) =
      ∑ i, ((∫ x, kin i f x) / 2 - Z * ∫ x, ‖f x‖ ^ 2 / ‖x i‖) := by
    have i1 : Integrable (fun x => (∑ i, kin i f x) / 2) := (int_grad hf hc).div_const 2
    have i2 : Integrable (fun x => ∑ i, -Z * (‖f x‖ ^ 2 / ‖x i‖)) :=
      integrable_finsetSum _ fun i _ => (int_nuc hf hc i).const_mul _
    rw [integral_add i1 i2, integral_div, integral_finsetSum _ (fun i _ => int_kin hf hc i),
      integral_finsetSum _ (fun i _ => (int_nuc hf hc i).const_mul _), Finset.sum_sub_distrib,
      Finset.sum_div]
    simp_rw [integral_const_mul]
    simp [Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [e1, Finset.mul_sum]
  have h3 : ∀ i ∈ Finset.univ, Z * (∫ x, ‖f x‖ ^ 2 / ‖x i‖) - 2 * Z ^ 2 * (∫ x, ‖f x‖ ^ 2) ≤
      (∫ x, kin i f x) / 2 - Z * ∫ x, ‖f x‖ ^ 2 / ‖x i‖ := by
    intro i _
    have := (stab (Up i) i (Up_e i) f hf hc).2 (2 * Z) (by positivity)
    simp only [Up_apply] at this
    nlinarith
  have := Finset.sum_le_sum h3
  rw [Finset.sum_sub_distrib] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith
end single

lemma en_lower {Z : ℝ} (hZ : 0 ≤ Z) {ψ : Spin N → Pos N → ℂ} (h : Good ψ) :
    Z * (∑ s, ∑ i, ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖) - 2 * N * Z ^ 2 * mass ψ ≤ en Z ψ := by
  unfold mass en
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun s _ => ed_lower (h.sm s) (h.cs s) hZ

lemma bdd {Z : ℝ} (hZ : 0 ≤ Z) :
    BddBelow {r : ℝ | ∃ ψ : Spin N → Pos N → ℂ, IsTrialState ψ ∧ energyForm (fun y => -Z / ‖y‖) ψ = r} := by
  refine ⟨-(2 * N * Z ^ 2), ?_⟩
  rintro r ⟨ψ, hψ, rfl⟩
  rw [energyForm_eq]
  obtain ⟨h, hm⟩ := (isTrial_iff ψ).1 hψ
  have := en_lower hZ h
  rw [hm] at this
  have h2 : 0 ≤ Z * (∑ s, ∑ i, ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖) :=
    mul_nonneg hZ (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ =>
      integral_nonneg fun x => by positivity)
  linarith

lemma mass_nonneg (ψ : Spin N → Pos N → ℂ) : 0 ≤ mass ψ :=
  Finset.sum_nonneg fun s _ => integral_nonneg fun x => by positivity

lemma ed_smul (Z c : ℝ) (f : Pos N → ℂ) (x : Pos N) :
    ed Z (fun x => (c : ℂ) * f x) x = c ^ 2 * ed Z f x := by
  have : ∀ v, fderiv ℝ (fun x => (c : ℂ) * f x) x v = (c : ℂ) * fderiv ℝ f x v := by
    intro v
    have h2 : (fun x => (c : ℂ) * f x) = (c : ℂ) • f := by ext; simp
    rw [h2, fderiv_const_smul_field]; simp
  simp only [ed, gradSq, this, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum]
  ring

lemma good_smul {ψ : Spin N → Pos N → ℂ} (h : Good ψ) (c : ℝ) :
    Good (fun s x => (c : ℂ) * ψ s x) :=
  ⟨fun s => contDiff_const.mul (h.sm s), fun s => (h.cs s).mul_left,
   fun π s x => by simp only [h.anti]; ring⟩

/-- the variational principle, unnormalised -/
lemma variational {Z : ℝ} (hZ : 0 ≤ Z) {ψ : Spin N → Pos N → ℂ} (h : Good ψ) :
    E N Z * mass ψ ≤ en Z ψ := by
  rcases (mass_nonneg ψ).eq_or_lt with h0 | h0
  · have := en_lower hZ h
    rw [← h0] at this ⊢
    have h2 : 0 ≤ Z * (∑ s, ∑ i, ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖) :=
      mul_nonneg hZ (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ =>
        integral_nonneg fun x => by positivity)
    linarith
  · set c : ℝ := (√(mass ψ))⁻¹
    have hc : c ^ 2 * mass ψ = 1 := by
      rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
    have hg := good_smul h c
    have m1 : mass (fun s x => (c : ℂ) * ψ s x) = 1 := by
      rw [← hc]; unfold mass
      simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, integral_const_mul,
        Finset.mul_sum]
    have m2 : en Z (fun s x => (c : ℂ) * ψ s x) = c ^ 2 * en Z ψ := by
      unfold en
      simp only [ed_smul, integral_const_mul, Finset.mul_sum]
    have h3 : E N Z ≤ c ^ 2 * en Z ψ := by
      refine csInf_le (bdd hZ) ⟨_, (isTrial_iff _).2 ⟨hg, m1⟩, ?_⟩
      rw [energyForm_eq, m2]
    calc E N Z * mass ψ ≤ c ^ 2 * en Z ψ * mass ψ := by gcongr
      _ = (c ^ 2 * mass ψ) * en Z ψ := by ring
      _ = _ := by rw [hc, one_mul]

end IonLieb
end

section
open MeasureTheory
namespace IonLieb
/-! ### our normalised form of the energy equals the one of the statement -/
lemma form_eq {N : ℕ} (Z : ℕ) {ψ : Spin N → Pos N → ℂ} (h : Good ψ) :
    OMA.S_atoms_bind_at_most_one_extra_electron.kinetic ψ + OMA.S_atoms_bind_at_most_one_extra_electron.potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ = en Z ψ := by
  unfold OMA.S_atoms_bind_at_most_one_extra_electron.kinetic OMA.S_atoms_bind_at_most_one_extra_electron.potential en
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have i1 : Integrable (fun x => (1/2 : ℝ) * gradSq (ψ s) x) := (int_grad (h.sm s) (h.cs s)).const_mul _
  have c : ∀ x : Pos N, OMA.S_atoms_bind_at_most_one_extra_electron.coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x = pot Z x := by
    intro x
    unfold OMA.S_atoms_bind_at_most_one_extra_electron.coulomb pot
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_one, dist_zero_right, neg_div]
  have i2 : Integrable (fun x => OMA.S_atoms_bind_at_most_one_extra_electron.coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) := by
    simp_rw [c]; exact int_pot (h.sm s) (h.cs s) Z
  refine (integral_add i1 i2).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  simp only [c, ed]; ring
lemma adm_iff {N : ℕ} (ψ : Spin N → Pos N → ℂ) : OMA.S_atoms_bind_at_most_one_extra_electron.Admissible ψ ↔ Good ψ :=
  ⟨fun h => ⟨fun s => (h.1 s).1, fun s => (h.1 s).2, h.2⟩, fun h => ⟨fun s => ⟨h.sm s, h.cs s⟩, h.anti⟩⟩
theorem bridge (N Z : ℕ) : OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy N Z = E N (Z : ℝ) := by
  unfold OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy OMA.S_atoms_bind_at_most_one_extra_electron.groundEnergy E groundEnergy
  congr 1
  ext r
  constructor
  · rintro ⟨ψ, h, h0, rfl⟩
    have g := (adm_iff ψ).1 h
    have hm : 0 < mass ψ := lt_of_le_of_ne (mass_nonneg ψ) (Ne.symm h0)
    set c : ℝ := (√(mass ψ))⁻¹
    have hc : c ^ 2 = (mass ψ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hm.le]
    refine ⟨fun s x => (c : ℂ) * ψ s x, (isTrial_iff _).2 ⟨good_smul g c, ?_⟩, ?_⟩
    · have : mass (fun s x => (c : ℂ) * ψ s x) = c ^ 2 * mass ψ := by
        unfold mass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [this, hc, inv_mul_cancel₀ hm.ne']
    · rw [energyForm_eq, form_eq Z g]
      have : en Z (fun s x => (c : ℂ) * ψ s x) = c ^ 2 * en Z ψ := by
        unfold en
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => ed_smul (Z : ℝ) c (ψ s) x)
      rw [this, hc]
      show _ = en Z ψ / mass ψ
      rw [div_eq_inv_mul]
  · rintro ⟨ψ, h, rfl⟩
    obtain ⟨g, m⟩ := (isTrial_iff ψ).1 h
    have m' : OMA.S_atoms_bind_at_most_one_extra_electron.normSq ψ = 1 := m
    refine ⟨ψ, (adm_iff ψ).2 g, by rw [m']; exact one_ne_zero, ?_⟩
    rw [form_eq Z g, m', div_one, energyForm_eq]
end IonLieb
end

section
open MeasureTheory
open scoped RealInnerProductSpace
namespace IonLieb
variable {n : ℕ}

lemma bdd_mul' {N : ℕ} {b g : Pos N → ℝ} (hg : Integrable g) (hb : Continuous b) {C : ℝ}
    (hC : ∀ x, |b x| ≤ C) : Integrable (fun x => b x * g x) :=
  hg.bdd_mul hb.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-- insertion of the `i`-th electron -/
abbrev ins (i : Fin (n+1)) (y : E3) (x : Pos n) : Pos (n+1) := i.insertNth (α := fun _ => E3) y x
abbrev insS (i : Fin (n+1)) (a : Fin 2) (s : Spin n) : Spin (n+1) := i.insertNth (α := fun _ => Fin 2) a s

noncomputable def insL (i : Fin (n+1)) : Pos n →L[ℝ] Pos (n+1) :=
  ContinuousLinearMap.pi (i.insertNth (α := fun _ => Pos n →L[ℝ] E3) 0 fun k => ContinuousLinearMap.proj k)

lemma insL_self (i : Fin (n+1)) (x : Pos n) : insL i x i = 0 := by simp [insL]
lemma insL_succ (i : Fin (n+1)) (x : Pos n) (k : Fin n) : insL i x (i.succAbove k) = x k := by simp [insL]

lemma ins_eq (i : Fin (n+1)) (y : E3) (x : Pos n) : ins i y x = ins i y 0 + insL i x := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp [ins, insL_self]
  · simp [ins, insL_succ]

lemma insL_e (i : Fin (n+1)) (k : Fin n) (α : Fin 3) : insL i (e k α) = e (i.succAbove k) α := by
  funext j
  refine Fin.succAboveCases i ?_ (fun l => ?_) j
  · rw [insL_self]; simp [e, Pi.single_apply, (Fin.succAbove_ne i k).symm]
  · rw [insL_succ]
    by_cases h : l = k
    · subst h; simp [e]
    · simp [e, Pi.single_apply, h]

lemma continuous_ins (i : Fin (n+1)) (y : E3) : Continuous (ins i y) := by
  have : ins i y = fun x => ins i y 0 + insL i x := funext fun x => ins_eq i y x
  rw [this]; fun_prop

lemma closedEmb_ins (i : Fin (n+1)) (y : E3) : Topology.IsClosedEmbedding (ins i y) := by
  refine Function.LeftInverse.isClosedEmbedding (f := fun x : Pos (n+1) => fun k => x (i.succAbove k))
    (fun x => ?_) (by fun_prop) (continuous_ins i y)
  funext k; simp [ins]

lemma fderiv_ins {f : Pos (n+1) → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin (n+1)) (y : E3) (x : Pos n)
    (v : Pos n) : fderiv ℝ (fun x => f (ins i y x)) x v = fderiv ℝ f (ins i y x) (insL i v) := by
  have h1 : HasFDerivAt (ins i y) (insL i) x := by
    have : ins i y = fun x => ins i y 0 + insL i x := funext fun x => ins_eq i y x
    rw [this]; exact (insL i).hasFDerivAt.const_add _
  have h2 := (hf.differentiable (by norm_num) (ins i y x)).hasFDerivAt.comp x h1
  have h3 : HasFDerivAt (fun x => f (ins i y x)) _ x := h2
  rw [h3.fderiv]; rfl

lemma contDiff_ins {f : Pos (n+1) → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin (n+1)) (y : E3) :
    ContDiff ℝ 1 (fun x => f (ins i y x)) := by
  have : ins i y = fun x => ins i y 0 + insL i x := funext fun x => ins_eq i y x
  exact hf.comp (by rw [this]; exact contDiff_const.add (insL i).contDiff)

/-- lift a permutation of the other electrons -/
def lift (i : Fin (n+1)) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  ((finSuccEquiv' i).trans (Equiv.optionCongr π)).trans (finSuccEquiv' i).symm

lemma lift_sign (i : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (lift i π) = Equiv.Perm.sign π := by
  rw [lift, Equiv.Perm.sign_trans_trans_symm, Equiv.optionCongr_sign]
lemma lift_self (i : Fin (n+1)) (π : Equiv.Perm (Fin n)) : lift i π i = i := by
  simp [lift]
lemma lift_succ (i : Fin (n+1)) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    lift i π (i.succAbove k) = i.succAbove (π k) := by
  simp [lift]

lemma insertNth_lift {A : Type*} (i : Fin (n+1)) (π : Equiv.Perm (Fin n)) (a : A) (s : Fin n → A) :
    (i.insertNth (α := fun _ => A) a s) ∘ lift i π = i.insertNth (α := fun _ => A) a (s ∘ π) := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp [lift_self]
  · simp [lift_succ]

lemma good_slice {ψ : Spin (n+1) → Pos (n+1) → ℂ} (h : Good ψ) (i : Fin (n+1)) (a : Fin 2) (y : E3) :
    Good (fun s x => ψ (insS i a s) (ins i y x)) := by
  refine ⟨fun s => contDiff_ins (h.sm _) i y, fun s =>
    (h.cs _).comp_isClosedEmbedding (closedEmb_ins i y), fun π s x => ?_⟩
  have := h.anti (lift i π) (insS i a s) (ins i y x)
  rw [lift_sign] at this
  rw [← this]
  simp only [insS, ins, insertNth_lift]

lemma fubini {F : Pos (n+1) → ℝ} (hF : Integrable F) (i : Fin (n+1)) :
    (∫ x, F x) = ∫ y, ∫ x, F (ins i y x) ∧ Integrable (fun y => ∫ x, F (ins i y x)) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) i).symm
  have hi : Integrable (fun p : E3 × Pos n => F (ins i p.1 p.2)) (volume.prod volume) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  refine ⟨?_, hi.integral_prod_left⟩
  have h1 := mp.integral_comp' F
  rw [← h1]
  exact integral_prod (μ := (volume : Measure E3)) (ν := (volume : Measure (Pos n))) _ hi

lemma sum_spin (F : Spin (n+1) → ℝ) (i : Fin (n+1)) :
    ∑ s, F s = ∑ a : Fin 2, ∑ s : Spin n, F (insS i a s) := by
  rw [← (Fin.insertNthEquiv (fun _ => Fin 2) i).sum_comp, Fintype.sum_prod_type]
  rfl

/-- energy density of all electrons but the `i`-th -/
noncomputable def edr (Z : ℝ) (i : Fin (n+1)) (f : Pos (n+1) → ℂ) (x : Pos (n+1)) : ℝ :=
  (∑ k, kin (i.succAbove k) f x) / 2 + pot Z (fun k => x (i.succAbove k)) * ‖f x‖ ^ 2

lemma edr_ins (Z : ℝ) (i : Fin (n+1)) {f : Pos (n+1) → ℂ} (hf : ContDiff ℝ 1 f) (y : E3) (x : Pos n) :
    edr Z i f (ins i y x) = ed Z (fun x => f (ins i y x)) x := by
  simp only [edr, ed, gradSq_eq, kin, fderiv_ins hf, insL_e]
  simp [ins]

lemma int_edr (Z : ℝ) (i : Fin (n+1)) {f : Pos (n+1) → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : Integrable (edr Z i f) := by
  refine Integrable.add ((integrable_finsetSum _ fun k _ => int_kin hf hc _).div_const 2) ?_
  have h1 : Integrable (fun x : Pos (n+1) => ∑ k, -Z * (‖f x‖ ^ 2 / ‖x (i.succAbove k)‖)) :=
    integrable_finsetSum _ fun k _ => (int_nuc hf hc _).const_mul _
  have h2 : Integrable (fun x : Pos (n+1) => ∑ k, ∑ l, if k < l then
      ‖f x‖ ^ 2 / dist (x (i.succAbove k)) (x (i.succAbove l)) else 0) := by
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
    by_cases h : k < l
    · simpa [h] using int_rep hf hc (fun h' => h.ne (Fin.succAbove_right_injective h'))
    · simp [h]
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [pot, Pi.add_apply]
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul, one_div_mul_eq_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- removing the `i`-th electron, with a weight depending on its position -/
lemma slice_bound {Z : ℝ} (hZ : 0 ≤ Z) {ψ : Spin (n+1) → Pos (n+1) → ℂ} (h : Good ψ) (i : Fin (n+1))
    (φ : E3 → ℝ) (hφ : Continuous φ) (h0 : ∀ y, 0 ≤ φ y) {C : ℝ} (hC : ∀ y, φ y ≤ C) :
    E n Z * ∑ s, ∫ x, φ (x i) * ‖ψ s x‖ ^ 2 ≤ ∑ s, ∫ x, φ (x i) * edr Z i (ψ s) x := by
  have hb : ∀ x : Pos (n+1), |φ (x i)| ≤ C := fun x => by rw [abs_of_nonneg (h0 _)]; exact hC _
  have hcφ : Continuous (fun x : Pos (n+1) => φ (x i)) := hφ.comp (continuous_apply i)
  have I1 : ∀ s, Integrable (fun x : Pos (n+1) => φ (x i) * ‖ψ s x‖ ^ 2) := fun s =>
    bdd_mul' (int_sq (h.sm s) (h.cs s)) hcφ hb
  have I2 : ∀ s, Integrable (fun x : Pos (n+1) => φ (x i) * edr Z i (ψ s) x) := fun s =>
    bdd_mul' (int_edr Z i (h.sm s) (h.cs s)) hcφ hb
  rw [sum_spin _ i, sum_spin _ i, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have e1 : ∑ s, ∫ x, φ (x i) * ‖ψ (insS i a s) x‖ ^ 2 =
      ∫ y, φ y * mass (fun s x => ψ (insS i a s) (ins i y x)) := by
    simp only [(fubini (I1 _) i).1]
    rw [← integral_finsetSum _ fun s _ => (fubini (I1 _) i).2]
    simp [mass, Finset.mul_sum, integral_const_mul]
  have e2 : ∑ s, ∫ x, φ (x i) * edr Z i (ψ (insS i a s)) x =
      ∫ y, φ y * en Z (fun s x => ψ (insS i a s) (ins i y x)) := by
    simp only [(fubini (I2 _) i).1]
    rw [← integral_finsetSum _ fun s _ => (fubini (I2 _) i).2]
    simp only [edr_ins Z i (h.sm _), en, Finset.mul_sum, ← integral_const_mul]
    simp
  have j1 : Integrable (fun y => φ y * mass (fun s x => ψ (insS i a s) (ins i y x))) := by
    have := integrable_finsetSum Finset.univ fun s _ => (fubini (I1 (insS i a s)) i).2
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [mass, Finset.mul_sum, integral_const_mul]
  have j2 : Integrable (fun y => φ y * en Z (fun s x => ψ (insS i a s) (ins i y x))) := by
    have := integrable_finsetSum Finset.univ fun s _ => (fubini (I2 (insS i a s)) i).2
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [edr_ins Z i (h.sm _), en, Finset.mul_sum, ← integral_const_mul]
    simp
  rw [e1, e2, ← integral_const_mul]
  refine integral_mono (j1.const_mul _) j2 fun y => ?_
  have := mul_le_mul_of_nonneg_left (variational hZ (good_slice h i a y)) (h0 y)
  simp only
  linarith

/-- the interaction of electron `i` with everything else -/
noncomputable def ri (Z : ℝ) (i : Fin (n+1)) (x : Pos (n+1)) : ℝ :=
  -Z / ‖x i‖ + ∑ j, 1 / dist (x i) (x j)

lemma pot_split (Z : ℝ) (i : Fin (n+1)) (x : Pos (n+1)) :
    pot Z x = pot Z (fun k => x (i.succAbove k)) + ri Z i x := by
  unfold pot ri
  rw [Fin.sum_univ_succAbove (fun j => -Z / ‖x j‖) i, Fin.sum_univ_succAbove _ i,
    Fin.sum_univ_succAbove (fun j => 1 / dist (x i) (x j)) i, Fin.sum_univ_succAbove _ i]
  simp_rw [Fin.sum_univ_succAbove _ i]
  simp only [lt_self_iff_false, if_false, zero_add, dist_self, div_zero,
    (Fin.strictMono_succAbove i).lt_iff_lt, Finset.sum_add_distrib]
  have : ∀ k, 1 / dist (x i) (x (i.succAbove k)) =
      (if i < i.succAbove k then 1 / dist (x i) (x (i.succAbove k)) else 0) +
      (if i.succAbove k < i then 1 / dist (x (i.succAbove k)) (x i) else 0) := by
    intro k
    rcases lt_or_gt_of_ne (Fin.succAbove_ne i k) with h | h
    · simp [h, h.not_gt, dist_comm]
    · simp [h, h.not_gt]
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib]
  ring

lemma ed_split (Z : ℝ) (i : Fin (n+1)) (f : Pos (n+1) → ℂ) (x : Pos (n+1)) :
    ed Z f x = edr Z i f x + kin i f x / 2 + ri Z i x * ‖f x‖ ^ 2 := by
  unfold ed edr
  rw [pot_split Z i, gradSq_eq, Fin.sum_univ_succAbove _ i]
  ring

lemma int_ri (Z : ℝ) (i : Fin (n+1)) {f : Pos (n+1) → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) : Integrable (fun x => ri Z i x * ‖f x‖ ^ 2) := by
  have := ((int_ed hf hc Z).sub (int_edr Z i hf hc)).sub ((int_kin hf hc i).div_const 2)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  rw [ed_split Z i]; ring

end IonLieb
end

section
open MeasureTheory
open scoped RealInnerProductSpace
namespace IonLieb
variable {N : ℕ}

noncomputable def dd (ε η : ℝ) (i : Fin N) (f : Pos N → ℂ) (x : Pos N) : ℝ :=
  ∑ α, fderiv ℝ (fun x => phi ε η (Up i x)) x (e i α) * ⟪f x, fderiv ℝ f x (e i α)⟫

section
variable {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
include hε hη

lemma dphi_other {i j : Fin N} (h : j ≠ i) (x : Pos N) (α : Fin 3) :
    fderiv ℝ (fun x => phi ε η (Up j x)) x (e i α) = 0 := by
  rw [(hasFDerivAt_phi hε hη (Up j) x).fderiv]
  simp [Up_apply, h]

/-- the multiplier `√(1 - t ∑ φ(x_i))` -/
noncomputable def GG (ε η t : ℝ) (x : Pos N) : ℝ := 1 - t * ∑ i, phi ε η (Up i x)

omit hε hη in
lemma var_alg {G t d : ℝ} (hG : 1/2 ≤ G) (p v : ℂ) :
    ‖√G • p + ((-t * d) / (2 * √G)) • v‖ ^ 2 ≤
      G * ‖p‖ ^ 2 - t * (d * ⟪v, p⟫) + t ^ 2 / 2 * d ^ 2 * ‖v‖ ^ 2 := by
  have hG0 : 0 < G := by linarith
  have hs : 0 < √G := Real.sqrt_pos.2 hG0
  have hs2 : √G ^ 2 = G := Real.sq_sqrt hG0.le
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hs2, real_inner_comm v p]
  simp only [conj_trivial]
  have h1 : 2 * (√G * (-t * d / (2 * √G) * ⟪v, p⟫)) = - t * (d * ⟪v, p⟫) := by field_simp
  have h2 : (-t * d / (2 * √G)) ^ 2 ≤ t ^ 2 / 2 * d ^ 2 := by
    rw [div_pow, mul_pow 2, hs2, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg d)]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v‖)
  linarith

lemma GG_ge {t : ℝ} (ht : 0 ≤ t) (htN : t * (N * ε⁻¹) ≤ 1/2) (x : Pos N) : 1/2 ≤ GG ε η t x := by
  have : ∑ i, phi ε η (Up i x) ≤ N * ε⁻¹ := by
    calc _ ≤ ∑ _i : Fin N, ε⁻¹ := Finset.sum_le_sum fun i _ => phi_le hε hη _
      _ = _ := by simp
  have := mul_le_mul_of_nonneg_left this ht
  unfold GG; linarith

lemma contDiff_GG (t : ℝ) : ContDiff ℝ 1 (GG (N := N) ε η t) := by
  unfold GG
  exact contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun i _ => contDiff_phi hε hη (Up i)))

lemma fderiv_GG (t : ℝ) (x : Pos N) (i : Fin N) (α : Fin 3) :
    fderiv ℝ (GG ε η t) x (e i α) = -t * fderiv ℝ (fun x => phi ε η (Up i x)) x (e i α) := by
  have hd : ∀ j, HasFDerivAt (fun x : Pos N => phi ε η (Up j x)) (fderiv ℝ (fun x => phi ε η (Up j x)) x) x :=
    fun j => ((contDiff_phi hε hη (Up j)).differentiable (by norm_num) x).hasFDerivAt
  have h : HasFDerivAt (GG ε η t) _ x :=
    ((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hd j).const_mul t).const_sub 1
  rw [h.fderiv]
  simp only [neg_apply, smul_apply, sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => dphi_other hε hη hj x α) (by simp)]
  ring

lemma var_pointwise (Z : ℝ) {t : ℝ} (ht : 0 ≤ t) (htN : t * (N * ε⁻¹) ≤ 1/2)
    {f : Pos N → ℂ} (hf : ContDiff ℝ 1 f) (x : Pos N) :
    ed Z (fun x => √(GG ε η t x) • f x) x ≤
      ed Z f x - t * ∑ i, (phi ε η (x i) * ed Z f x + dd ε η i f x / 2) + t ^ 2 * N / 4 * ‖f x‖ ^ 2 := by
  have hG := GG_ge hε hη ht htN x
  have hG0 : 0 < GG ε η t x := by linarith
  have hGd := ((contDiff_GG (N := N) hε hη t).differentiable (by norm_num) x).hasFDerivAt
  have hD : ∀ i α, fderiv ℝ (fun x => √(GG ε η t x) • f x) x (e i α) =
      √(GG ε η t x) • fderiv ℝ f x (e i α) +
        ((-t * fderiv ℝ (fun x => phi ε η (Up i x)) x (e i α)) / (2 * √(GG ε η t x))) • f x := by
    intro i α
    have h : HasFDerivAt (fun x => √(GG ε η t x) • f x) _ x :=
      (hGd.sqrt hG0.ne').smul (hf.differentiable (by norm_num) x).hasFDerivAt
    rw [h.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, fderiv_GG hε hη, smul_eq_mul]
    congr 2
    field_simp
  have hk : ∀ i, kin i (fun x => √(GG ε η t x) • f x) x ≤
      GG ε η t x * kin i f x - t * dd ε η i f x + t ^ 2 / 2 * ‖f x‖ ^ 2 := by
    intro i
    unfold kin dd
    calc _ ≤ ∑ α, (GG ε η t x * ‖fderiv ℝ f x (e i α)‖ ^ 2
          - t * (fderiv ℝ (fun x => phi ε η (Up i x)) x (e i α) * ⟪f x, fderiv ℝ f x (e i α)⟫)
          + t ^ 2 / 2 * (fderiv ℝ (fun x => phi ε η (Up i x)) x (e i α)) ^ 2 * ‖f x‖ ^ 2) := by
          refine Finset.sum_le_sum fun α _ => ?_
          rw [hD]; exact var_alg hG _ _
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_mul, ← Finset.mul_sum]
          have := sum_dphi_sq hε hη (Up i) i (Up_e i) x
          have h2 : t ^ 2 / 2 * (∑ α, (fderiv ℝ (fun x => phi ε η (Up i x)) x (e i α)) ^ 2) * ‖f x‖ ^ 2
              ≤ t ^ 2 / 2 * 1 * ‖f x‖ ^ 2 := by gcongr
          linarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hk i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hn : ‖√(GG ε η t x) • f x‖ ^ 2 = GG ε η t x * ‖f x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hG0.le]
  have hG' : GG ε η t x = 1 - t * ∑ i, phi ε η (x i) := rfl
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  unfold ed
  rw [gradSq_eq, gradSq_eq, hn]
  rw [hG'] at hs ⊢
  linarith

lemma good_mul {ψ : Spin N → Pos N → ℂ} (h : Good ψ) {t : ℝ} (ht : 0 ≤ t)
    (htN : t * (N * ε⁻¹) ≤ 1/2) : Good (fun s x => √(GG ε η t x) • ψ s x) := by
  have hG : ∀ x : Pos N, GG ε η t x ≠ 0 := fun x => by
    have := GG_ge hε hη ht htN x; linarith
  refine ⟨fun s => ((contDiff_GG hε hη t).sqrt hG).smul (h.sm s), fun s =>
    (h.cs s).smul_left (f := fun x => √(GG ε η t x)), fun π s x => ?_⟩
  have : GG ε η t (x ∘ π) = GG ε η t x := by
    unfold GG
    rw [← Equiv.sum_comp π (fun i => phi ε η (Up i x))]
    rfl
  simp only [this, h.anti]
  simp only [Complex.real_smul]; ring

noncomputable def ww (ε η : ℝ) (ψ : Spin N → Pos N → ℂ) (i : Fin N) : ℝ :=
  ∑ s, ∫ x, phi ε η (x i) * ‖ψ s x‖ ^ 2
noncomputable def tt (Z ε η : ℝ) (ψ : Spin N → Pos N → ℂ) (i : Fin N) : ℝ :=
  ∑ s, ∫ x, (phi ε η (x i) * ed Z (ψ s) x + dd ε η i (ψ s) x / 2)

lemma cphi (i : Fin N) : Continuous (fun x : Pos N => phi ε η (x i)) :=
  (contDiff_phi hε hη (Up i)).continuous
lemma bphi (i : Fin N) (x : Pos N) : |phi ε η (x i)| ≤ ε⁻¹ := by
  rw [abs_of_pos (phi_pos hε hη _)]; exact phi_le hε hη _

lemma int_dd (i : Fin N) {f : Pos N → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (dd ε η i f) := by
  refine int_cc ?_ (cs_of_zero hc fun x h => by simp [dd, image_eq_zero_of_notMem_tsupport h])
  unfold dd
  exact continuous_finsetSum _ fun α _ =>
    (((contDiff_phi hε hη (Up i)).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
      (hf.continuous.inner (continuous_dir hf _))

lemma variation {Z : ℝ} (hZ : 0 ≤ Z) {ψ : Spin N → Pos N → ℂ} (h : Good ψ) {t : ℝ} (ht : 0 ≤ t)
    (htN : t * (N * ε⁻¹) ≤ 1/2) :
    E N Z * (mass ψ - t * ∑ i, ww ε η ψ i) ≤
      en Z ψ - t * ∑ i, tt Z ε η ψ i + t ^ 2 * N / 4 * mass ψ := by
  have I1 : ∀ s i, Integrable (fun x : Pos N => phi ε η (x i) * ‖ψ s x‖ ^ 2) := fun s i =>
    bdd_mul' (int_sq (h.sm s) (h.cs s)) (cphi hε hη i) (bphi hε hη i)
  have I2 : ∀ s i, Integrable (fun x : Pos N => phi ε η (x i) * ed Z (ψ s) x + dd ε η i (ψ s) x / 2) :=
    fun s i => (bdd_mul' (int_ed (h.sm s) (h.cs s) Z) (cphi hε hη i) (bphi hε hη i)).add
      ((int_dd hε hη i (h.sm s) (h.cs s)).div_const 2)
  have hg := good_mul hε hη h ht htN
  have hv := variational hZ hg
  have hm : mass (fun s x => √(GG ε η t x) • ψ s x) = mass ψ - t * ∑ i, ww ε η ψ i := by
    unfold mass ww
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_finsetSum _ fun i _ => I1 s i, ← integral_const_mul,
      ← integral_sub (int_sq (h.sm s) (h.cs s)) ((integrable_finsetSum _ fun i _ => I1 s i).const_mul t)]
    congr 1; ext x
    have hG := GG_ge hε hη ht htN x
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith), ← Finset.sum_mul]
    show (1 - t * ∑ i, phi ε η (x i)) * _ = _
    ring
  have he : en Z (fun s x => √(GG ε η t x) • ψ s x) ≤
      en Z ψ - t * ∑ i, tt Z ε η ψ i + t ^ 2 * N / 4 * mass ψ := by
    unfold mass en tt
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have J1 := int_ed (h.sm s) (h.cs s) Z
    have J2 := (integrable_finsetSum Finset.univ fun i _ => I2 s i).const_mul t
    have J3 := (int_sq (h.sm s) (h.cs s)).const_mul (t ^ 2 * N / 4)
    have J4 : Integrable (fun x => ed Z (ψ s) x - t * ∑ i, (phi ε η (x i) * ed Z (ψ s) x + dd ε η i (ψ s) x / 2)) := J1.sub J2
    rw [← integral_finsetSum _ fun i _ => I2 s i, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub J1 J2, ← integral_add J4 J3]
    exact integral_mono (int_ed (hg.sm s) (hg.cs s) Z) (J4.add J3) fun x =>
      var_pointwise hε hη Z ht htN (h.sm s) x
  rw [hm] at hv
  exact hv.trans he

/-- Lieb's lower bound on `Re ⟨φ(x_i)ψ, Hψ⟩` -/
lemma tt_lower {n : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) {ψ : Spin (n+1) → Pos (n+1) → ℂ} (h : Good ψ) (i : Fin (n+1)) :
    E n Z * ww ε η ψ i + ∑ s, ∫ x, phi ε η (x i) * (ri Z i x * ‖ψ s x‖ ^ 2) ≤ tt Z ε η ψ i := by
  have hφc : Continuous (phi ε η) := by
    have := (cphi (N := 1) hε hη 0).comp (continuous_pi fun _ => continuous_id : Continuous fun y : E3 => fun _ : Fin 1 => y)
    exact this
  have h1 := slice_bound hZ h i (phi ε η) hφc (fun y => (phi_pos hε hη y).le) (phi_le hε hη)
  refine (add_le_add_left h1 _).trans ?_
  unfold tt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have A1 := bdd_mul' (int_edr Z i (h.sm s) (h.cs s)) (cphi hε hη i) (bphi hε hη i)
  have A2 := bdd_mul' (int_ri Z i (h.sm s) (h.cs s)) (cphi hε hη i) (bphi hε hη i)
  have A3 := bdd_mul' (int_kin (h.sm s) (h.cs s) i) (cphi hε hη i) (bphi hε hη i)
  have A4 := int_dd hε hη i (h.sm s) (h.cs s)
  have A5 : Integrable (fun x : Pos (n+1) => phi ε η (x i) * kin i (ψ s) x + dd ε η i (ψ s) x) := A3.add A4
  have h2 : 0 ≤ ∫ x : Pos (n+1), (phi ε η (x i) * kin i (ψ s) x + dd ε η i (ψ s) x) :=
    weight_nonneg hε hη (Up i) i (Up_e i) (ψ s) (h.sm s) (h.cs s)
  have h3 : ∫ x : Pos (n+1), (phi ε η (x i) * ed Z (ψ s) x + dd ε η i (ψ s) x / 2) =
      (∫ x : Pos (n+1), phi ε η (x i) * edr Z i (ψ s) x) + (1/2) * (∫ x : Pos (n+1), (phi ε η (x i) * kin i (ψ s) x + dd ε η i (ψ s) x))
      + 1 * ∫ x : Pos (n+1), phi ε η (x i) * (ri Z i x * ‖ψ s x‖ ^ 2) := by
    rw [int3 A1 A5 A2]
    congr 1; ext x
    rw [ed_split Z i]; ring
  rw [h3]; linarith
end
end IonLieb
end

section
open MeasureTheory
namespace IonLieb

noncomputable def bb (ε : ℝ) (u : E3) : ℝ := ε * ‖u‖ / (1 + ε * ‖u‖)

lemma bb_nonneg {ε : ℝ} (hε : 0 < ε) (u : E3) : 0 ≤ bb ε u := by unfold bb; positivity
lemma bb_le {ε : ℝ} (hε : 0 < ε) (u : E3) : bb ε u ≤ 1 := by
  unfold bb; rw [div_le_one (by positivity)]; linarith

lemma phi_ge {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (u : E3) : ‖u‖ * (1 - bb ε u) ≤ phi ε η u := by
  have h1 := rho_pos hη u
  have h2 := le_rho (η := η) u
  have h0 := norm_nonneg u
  unfold phi bb
  have e1 : (ε + (rho η u)⁻¹)⁻¹ = rho η u / (1 + ε * rho η u) := by field_simp; ring
  have e2 : ‖u‖ * (1 - ε * ‖u‖ / (1 + ε * ‖u‖)) = ‖u‖ / (1 + ε * ‖u‖) := by field_simp; ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma phi_div_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (u : E3) :
    phi ε η u / ‖u‖ ≤ (1 - bb ε u) + η * (1 / ‖u‖) := by
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]; simp; exact bb_le hε u
  have h1 := rho_pos hη u
  have h2 := le_rho (η := η) u
  have h3 := rho_le hη u
  have e1 : phi ε η u = rho η u / (1 + ε * rho η u) := by unfold phi; field_simp; ring
  have e2 : 1 - bb ε u = 1 / (1 + ε * ‖u‖) := by unfold bb; field_simp; ring
  rw [e1, e2]
  have a : rho η u / (1 + ε * rho η u) ≤ (‖u‖ + η) / (1 + ε * ‖u‖) := by gcongr
  have b : (‖u‖ + η) / (1 + ε * ‖u‖) ≤ ‖u‖ / (1 + ε * ‖u‖) + η := by
    rw [add_div]; gcongr
    exact div_le_self hη.le (by nlinarith)
  calc _ ≤ (‖u‖ / (1 + ε * ‖u‖) + η) / ‖u‖ := by gcongr; exact a.trans b
    _ = _ := by field_simp

lemma phi_pair {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {u v : E3} (h : u ≠ v) :
    (1 - bb ε u) * (1 - bb ε v) ≤ (phi ε η u + phi ε η v) * (1 / dist u v) := by
  have hd : 0 < dist u v := dist_pos.2 h
  have hu := phi_ge hε hη u
  have hv := phi_ge hε hη v
  have e : ∀ w : E3, 1 - bb ε w = 1 / (1 + ε * ‖w‖) := fun w => by unfold bb; field_simp; ring
  have nu := norm_nonneg u
  have nv := norm_nonneg v
  have ht : dist u v ≤ ‖u‖ + ‖v‖ := by rw [dist_eq_norm]; exact norm_sub_le u v
  rw [mul_one_div, le_div_iff₀ hd]
  refine le_trans ?_ (add_le_add hu hv)
  rw [e, e]
  have : (‖u‖ + ‖v‖) * (1 / (1 + ε * ‖u‖) * (1 / (1 + ε * ‖v‖))) ≤
      ‖u‖ * (1 / (1 + ε * ‖u‖)) + ‖v‖ * (1 / (1 + ε * ‖v‖)) := by
    have : ‖u‖ * (1 / (1 + ε * ‖u‖)) + ‖v‖ * (1 / (1 + ε * ‖v‖)) -
      (‖u‖ + ‖v‖) * (1 / (1 + ε * ‖u‖) * (1 / (1 + ε * ‖v‖))) =
      2 * ε * ‖u‖ * ‖v‖ * (1 / (1 + ε * ‖u‖) * (1 / (1 + ε * ‖v‖))) := by field_simp; ring
    have h2 : 0 ≤ 2 * ε * ‖u‖ * ‖v‖ * (1 / (1 + ε * ‖u‖) * (1 / (1 + ε * ‖v‖))) := by positivity
    linarith
  refine le_trans ?_ this
  rw [mul_comm]
  gcongr

/-- the pointwise inequality behind Lieb's bound `N < 2Z+1` -/
lemma pointwise {n : ℕ} {Z β η : ℝ} (hZ : 0 ≤ Z) (hβ : 0 < β) (hη : 0 < η) (hN : 2 * Z + 1 ≤ (n + 1 : ℕ))
    (x : Pos (n+1)) (hx : ∀ i j, i ≠ j → x i ≠ x j) :
    ((n + 1 : ℕ) : ℝ) / 2 * ∑ i, bb (β / (n + 1 : ℕ)) (x i) - Z * η * ∑ i, 1 / ‖x i‖ ≤
      β * ∑ i, phi (β / (n + 1 : ℕ)) η (x i) + ∑ i, phi (β / (n + 1 : ℕ)) η (x i) * ri Z i x := by
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hM0 : 0 < M := by positivity
  set ε := β / M with hεd
  have hε : 0 < ε := by positivity
  set a : Fin (n+1) → ℝ := fun i => 1 - bb ε (x i) with ha
  have a0 : ∀ i, 0 ≤ a i := fun i => sub_nonneg.2 (bb_le hε _)
  have a1 : ∀ i, a i ≤ 1 := fun i => by have := bb_nonneg hε (x i); simp only [ha]; linarith
  set B := ∑ i, bb ε (x i) with hB
  have hS : ∑ i, a i = M - B := by simp [ha, hB, hM]
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => bb_nonneg hε _
  have hBM : 0 ≤ M - B := hS ▸ Finset.sum_nonneg fun i _ => a0 i
  have p1 : M * B ≤ β * ∑ i, phi ε η (x i) := by
    rw [hB, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (phi_ge hε hη (x i)) hβ.le)
    have : β = ε * M := by rw [hεd]; field_simp
    rw [this]; unfold bb
    have := norm_nonneg (x i)
    field_simp; ring
  have p2 : Z * ∑ i, phi ε η (x i) / ‖x i‖ ≤ Z * ((M - B) + η * ∑ i, 1 / ‖x i‖) := by
    gcongr
    rw [← hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => phi_div_le hε hη (x i)
  have p3 : ((M - B) ^ 2 - (M - B)) ≤ 2 * ∑ i, ∑ j, phi ε η (x i) * (1 / dist (x i) (x j)) := by
    have c1 : 2 * ∑ i, ∑ j, phi ε η (x i) * (1 / dist (x i) (x j)) =
        ∑ i, ∑ j, (phi ε η (x i) + phi ε η (x j)) * (1 / dist (x i) (x j)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [two_mul]; congr 1
      rw [Finset.sum_comm]
      simp_rw [dist_comm]
    have c2 : ∑ i, ∑ j, (a i * a j - if i = j then a i else 0) ≤
        ∑ i, ∑ j, (phi ε η (x i) + phi ε η (x j)) * (1 / dist (x i) (x j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · subst h; simp; nlinarith [a0 i, a1 i]
      · simp only [h, if_false, sub_zero]
        exact phi_pair hε hη (hx i j h)
    have c3 : ∑ i, ∑ j, (a i * a j - if i = j then a i else 0) = (M - B) ^ 2 - (M - B) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hS]
      simp [hS]; ring
    rw [c1, ← c3]; exact c2
  have p4 : ∑ i, phi ε η (x i) * ri Z i x =
      - (Z * ∑ i, phi ε η (x i) / ‖x i‖) + ∑ i, ∑ j, phi ε η (x i) * (1 / dist (x i) (x j)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ri; rw [mul_add, Finset.mul_sum]; congr 1; ring
  rw [p4]
  have hZ2 : Z ≤ (M - 1) / 2 := by linarith
  have := mul_le_mul_of_nonneg_right hZ2 hBM
  nlinarith

end IonLieb
end

section
open MeasureTheory
namespace IonLieb

lemma cbb {N : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin N) : Continuous (fun x : Pos N => bb ε (x i)) := by
  unfold bb
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := norm_nonneg (x i)
  positivity

lemma ae_distinct (N : ℕ) : ∀ᵐ x : Pos N, ∀ i j, i ≠ j → x i ≠ x j := by
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro j
  by_cases h : i = j
  · simp [h]
  · filter_upwards [ae_ne (Ud i j) i (Ud_e h)] with x hx _ h'
    exact hx (by simp [Ud_apply, h'])

set_option maxHeartbeats 1600000 in
/-- **Lieb's bound**, the hard half: for `N = n+1 ≥ 2Z+1` the last electron is not bound. -/
theorem lieb_lower {n : ℕ} {Z : ℝ} (hZ : 0 < Z) (hN : 2 * Z + 1 ≤ (n + 1 : ℕ))
    (hne : ∃ ψ : Spin (n+1) → Pos (n+1) → ℂ, IsTrialState ψ) : E n Z ≤ E (n+1) Z := by
  by_contra hcon
  push Not at hcon
  set β := E n Z - E (n+1) Z with hβd
  have hβ : 0 < β := sub_pos.2 hcon
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
  have hM0 : 0 < M := by positivity
  set ε := β / M with hεd
  have hε : 0 < ε := by positivity
  -- near-minimisers
  have near : ∀ δ : ℝ, 0 < δ → ∃ ψ : Spin (n+1) → Pos (n+1) → ℂ, Good ψ ∧ mass ψ = 1 ∧
      en Z ψ < E (n+1) Z + δ := by
    intro δ hδ
    have hs : {r : ℝ | ∃ ψ : Spin (n+1) → Pos (n+1) → ℂ, IsTrialState ψ ∧
        energyForm (fun y => -Z / ‖y‖) ψ = r}.Nonempty := by
      obtain ⟨ψ, h⟩ := hne; exact ⟨_, ψ, h, rfl⟩
    obtain ⟨r, ⟨ψ, h, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (E (n+1) Z) hδ)
    obtain ⟨h1, h2⟩ := (isTrial_iff ψ).1 h
    exact ⟨ψ, h1, h2, by rwa [energyForm_eq] at hr⟩
  set A : (Spin (n+1) → Pos (n+1) → ℂ) → ℝ := fun ψ => ∑ s, ∑ i, ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖ with hA
  have Ann : ∀ ψ, 0 ≤ A ψ := fun ψ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun x => by positivity
  set A0 := (E (n+1) Z + 1 + 2 * M * Z ^ 2) / Z with hA0
  have Ale : ∀ ψ, Good ψ → mass ψ = 1 → en Z ψ < E (n+1) Z + 1 → A ψ ≤ A0 := by
    intro ψ h h1 h2
    have := en_lower hZ.le h
    rw [h1] at this
    rw [hA0, le_div_iff₀ hZ]
    simp only [hA]; linarith
  have A0nn : 0 ≤ A0 := by
    obtain ⟨ψ, h, h1, h2⟩ := near 1 one_pos
    exact (Ann ψ).trans (Ale ψ h h1 h2)
  -- the mass cannot concentrate at the nucleus
  set Bs : (Spin (n+1) → Pos (n+1) → ℂ) → ℝ := fun ψ => ∑ s, ∑ i, ∫ x, bb ε (x i) * ‖ψ s x‖ ^ 2 with hBs
  have Ib : ∀ ψ, Good ψ → ∀ s i, Integrable (fun x : Pos (n+1) => bb ε (x i) * ‖ψ s x‖ ^ 2) :=
    fun ψ h s i => bdd_mul' (int_sq (h.sm s) (h.cs s)) (cbb hε i) (C := 1) fun x => by
      rw [abs_of_nonneg (bb_nonneg hε _)]; exact bb_le hε _
  set R : ℝ := 1 / (2 * (A0 + 1)) with hR
  have hR0 : 0 < R := by positivity
  set K : ℝ := (1 + ε * R) / (ε * R) with hK
  have hK0 : 0 < K := by positivity
  have spread : ∀ ψ, Good ψ → mass ψ = 1 → en Z ψ < E (n+1) Z + 1 → 1 / (2 * K) ≤ Bs ψ := by
    intro ψ h h1 h2
    have hp : ∀ u : E3, u ≠ 0 → 1 ≤ K * bb ε u + R * (1 / ‖u‖) := by
      intro u hu
      have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
      rcases le_total R ‖u‖ with h | h
      · have : 1 ≤ K * bb ε u := by
          unfold bb
          rw [hK, div_mul_div_comm, le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h hε.le]
        have : 0 ≤ R * (1 / ‖u‖) := by positivity
        linarith
      · have : 1 ≤ R * (1 / ‖u‖) := by rw [mul_one_div, le_div_iff₀ hu0]; linarith
        have : 0 ≤ K * bb ε u := mul_nonneg hK0.le (bb_nonneg hε u)
        linarith
    have h3 : mass ψ ≤ K * Bs ψ + R * A ψ := by
      simp only [mass, hBs, hA]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have j0 := Ib ψ h s 0
      have j1 := int_nuc (h.sm s) (h.cs s) 0
      have : ∫ x, ‖ψ s x‖ ^ 2 ≤ K * (∫ x : Pos (n+1), bb ε (x 0) * ‖ψ s x‖ ^ 2) +
          R * ∫ x : Pos (n+1), ‖ψ s x‖ ^ 2 / ‖x 0‖ := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (j0.const_mul K) (j1.const_mul R)]
        refine integral_mono_ae (int_sq (h.sm s) (h.cs s)) ((j0.const_mul K).add (j1.const_mul R)) ?_
        filter_upwards [ae_ne (Up (0 : Fin (n+1))) 0 (Up_e 0)] with x hx
        have := mul_le_mul_of_nonneg_right (hp (x 0) hx) (sq_nonneg ‖ψ s x‖)
        calc _ = 1 * ‖ψ s x‖ ^ 2 := (one_mul _).symm
          _ ≤ _ := this
          _ = _ := by ring
      refine this.trans (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_left ?_ hK0.le
        exact Finset.single_le_sum (f := fun i => ∫ x : Pos (n+1), bb ε (x i) * ‖ψ s x‖ ^ 2)
          (fun i _ => integral_nonneg fun x => mul_nonneg (bb_nonneg hε _) (by positivity)) (Finset.mem_univ 0)
      · refine mul_le_mul_of_nonneg_left ?_ hR0.le
        exact Finset.single_le_sum (f := fun i => ∫ x : Pos (n+1), ‖ψ s x‖ ^ 2 / ‖x i‖)
          (fun i _ => integral_nonneg fun x => by positivity) (Finset.mem_univ 0)
    have h4 := Ale ψ h h1 h2
    have h5 : R * A ψ ≤ 1 / 2 := by
      calc R * A ψ ≤ R * (A0 + 1) := by gcongr; linarith
        _ = 1 / 2 := by rw [hR]; field_simp
    rw [h1] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the integrated pointwise inequality
  have intg : ∀ η : ℝ, 0 < η → ∀ ψ, Good ψ → M / 2 * Bs ψ - Z * η * A ψ ≤
      β * ∑ i, ww ε η ψ i + ∑ i, ∑ s, ∫ x, phi ε η (x i) * (ri Z i x * ‖ψ s x‖ ^ 2) := by
    intro η hη ψ h
    simp only [hBs, hA, ww]
    rw [Finset.sum_comm (f := fun i s => ∫ x : Pos (n+1), phi ε η (x i) * ‖ψ s x‖ ^ 2),
      Finset.sum_comm (f := fun i s => ∫ x : Pos (n+1), phi ε η (x i) * (ri Z i x * ‖ψ s x‖ ^ 2)),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have j1 := fun i => Ib ψ h s i
    have j2 := fun i => int_nuc (h.sm s) (h.cs s) i
    have j3 := fun i => bdd_mul' (int_sq (h.sm s) (h.cs s)) (cphi hε hη i) (bphi hε hη i)
    have j4 := fun i => bdd_mul' (int_ri Z i (h.sm s) (h.cs s)) (cphi hε hη i) (bphi hε hη i)
    have k1 := (integrable_finsetSum Finset.univ fun i _ => j1 i).const_mul (M / 2)
    have k2 := (integrable_finsetSum Finset.univ fun i _ => j2 i).const_mul (Z * η)
    have k3 := (integrable_finsetSum Finset.univ fun i _ => j3 i).const_mul β
    have k4 := integrable_finsetSum Finset.univ fun i _ => j4 i
    rw [← integral_finsetSum _ fun i _ => j1 i, ← integral_finsetSum _ fun i _ => j2 i,
      ← integral_finsetSum _ fun i _ => j3 i, ← integral_finsetSum _ fun i _ => j4 i,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub k1 k2, ← integral_add k3 k4]
    refine integral_mono_ae (k1.sub k2) (k3.add k4) ?_
    filter_upwards [ae_distinct (n+1)] with x hx
    have := mul_le_mul_of_nonneg_right (pointwise hZ.le hβ hη hN x hx) (sq_nonneg ‖ψ s x‖)
    have e1 : ∑ i, ‖ψ s x‖ ^ 2 / ‖x i‖ = (∑ i, 1 / ‖x i‖) * ‖ψ s x‖ ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, phi ε η (x i) * (ri Z i x * ‖ψ s x‖ ^ 2) =
        (∑ i, phi ε η (x i) * ri Z i x) * ‖ψ s x‖ ^ 2 := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, ← Finset.sum_mul, ← Finset.sum_mul]
    linarith
  -- choose the parameters
  set c : ℝ := 1 / (2 * K) with hc
  have hc0 : 0 < c := by positivity
  set η : ℝ := M * c / (8 * (Z * A0 + 1)) with hηd
  have hη : 0 < η := by positivity
  set t : ℝ := min (ε / (2 * M)) (c / 2) with htd
  have ht : 0 < t := by positivity
  have htN : t * (((n+1 : ℕ) : ℝ) * ε⁻¹) ≤ 1 / 2 := by
    calc t * (M * ε⁻¹) ≤ ε / (2 * M) * (M * ε⁻¹) := by gcongr; exact min_le_left _ _
      _ = 1 / 2 := by field_simp
  set δ : ℝ := min 1 (t * (M * c / 8)) with hδd
  have hδ : 0 < δ := by positivity
  obtain ⟨ψ, h, h1, h2⟩ := near δ hδ
  have h2' : en Z ψ < E (n+1) Z + 1 := h2.trans_le (by linarith [min_le_left 1 (t * (M * c / 8))])
  have v := variation hε hη hZ.le h ht.le htN
  rw [h1] at v
  have l := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => tt_lower hε hη hZ.le h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at l
  have g := intg η hη ψ h
  have b := spread ψ h h1 h2'
  have a := Ale ψ h h1 h2'
  have q1 : Z * η * A ψ ≤ M * c / 8 := by
    calc Z * η * A ψ ≤ Z * η * A0 := by gcongr
      _ = (M * c / 8) * (Z * A0 / (Z * A0 + 1)) := by rw [hηd]; field_simp
      _ ≤ (M * c / 8) * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  have q2 : M / 2 * c ≤ M / 2 * Bs ψ := by gcongr
  have q3 : δ ≤ t * (M * c / 8) := min_le_right _ _
  have q4 : t * M / 4 ≤ M * c / 8 := by
    have : t ≤ c / 2 := min_le_right _ _
    nlinarith
  set W := ∑ i, ww ε η ψ i
  set T := ∑ i, tt Z ε η ψ i
  set Q := ∑ i, ∑ s, ∫ x, phi ε η (x i) * (ri Z i x * ‖ψ s x‖ ^ 2)
  have q5 : t * (β * W + Q) ≤ t * (M * c / 8 + t * M / 4) := by
    have : t * (E n Z * W + Q) ≤ t * T := by gcongr
    have hMe : t ^ 2 * ((n+1 : ℕ) : ℝ) / 4 * 1 = t * (t * M / 4) := by rw [hM]; ring
    rw [hMe] at v
    have e1 : t * (β * W + Q) = t * (E n Z * W + Q) - t * (E (n+1) Z * W) := by rw [hβd]; ring
    have e2 : E (n+1) Z * (1 - t * W) = E (n+1) Z - t * (E (n+1) Z * W) := by ring
    have e3 : t * (M * c / 8 + t * M / 4) = t * (M * c / 8) + t * (t * M / 4) := by ring
    rw [e2] at v
    rw [e1, e3]
    linarith only [v, this, h2, q3]
  have q6 := le_of_mul_le_mul_left q5 ht
  have : 0 < M * c := by positivity
  linarith

end IonLieb
end

section
open MeasureTheory
open scoped RealInnerProductSpace
namespace IonLieb
variable {N : ℕ}

/-! ### permutations -/
noncomputable def permL (σ : Equiv.Perm (Fin N)) : Pos N →L[ℝ] Pos N :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ i)
lemma permL_apply (σ : Equiv.Perm (Fin N)) (x : Pos N) : permL σ x = x ∘ σ := rfl

lemma e_comp (σ : Equiv.Perm (Fin N)) (i : Fin N) (α : Fin 3) : (e i α) ∘ σ = e (σ.symm i) α := by
  funext j
  by_cases h : j = σ.symm i
  · subst h; simp [e]
  · have : σ j ≠ i := fun h' => h (by simp [← h'])
    simp [e, h, this]

lemma pot_perm (Z : ℝ) (σ : Equiv.Perm (Fin N)) (x : Pos N) : pot Z (x ∘ σ) = pot Z x := by
  have key : ∀ y : Pos N, 2 * (∑ i, ∑ j, if i < j then 1 / dist (y i) (y j) else 0) =
      ∑ i, ∑ j, 1 / dist (y i) (y j) := by
    intro y
    have h1 : ∀ i j, 1 / dist (y i) (y j) = (if i < j then 1 / dist (y i) (y j) else 0) +
        (if j < i then 1 / dist (y j) (y i) else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.not_gt]
      · subst h; simp
      · simp [h, h.not_gt, dist_comm]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then 1 / dist (y j) (y i) else 0), two_mul]
  have h2 : ∑ i, ∑ j, 1 / dist ((x ∘ σ) i) ((x ∘ σ) j) = ∑ i, ∑ j, 1 / dist (x i) (x j) := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, 1 / dist (x i) (x j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp σ (fun j => 1 / dist (x (σ i)) (x j))
  have h3 : ∑ i, -Z / ‖(x ∘ σ) i‖ = ∑ i, -Z / ‖x i‖ := Equiv.sum_comp σ (fun i => -Z / ‖x i‖)
  have := key x; have := key (x ∘ σ)
  unfold pot; linarith

lemma ed_perm (Z : ℝ) (σ : Equiv.Perm (Fin N)) {F : Pos N → ℂ} (hF : ContDiff ℝ 1 F) (x : Pos N) :
    ed Z (fun x => F (x ∘ σ)) x = ed Z F (x ∘ σ) := by
  have hd : ∀ v, fderiv ℝ (fun x => F (x ∘ σ)) x v = fderiv ℝ F (x ∘ σ) (v ∘ σ) := by
    intro v
    have h : HasFDerivAt (fun x => F (x ∘ σ)) _ x :=
      (hF.differentiable (by norm_num) (x ∘ σ)).hasFDerivAt.comp x (permL σ).hasFDerivAt
    rw [h.fderiv]; rfl
  unfold ed
  rw [pot_perm, gradSq_eq, gradSq_eq]
  congr 2
  rw [← Equiv.sum_comp σ.symm (fun i => kin i F (x ∘ σ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [kin, hd, e_comp]

lemma integral_perm (σ : Equiv.Perm (Fin N)) (H : Pos N → ℝ) : ∫ x, H (x ∘ σ) = ∫ x, H x := by
  have mp := volume_measurePreserving_piCongrLeft (fun _ : Fin N => E3) σ.symm
  have h := mp.integral_comp' H
  rw [← h]
  congr 1; ext x; congr 1; funext j
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin N => E3) σ.symm x (σ j)
  simp only [Equiv.symm_apply_apply] at this
  exact this.symm

lemma sum_spin_perm (σ : Equiv.Perm (Fin N)) (F : Spin N → ℝ) : ∑ s, F (s ∘ σ) = ∑ s, F s :=
  Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl (Fin 2))) F

/-! ### sums of functions with disjoint supports -/
lemma ed_zero (Z : ℝ) {f : Pos N → ℂ} {x : Pos N} (h : x ∉ tsupport f) : ed Z f x = 0 := by
  simp [ed, gradSq, fderiv_zero_off h, image_eq_zero_of_notMem_tsupport h]

lemma disj {K : Type*} [Fintype K] [DecidableEq K] (Z : ℝ) (f : K → Pos N → ℂ) (hf : ∀ k, ContDiff ℝ 1 (f k))
    (hd : ∀ k l x, x ∈ tsupport (f k) → x ∈ tsupport (f l) → k = l) (x : Pos N) :
    ‖∑ k, f k x‖ ^ 2 = ∑ k, ‖f k x‖ ^ 2 ∧ ed Z (fun x => ∑ k, f k x) x = ∑ k, ed Z (f k) x := by
  have hD : fderiv ℝ (fun x => ∑ k, f k x) x = ∑ k, fderiv ℝ (f k) x :=
    (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => ((hf k).differentiable (by norm_num) x).hasFDerivAt).fderiv
  by_cases h : ∃ k, x ∈ tsupport (f k)
  · obtain ⟨k, hk⟩ := h
    have ho : ∀ l, l ≠ k → x ∉ tsupport (f l) := fun l hl h' => hl (hd l k x h' hk)
    have e1 : ∑ l, f l x = f k x :=
      Finset.sum_eq_single k (fun l _ hl => image_eq_zero_of_notMem_tsupport (ho l hl)) (by simp)
    have e2 : ∑ l, fderiv ℝ (f l) x = fderiv ℝ (f k) x :=
      Finset.sum_eq_single k (fun l _ hl => fderiv_zero_off (ho l hl)) (by simp)
    constructor
    · rw [e1]; symm
      exact Finset.sum_eq_single k (fun l _ hl => by simp [image_eq_zero_of_notMem_tsupport (ho l hl)]) (by simp)
    · rw [Finset.sum_eq_single k (fun l _ hl => ed_zero Z (ho l hl)) (by simp)]
      simp only [ed, gradSq, hD, e1, e2]
  · push Not at h
    have e1 : ∀ l, f l x = 0 := fun l => image_eq_zero_of_notMem_tsupport (h l)
    have e2 : ∀ l, fderiv ℝ (f l) x = 0 := fun l => fderiv_zero_off (h l)
    constructor
    · simp [e1]
    · simp [ed, gradSq, hD, e1, e2]

/-! ### antisymmetrisation of a state in which electron `0` is separated -/
section anti
variable {n : ℕ} (Θ : Spin (n+1) → Pos (n+1) → ℂ)

noncomputable def sg (σ : Equiv.Perm (Fin N)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
lemma sg_sq (σ : Equiv.Perm (Fin N)) : sg σ ^ 2 = 1 := by
  unfold sg; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
lemma sg_mul (σ τ : Equiv.Perm (Fin N)) : sg (σ * τ) = sg σ * sg τ := by simp [sg]
lemma sg_c (σ : Equiv.Perm (Fin N)) : ((Equiv.Perm.sign σ : ℤ) : ℂ) = (sg σ : ℂ) := by simp [sg]

noncomputable def asym (s : Spin (n+1)) (x : Pos (n+1)) : ℂ :=
  ∑ k, (sg (Equiv.swap 0 k) : ℂ) * Θ (s ∘ Equiv.swap 0 k) (x ∘ Equiv.swap 0 k)

variable {Θ}
lemma asym_good (hs : ∀ s, ContDiff ℝ 1 (Θ s)) (hc : ∀ s, HasCompactSupport (Θ s))
    (h0 : ∀ σ : Equiv.Perm (Fin (n+1)), σ 0 = 0 → ∀ s x, Θ (s ∘ σ) (x ∘ σ) = (sg σ : ℂ) * Θ s x) :
    Good (asym Θ) := by
  refine ⟨fun s => ContDiff.sum fun k _ => contDiff_const.mul ((hs _).comp (permL (Equiv.swap 0 k)).contDiff),
    fun s => ?_, fun π s x => ?_⟩
  · have : asym Θ s = ∑ k, fun x => (sg (Equiv.swap 0 k) : ℂ) * Θ (s ∘ Equiv.swap 0 k) (x ∘ Equiv.swap 0 k) := by
      ext x; simp [asym]
    rw [this]
    refine HasCompactSupport.finset_sum fun k _ => HasCompactSupport.mul_left ?_
    refine (hc _).comp_isClosedEmbedding (g := fun x : Pos (n+1) => x ∘ Equiv.swap 0 k) ?_
    refine Function.LeftInverse.isClosedEmbedding (f := fun x : Pos (n+1) => x ∘ Equiv.swap 0 k)
      (fun x => ?_) (by fun_prop) (by fun_prop)
    funext j; simp
  · rw [sg_c]
    unfold asym
    rw [Finset.mul_sum, ← Equiv.sum_comp π (fun k => (sg π : ℂ) * ((sg (Equiv.swap 0 k) : ℂ) * Θ (s ∘ Equiv.swap 0 k) (x ∘ Equiv.swap 0 k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    set ρ : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 (π k) * (π * Equiv.swap 0 k) with hρ
    have hρ0 : ρ 0 = 0 := by simp [hρ]
    have e1 : ∀ {A : Type} (u : Fin (n+1) → A), (u ∘ π) ∘ Equiv.swap 0 k = (u ∘ Equiv.swap 0 (π k)) ∘ ρ := by
      intro A u; funext j; simp [hρ]
    rw [e1, e1, h0 ρ hρ0, hρ, sg_mul, sg_mul]
    have h1 : ((sg (Equiv.swap 0 k) : ℂ)) * sg (Equiv.swap 0 k) = 1 := by
      rw [← Complex.ofReal_mul, ← sq, sg_sq]; simp
    push_cast
    linear_combination ((sg (Equiv.swap 0 (π k)) : ℂ) * sg π * Θ (s ∘ Equiv.swap 0 (π k)) (x ∘ Equiv.swap 0 (π k))) * h1

lemma asym_sums (Z : ℝ) (hs : ∀ s, ContDiff ℝ 1 (Θ s)) (hc : ∀ s, HasCompactSupport (Θ s))
    (S : Fin (n+1) → Set (Pos (n+1))) (hcl : ∀ k, IsClosed (S k))
    (hS : ∀ k s x, Θ s (x ∘ Equiv.swap 0 k) ≠ 0 → x ∈ S k)
    (hdis : ∀ k l x, x ∈ S k → x ∈ S l → k = l) :
    mass (asym Θ) = (n+1) * mass Θ ∧ en Z (asym Θ) = (n+1) * en Z Θ := by
  set F : Spin (n+1) → Fin (n+1) → Pos (n+1) → ℂ := fun s k x =>
    (sg (Equiv.swap 0 k) : ℂ) * Θ (s ∘ Equiv.swap 0 k) (x ∘ Equiv.swap 0 k) with hF
  have hc1 : ∀ s k, ContDiff ℝ 1 (fun x : Pos (n+1) => Θ (s ∘ Equiv.swap 0 k) (x ∘ Equiv.swap 0 k)) :=
    fun s k => (hs _).comp (permL (Equiv.swap 0 k)).contDiff
  have hFs : ∀ s k, ContDiff ℝ 1 (F s k) := fun s k => contDiff_const.mul (hc1 s k)
  have hsub : ∀ s k, tsupport (F s k) ⊆ S k := fun s k =>
    closure_minimal (fun x hx => hS k _ x (right_ne_zero_of_mul hx)) (hcl k)
  have hd := fun s x => disj Z (F s) (hFs s) (fun k l x h1 h2 => hdis k l x (hsub s k h1) (hsub s l h2)) x
  have n1 : ∀ s k x, ‖F s k x‖ ^ 2 = ‖Θ (s ∘ Equiv.swap 0 k) (x ∘ Equiv.swap 0 k)‖ ^ 2 := by
    intro s k x
    simp only [hF, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sg_sq, one_mul]
  have n2 : ∀ s k x, ed Z (F s k) x = ed Z (Θ (s ∘ Equiv.swap 0 k)) (x ∘ Equiv.swap 0 k) := by
    intro s k x
    simp only [hF]
    rw [ed_smul, sg_sq, one_mul, ed_perm Z _ (hs _)]
  have cemb : ∀ k : Fin (n+1), Topology.IsClosedEmbedding (fun x : Pos (n+1) => x ∘ Equiv.swap 0 k) := fun k =>
    Function.LeftInverse.isClosedEmbedding (f := fun x : Pos (n+1) => x ∘ Equiv.swap 0 k)
      (fun x => by funext j; simp) (by fun_prop) (by fun_prop)
  have hc2 : ∀ s k, HasCompactSupport (F s k) := fun s k =>
    ((hc _).comp_isClosedEmbedding (cemb k)).mul_left
  constructor
  · unfold mass
    calc ∑ s, ∫ x, ‖asym Θ s x‖ ^ 2 = ∑ s, ∑ k, ∫ x, ‖F s k x‖ ^ 2 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← integral_finsetSum _ fun k _ => int_sq (hFs s k) (hc2 s k)]
          congr 1; ext x; exact (hd s x).1
      _ = ∑ k : Fin (n+1), ∑ s, ∫ x, ‖Θ s x‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sum_spin_perm (Equiv.swap 0 k) (fun s => ∫ x, ‖Θ s x‖ ^ 2)]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [n1]
          exact integral_perm _ (fun x => ‖Θ (s ∘ Equiv.swap 0 k) x‖ ^ 2)
      _ = _ := by simp
  · unfold en
    calc ∑ s, ∫ x, ed Z (asym Θ s) x = ∑ s, ∑ k, ∫ x, ed Z (F s k) x := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← integral_finsetSum _ fun k _ => int_ed (hFs s k) (hc2 s k) Z]
          congr 1; ext x; exact (hd s x).2
      _ = ∑ k : Fin (n+1), ∑ s, ∫ x, ed Z (Θ s) x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sum_spin_perm (Equiv.swap 0 k) (fun s => ∫ x, ed Z (Θ s) x)]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [n2]
          exact integral_perm _ (fun x => ed Z (Θ (s ∘ Equiv.swap 0 k)) x)
      _ = _ := by simp
end anti
end IonLieb
end

section
open MeasureTheory
open scoped RealInnerProductSpace
namespace IonLieb

noncomputable abbrev b3 (α : Fin 3) : E3 := EuclideanSpace.single α 1
noncomputable def k1 (f : E3 → ℝ) (y : E3) : ℝ := ∑ α, (fderiv ℝ f y (b3 α)) ^ 2

lemma bump0 : ∃ g : E3 → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ (∀ y, 2 ≤ ‖y‖ → g y = 0) ∧ g 0 = 1 := by
  let g : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨g, g.contDiff, g.hasCompactSupport, fun y hy => g.zero_of_le_dist ?_, g.one_of_mem_closedBall ?_⟩
  · rw [dist_zero_right]; exact hy
  · simpa using g.rIn_pos.le

set_option maxHeartbeats 1600000 in
/-- a one-electron function far from the nucleus, with small kinetic energy -/
lemma bump {κ D : ℝ} (hκ : 0 < κ) (hD : 0 < D) : ∃ (f : E3 → ℝ) (c : E3) (r : ℝ), ContDiff ℝ 1 f ∧
    HasCompactSupport f ∧ (∀ y, f y ≠ 0 → ‖y - c‖ ≤ r) ∧ r + D ≤ ‖c‖ ∧
    0 < ∫ y, f y ^ 2 ∧ ∫ y, k1 f y ≤ κ * ∫ y, f y ^ 2 := by
  obtain ⟨g, hg, hgc, hgz, hg1⟩ := bump0
  have hgc2 : HasCompactSupport (fun y => g y ^ 2) := hgc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hgct : Continuous (fun y => g y ^ 2) := hg.continuous.pow 2
  set m0 := ∫ y, g y ^ 2
  set k0 := ∫ y, k1 g y
  have hm0 : 0 < m0 := by
    refine hgct.integral_pos_of_hasCompactSupport_nonneg_nonzero
      hgc2 (fun y => sq_nonneg (g y)) (x := 0) ?_
    simp [hg1]
  have hk0 : 0 ≤ k0 := integral_nonneg fun y => Finset.sum_nonneg fun _ _ => by positivity
  set l : ℝ := √(k0 / (κ * m0)) + 1 with hl
  have hl0 : 0 < l := by positivity
  have hl2 : k0 ≤ κ * m0 * l ^ 2 := by
    have h1 : k0 / (κ * m0) ≤ l ^ 2 := by
      calc _ = √(k0 / (κ * m0)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ _ := by gcongr; linarith
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  set c : E3 := EuclideanSpace.single 0 (2 * l + D) with hc
  have hcn : ‖c‖ = 2 * l + D := by simp [hc, abs_of_pos (show 0 < 2 * l + D by positivity)]
  set f : E3 → ℝ := fun y => g (l⁻¹ • (y - c)) with hf
  have hin : ContDiff ℝ 1 (fun y : E3 => l⁻¹ • (y - c)) := by fun_prop
  have hf1 : ContDiff ℝ 1 f := hg.comp hin
  have hsup : ∀ y, f y ≠ 0 → ‖y - c‖ ≤ 2 * l := by
    intro y hy
    by_contra h
    push Not at h
    refine hy (hgz _ ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, ← div_eq_inv_mul, le_div_iff₀ hl0]
    exact h.le
  have hfd : ∀ y v, fderiv ℝ f y v = l⁻¹ * fderiv ℝ g (l⁻¹ • (y - c)) v := by
    intro y v
    have h1 : HasFDerivAt (fun y : E3 => l⁻¹ • (y - c)) (l⁻¹ • ContinuousLinearMap.id ℝ E3) y :=
      ((hasFDerivAt_id y).sub_const c).const_smul l⁻¹
    have h2 : HasFDerivAt f _ y := (hg.differentiable (by norm_num) _).hasFDerivAt.comp y h1
    rw [h2.fderiv]; simp
  have hscale : ∀ h : E3 → ℝ, ∫ y, h (l⁻¹ • (y - c)) = l ^ 3 * ∫ y, h y := by
    intro h
    rw [integral_sub_right_eq_self (fun y => h (l⁻¹ • y)) c,
      Measure.integral_comp_inv_smul_of_nonneg _ h hl0.le]
    simp
  have e1 : ∫ y, f y ^ 2 = l ^ 3 * m0 := hscale (fun y => g y ^ 2)
  have e2 : ∫ y, k1 f y = l * k0 := by
    have : ∀ y, k1 f y = l⁻¹ ^ 2 * k1 g (l⁻¹ • (y - c)) := by
      intro y; simp only [k1, hfd, mul_pow, Finset.mul_sum]
    simp_rw [this]
    rw [integral_const_mul, hscale (k1 g)]
    field_simp
    rfl
  refine ⟨f, c, 2 * l, hf1, ?_, hsup, by rw [hcn], by rw [e1]; positivity, ?_⟩
  · exact HasCompactSupport.intro (isCompact_closedBall c (2 * l)) fun y hy => by
      by_contra h; exact hy (by simpa [dist_eq_norm] using hsup y h)
  · rw [e1, e2]
    calc l * k0 ≤ l * (κ * m0 * l ^ 2) := by gcongr
      _ = _ := by ring
end IonLieb
end

section
open MeasureTheory
open scoped RealInnerProductSpace
namespace IonLieb
variable {n : ℕ}

/-- one electron in the state `f` (spin up), the others in the state `ψ` -/
noncomputable def Th (f : E3 → ℝ) (ψ : Spin n → Pos n → ℂ) (s : Spin (n+1)) (x : Pos (n+1)) : ℂ :=
  if s 0 = 0 then (f (x 0) : ℂ) * ψ (fun k => s k.succ) (fun k => x k.succ) else 0

lemma Th_ins (f : E3 → ℝ) (ψ : Spin n → Pos n → ℂ) (a : Fin 2) (s : Spin n) (y : E3) (x : Pos n) :
    Th f ψ (insS 0 a s) (ins 0 y x) = if a = 0 then (f y : ℂ) * ψ s x else 0 := by
  simp [Th, insS, ins]

lemma ri_ins (Z : ℝ) (y : E3) (x : Pos n) :
    ri Z 0 (ins 0 y x) = -Z / ‖y‖ + ∑ k, 1 / dist y (x k) := by
  unfold ri
  rw [Fin.sum_univ_succAbove _ 0]
  simp only [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, dist_self, div_zero, zero_add]

noncomputable def tailL : Pos (n+1) →L[ℝ] Pos n :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj k.succ

lemma Th_sm {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) {ψ : Spin n → Pos n → ℂ} (h : Good ψ) (s : Spin (n+1)) :
    ContDiff ℝ 1 (Th f ψ s) := by
  by_cases hs : s 0 = 0
  · have : Th f ψ s = fun x => (f (x 0) : ℂ) * ψ (fun k => s k.succ) (tailL x) := by
      ext x; simp only [Th, hs, if_true]; rfl
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp (hf.comp (Up (0 : Fin (n+1))).contDiff)).mul ((h.sm _).comp tailL.contDiff)
  · have : Th f ψ s = fun _ => 0 := by ext x; simp [Th, hs]
    rw [this]; exact contDiff_const

lemma Th_fderiv {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) {ψ : Spin n → Pos n → ℂ} (h : Good ψ) (s : Spin n)
    (y : E3) (x : Pos n) (α : Fin 3) :
    fderiv ℝ (Th f ψ (insS 0 0 s)) (ins 0 y x) (e 0 α) = (fderiv ℝ f y (b3 α) : ℂ) * ψ s x := by
  have e1 : Th f ψ (insS 0 0 s) = fun x => (f (x 0) : ℂ) * ψ s (tailL x) := by
    ext x; simp only [Th, insS, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, if_true]; rfl
  have t0 : tailL (ins 0 y x) = x := by funext k; simp [tailL, ins]
  have t1 : tailL (e (0 : Fin (n+1)) α) = 0 := by funext k; simp [tailL, e]
  have y0 : (ins 0 y x) 0 = y := by simp [ins]
  have h1 : HasFDerivAt (fun x : Pos (n+1) => f (x 0)) _ (ins 0 y x) :=
    (hf.differentiable (by norm_num) _).hasFDerivAt.comp (ins 0 y x) (Up (0 : Fin (n+1))).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Pos (n+1) => (f (x 0) : ℂ)) _ (ins 0 y x) :=
    Complex.ofRealCLM.hasFDerivAt.comp (ins 0 y x) h1
  have h3 : HasFDerivAt (fun x : Pos (n+1) => ψ s (tailL x)) _ (ins 0 y x) :=
    ((h.sm s).differentiable (by norm_num) _).hasFDerivAt.comp (ins 0 y x) tailL.hasFDerivAt
  have h4 : HasFDerivAt (fun x : Pos (n+1) => (f (x 0) : ℂ) * ψ s (tailL x)) _ (ins 0 y x) := h2.mul h3
  rw [e1, h4.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, t1, map_zero, smul_zero, zero_add, t0]
  have e0 : (e (0 : Fin (n+1)) α) 0 = b3 α := by simp [e]
  rw [Up_apply, e0, y0]
  simp [mul_comm]

lemma exists_radius {ψ : Spin n → Pos n → ℂ} (h : Good ψ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s x, ψ s x ≠ 0 → ∀ k, ‖x k‖ ≤ R := by
  have : ∀ s, ∃ R : ℝ, tsupport (ψ s) ⊆ Metric.closedBall 0 R := fun s =>
    (h.cs s).isCompact.isBounded.subset_closedBall 0
  choose R hR using this
  refine ⟨∑ s, |R s|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s x hx k => ?_⟩
  have h1 := hR s (subset_tsupport _ hx)
  rw [mem_closedBall_zero_iff] at h1
  calc ‖x k‖ ≤ ‖x‖ := norm_le_pi_norm x k
    _ ≤ R s := h1
    _ ≤ |R s| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun s => |R s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)

lemma Th_anti (f : E3 → ℝ) {ψ : Spin n → Pos n → ℂ} (h : Good ψ) (σ : Equiv.Perm (Fin (n+1)))
    (h0 : σ 0 = 0) (s : Spin (n+1)) (x : Pos (n+1)) :
    Th f ψ (s ∘ σ) (x ∘ σ) = (sg σ : ℂ) * Th f ψ s x := by
  obtain ⟨⟨p, π⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
  rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
  subst h0
  have hs : sg (Equiv.Perm.decomposeFin.symm ((0 : Fin (n+1)), π)) = sg π := by
    simp [sg, Equiv.Perm.decomposeFin.symm_sign]
  have e1 : ∀ {A : Type} (u : Fin (n+1) → A),
      (fun k : Fin n => (u ∘ Equiv.Perm.decomposeFin.symm ((0 : Fin (n+1)), π)) k.succ) =
      (fun k => u k.succ) ∘ π := by
    intro A u; funext k; simp
  rw [hs]
  unfold Th
  rw [e1, e1, h.anti, sg_c]
  simp only [Function.comp, Equiv.Perm.decomposeFin_symm_apply_zero]
  split_ifs
  · ring
  · simp

set_option maxHeartbeats 1600000 in
/-- energy of the product state -/
lemma Th_energy {Z : ℝ} (hZ : 0 ≤ Z) {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {ψ : Spin n → Pos n → ℂ} (h : Good ψ) (hc : ∀ s, HasCompactSupport (Th f ψ s)) {D : ℝ} (hD : 0 < D)
    (hsep : ∀ y s x, f y ≠ 0 → ψ s x ≠ 0 → ∀ k, D ≤ dist y (x k)) :
    mass (Th f ψ) = (∫ y, f y ^ 2) * mass ψ ∧
    en Z (Th f ψ) ≤ (∫ y, f y ^ 2) * en Z ψ + ((∫ y, k1 f y) / 2 + n / D * ∫ y, f y ^ 2) * mass ψ := by
  have hsm := Th_sm hf h
  have I0c : HasCompactSupport (fun y => f y ^ 2) := hfc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have I0t : Continuous (fun y => f y ^ 2) := hf.continuous.pow 2
  have I0 : Integrable (fun y => f y ^ 2) := I0t.integrable_of_hasCompactSupport I0c
  have I1 : Integrable (k1 f) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hfc fun y hy => ?_)
    · unfold k1
      exact continuous_finsetSum _ fun α _ =>
        ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2
    · have : fderiv ℝ f y = 0 := by by_contra h'; exact hy (support_fderiv_subset ℝ h')
      simp [k1, this]
  constructor
  · unfold mass
    rw [sum_spin _ 0, Fin.sum_univ_two, Finset.mul_sum]
    have z : ∀ s, ∫ x, ‖Th f ψ (insS 0 1 s) x‖ ^ 2 = 0 := by
      intro s; simp [Th, insS]
    simp only [z, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(fubini (int_sq (hsm _) (hc _)) 0).1]
    simp only [Th_ins, if_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      integral_const_mul, integral_mul_const]
  · unfold mass en
    rw [sum_spin _ 0, Fin.sum_univ_two]
    have z : ∀ s, ∫ x, ed Z (Th f ψ (insS 0 1 s)) x = 0 := by
      intro s
      have : Th f ψ (insS 0 1 s) = fun _ => 0 := by ext x; simp [Th, insS]
      rw [this]; simp [ed, gradSq]
    simp only [z, Finset.sum_const_zero, add_zero]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have hI := int_ed (hsm (insS 0 0 s)) (hc _) Z
    obtain ⟨f1, f2⟩ := fubini hI 0
    rw [f1]
    have pt : ∀ y x, ed Z (Th f ψ (insS 0 0 s)) (ins 0 y x) ≤
        f y ^ 2 * ed Z (ψ s) x + (k1 f y / 2 + n / D * f y ^ 2) * ‖ψ s x‖ ^ 2 := by
      intro y x
      rw [ed_split Z 0, edr_ins Z 0 (hsm _)]
      have e1 : (fun x => Th f ψ (insS 0 0 s) (ins 0 y x)) = fun x => (f y : ℂ) * ψ s x := by
        ext x; simp only [Th_ins, if_true]
      have e2 : kin 0 (Th f ψ (insS 0 0 s)) (ins 0 y x) = k1 f y * ‖ψ s x‖ ^ 2 := by
        simp only [kin, Th_fderiv hf h, k1, Finset.sum_mul, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
      have e3 : ‖Th f ψ (insS 0 0 s) (ins 0 y x)‖ ^ 2 = f y ^ 2 * ‖ψ s x‖ ^ 2 := by
        simp only [Th_ins, if_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [e1, ed_smul, e2, e3]
      have e4 : ri Z 0 (ins 0 y x) * (f y ^ 2 * ‖ψ s x‖ ^ 2) ≤ n / D * (f y ^ 2 * ‖ψ s x‖ ^ 2) := by
        by_cases h1 : f y = 0
        · simp [h1]
        by_cases h2 : ψ s x = 0
        · simp [h2]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [ri_ins]
        have a1 : -Z / ‖y‖ ≤ 0 := by rw [neg_div]; exact neg_nonpos.2 (by positivity)
        have a2 : ∑ k, 1 / dist y (x k) ≤ ∑ _k : Fin n, 1 / D := Finset.sum_le_sum fun k _ =>
          one_div_le_one_div_of_le hD (hsep y s x h1 h2 k)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a2
        have : (n:ℝ) * (1 / D) = n / D := by ring
        linarith
      linarith
    have J1 := int_ed (h.sm s) (h.cs s) Z
    have J2 := int_sq (h.sm s) (h.cs s)
    have bd : ∀ y, ∫ x, ed Z (Th f ψ (insS 0 0 s)) (ins 0 y x) ≤
        f y ^ 2 * (∫ x, ed Z (ψ s) x) + (k1 f y / 2 + n / D * f y ^ 2) * ∫ x, ‖ψ s x‖ ^ 2 := by
      intro y
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (J1.const_mul _) (J2.const_mul _)]
      refine integral_mono ?_ ((J1.const_mul _).add (J2.const_mul _)) (pt y)
      have : Integrable (ed Z (Th f ψ (insS 0 0 s))) := hI
      -- the slice is again a smooth compactly supported state
      have hg1 := contDiff_ins (hsm (insS 0 0 s)) 0 y
      have hg2 := (hc (insS 0 0 s)).comp_isClosedEmbedding (closedEmb_ins 0 y)
      have q1 := int_edr Z 0 (hsm (insS 0 0 s)) (hc _)
      have q2 : Integrable (fun x => ed Z (fun x => Th f ψ (insS 0 0 s) (ins 0 y x)) x) := int_ed hg1 hg2 Z
      have q3 : Integrable (fun x => ‖ψ s x‖ ^ 2 * (k1 f y / 2)) := J2.mul_const _
      have q4 : Integrable (fun x : Pos n => ri Z 0 (ins 0 y x) * (f y ^ 2 * ‖ψ s x‖ ^ 2)) := by
        have r1 : Integrable (fun x : Pos n => (-Z / ‖y‖) * (f y ^ 2 * ‖ψ s x‖ ^ 2)) := (J2.const_mul _).const_mul _
        have r2 : Integrable (fun x : Pos n => ∑ k, (1 / dist y (x k)) * (f y ^ 2 * ‖ψ s x‖ ^ 2)) := by
          refine integrable_finsetSum _ fun k _ => ?_
          refine ((J2.const_mul (f y ^ 2)).const_mul (1 / D)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
          · refine Measurable.aestronglyMeasurable ?_
            have := (h.sm s).continuous
            have m1 : Measurable (fun x : Pos n => dist y (x k)) := (by fun_prop : Continuous _).measurable
            have m2 : Measurable (fun x : Pos n => f y ^ 2 * ‖ψ s x‖ ^ 2) := (by fun_prop : Continuous _).measurable
            exact (measurable_const.div m1).mul m2
          · by_cases h1 : f y = 0
            · simp [h1]
            by_cases h2 : ψ s x = 0
            · simp [h2]
            rw [Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hD (hsep y s x h1 h2 k)) (by positivity)
        refine (r1.add r2).congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]
        rw [ri_ins, ← Finset.sum_mul]
        ring
      refine ((q2.add q3).add q4).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]
      rw [ed_split Z 0, edr_ins Z 0 (hsm _)]
      have e2 : kin 0 (Th f ψ (insS 0 0 s)) (ins 0 y x) = k1 f y * ‖ψ s x‖ ^ 2 := by
        simp only [kin, Th_fderiv hf h, k1, Finset.sum_mul, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
      have e3 : ‖Th f ψ (insS 0 0 s) (ins 0 y x)‖ ^ 2 = f y ^ 2 * ‖ψ s x‖ ^ 2 := by
        simp only [Th_ins, if_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [e2, e3]; ring
    have K1 : Integrable (fun y => f y ^ 2 * (∫ x, ed Z (ψ s) x)) := I0.mul_const _
    have K2 : Integrable (fun y => (k1 f y / 2 + n / D * f y ^ 2) * ∫ x, ‖ψ s x‖ ^ 2) :=
      ((I1.div_const 2).add (I0.const_mul _)).mul_const _
    refine (integral_mono f2 (K1.add K2) bd).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add K1 K2, integral_mul_const, integral_mul_const,
      integral_add (I1.div_const 2) (I0.const_mul _), integral_div, integral_const_mul]

set_option maxHeartbeats 1600000 in
/-- adding a far-away slow electron costs arbitrarily little -/
theorem add_far {Z : ℝ} (hZ : 0 ≤ Z) {ψ : Spin n → Pos n → ℂ} (h : Good ψ) (h1 : mass ψ = 1)
    {κ : ℝ} (hκ : 0 < κ) : ∃ ψ' : Spin (n+1) → Pos (n+1) → ℂ, IsTrialState ψ' ∧
      energyForm (fun y => -Z / ‖y‖) ψ' ≤ en Z ψ + κ := by
  obtain ⟨R, hR0, hR⟩ := exists_radius h
  set D : ℝ := 2 * (n + 1) / κ with hDd
  have hD : 0 < D := by positivity
  obtain ⟨f, c, r, hf, hfc, hfs, hcr, hm, hk⟩ := bump hκ (show 0 < R + D by positivity)
  set m := ∫ y, f y ^ 2
  have hTs : ∀ s x, Th f ψ s x ≠ 0 → ‖x 0 - c‖ ≤ r ∧ ∀ j, j ≠ 0 → ‖x j‖ ≤ R := by
    intro s x hx
    unfold Th at hx
    split_ifs at hx with hs
    · refine ⟨hfs _ fun h' => hx (by simp [h']), fun j hj => ?_⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact hR _ _ (right_ne_zero_of_mul hx) k
    · exact absurd rfl hx
  have hc : ∀ s, HasCompactSupport (Th f ψ s) := by
    intro s
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos (n+1)) (|r| + ‖c‖ + R)) fun x hx => ?_
    by_contra h'
    obtain ⟨a, b⟩ := hTs s x h'
    refine hx (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_))
    by_cases hj : j = 0
    · subst hj
      have : ‖x 0‖ ≤ ‖x 0 - c‖ + ‖c‖ := by simpa using norm_add_le (x 0 - c) c
      linarith [le_abs_self r]
    · have := b j hj
      have := norm_nonneg c
      have := abs_nonneg r
      linarith
  have hsep : ∀ y s x, f y ≠ 0 → ψ s x ≠ 0 → ∀ k, D ≤ dist y (x k) := by
    intro y s x a b k
    have a1 := hfs y a
    have a2 := hR s x b k
    have : ‖c‖ ≤ ‖y - c‖ + dist y (x k) + ‖x k‖ := by
      have e1 : c = -(y - c) + (y - x k) + x k := by abel
      calc ‖c‖ = ‖-(y - c) + (y - x k) + x k‖ := by rw [← e1]
        _ ≤ ‖-(y - c)‖ + ‖y - x k‖ + ‖x k‖ := norm_add₃_le
        _ = _ := by rw [norm_neg, dist_eq_norm]
    linarith
  obtain ⟨m1, m2⟩ := Th_energy hZ hf hfc h hc hD hsep
  rw [h1, mul_one] at m1 m2
  have hg := asym_good (Th_sm hf h) hc (Th_anti f h)
  have hcl : ∀ k : Fin (n+1), IsClosed {x : Pos (n+1) | ‖x k - c‖ ≤ r ∧ ∀ j, j ≠ k → ‖x j‖ ≤ R} := by
    intro k
    have : {x : Pos (n+1) | ‖x k - c‖ ≤ r ∧ ∀ j, j ≠ k → ‖x j‖ ≤ R} =
        {x | ‖x k - c‖ ≤ r} ∩ ⋂ j, ⋂ (_ : j ≠ k), {x | ‖x j‖ ≤ R} := by ext x; simp
    rw [this]
    have c1 : Continuous (fun x : Pos (n+1) => ‖x k - c‖) := by fun_prop
    refine (isClosed_le c1 continuous_const).inter (isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
    have c2 : Continuous (fun x : Pos (n+1) => ‖x j‖) := by fun_prop
    exact isClosed_le c2 continuous_const
  obtain ⟨n1, n2⟩ := asym_sums Z (Th_sm hf h) hc
    (fun k => {x : Pos (n+1) | ‖x k - c‖ ≤ r ∧ ∀ j, j ≠ k → ‖x j‖ ≤ R})
    hcl
    (fun k s x hx => by
      obtain ⟨a, b⟩ := hTs _ _ hx
      refine ⟨by simpa using a, fun j hj => ?_⟩
      have := b (Equiv.swap 0 k j) (fun h' => hj (by
        have := congrArg (Equiv.swap 0 k) h'
        simpa using this))
      simpa using this)
    (fun k l x hk hl => by
      by_contra hne
      have a1 := hk.1
      have a2 := hl.2 k hne
      have : ‖c‖ ≤ ‖x k - c‖ + ‖x k‖ := by
        have := norm_sub_le (x k) (x k - c)
        simp only [sub_sub_cancel] at this; linarith
      linarith)
  rw [m1] at n1
  set M : ℝ := (n + 1) * m with hM
  have hMp : 0 < M := by positivity
  set q : ℝ := (√M)⁻¹
  have hq : q ^ 2 * M = 1 := by rw [inv_pow, Real.sq_sqrt hMp.le, inv_mul_cancel₀ hMp.ne']
  refine ⟨fun s x => (q : ℂ) * asym (Th f ψ) s x, (isTrial_iff _).2 ⟨good_smul hg q, ?_⟩, ?_⟩
  · rw [← hq, ← n1]; unfold mass
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, integral_const_mul,
      Finset.mul_sum]
  · rw [energyForm_eq]
    have m3 : en Z (fun s x => (q : ℂ) * asym (Th f ψ) s x) = q ^ 2 * en Z (asym (Th f ψ)) := by
      unfold en
      simp only [ed_smul, integral_const_mul, Finset.mul_sum]
    rw [m3, n2]
    have m4 : en Z (Th f ψ) ≤ m * (en Z ψ + κ) := by
      have : (n:ℝ) / D ≤ κ / 2 := by
        rw [hDd, div_le_iff₀ (by positivity)]
        have : κ / 2 * (2 * (n + 1) / κ) = n + 1 := by field_simp
        rw [this]; linarith
      have := mul_le_mul_of_nonneg_right this hm.le
      nlinarith
    calc q ^ 2 * ((n+1) * en Z (Th f ψ)) ≤ q ^ 2 * ((n+1) * (m * (en Z ψ + κ))) := by gcongr
      _ = (q ^ 2 * M) * (en Z ψ + κ) := by rw [hM]; ring
      _ = _ := by rw [hq, one_mul]

lemma exists_trial (N : ℕ) : ∃ ψ : Spin N → Pos N → ℂ, IsTrialState ψ := by
  induction N with
  | zero =>
    refine ⟨fun _ _ => 1, fun s => ⟨contDiff_const, HasCompactSupport.of_compactSpace _⟩, fun π s x => ?_, ?_⟩
    · have : π = 1 := Subsingleton.elim _ _
      simp [this]
    · simp [Measure.real, volume_pi]
  | succ n ih =>
    obtain ⟨ψ, h⟩ := ih
    obtain ⟨h1, h2⟩ := (isTrial_iff ψ).1 h
    obtain ⟨ψ', h', -⟩ := add_far le_rfl h1 h2 one_pos
    exact ⟨ψ', h'⟩

/-- the easy half: an extra electron never raises the energy -/
theorem E_succ_le {Z : ℝ} (hZ : 0 ≤ Z) (n : ℕ) : E (n+1) Z ≤ E n Z := by
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  have hs : {r : ℝ | ∃ ψ : Spin n → Pos n → ℂ, IsTrialState ψ ∧
      energyForm (fun y => -Z / ‖y‖) ψ = r}.Nonempty := by
    obtain ⟨ψ, h⟩ := exists_trial n; exact ⟨_, ψ, h, rfl⟩
  obtain ⟨r, ⟨ψ, h, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (E n Z) (half_pos hκ))
  obtain ⟨h1, h2⟩ := (isTrial_iff ψ).1 h
  obtain ⟨ψ', h', he⟩ := add_far hZ h1 h2 (half_pos hκ)
  rw [energyForm_eq] at hr
  have := csInf_le (bdd hZ) ⟨ψ', h', rfl⟩
  change E (n+1) Z ≤ _ at this
  change en Z ψ < E n Z + κ/2 at hr
  linarith
end IonLieb
end

theorem OMA.solution : OMA.R_atoms_bind_at_most_one_extra_electron_R1.H1 := by
  refine ⟨fun Z n => ?_, fun Z n hZ hn => ?_⟩
  · rw [IonLieb.bridge, IonLieb.bridge]; exact IonLieb.E_succ_le (Nat.cast_nonneg Z) n
  · have hZ' : (0:ℝ) < Z := by exact_mod_cast hZ
    rw [IonLieb.bridge, IonLieb.bridge]
    exact IonLieb.lieb_lower hZ' (by exact_mod_cast Nat.succ_le_succ hn) (IonLieb.exists_trial (n+1))
