import OMAReductions.R_atoms_bind_at_most_one_extra_electron_R1

/-!
# A nucleus of charge two does not bind a fourth electron: `E(3, 2) ≤ E(4, 2)`

Claimed before, with computer-assisted proofs, by A. Shelley and D. M. Tartakovsky (hexagonmath.org/2611.00041) and by
A. Shelley, C. Yang and D. M. Tartakovsky (hexagonmath.org/2611.00325). The idea of the weight `r² + β` combined with the
Pauli principle is theirs; the argument below is different and much shorter, and works with the quadratic form only.

Suppose `E(4,2) < E(3,2)`. Test near-minimisers with `√(1 - t χ² W)`, where `χ` is a cutoff and
`W = 2 + ∑ r_i² + Φ/5`, `Φ = 1 / ∑ 1/(r_i² + 1/20)`.
* `posi`: the `W`-weighted form exceeds `E(4,2) ∫ W |u|²` by `0.01 ∫ |u|²` for every antisymmetric `u`. It uses
  - `star`: `½ ∫ (r²+2)|∇v|² ≥ ∫ (Q + 3/2)|v|² - (3/2) |⟨φ, v⟩|² / ‖φ‖²` for the explicit `φ = 1/Dq` (radial functions: a
    Riccati inequality; the rest: a Poincaré inequality on spheres with constant `π²/8`, by rotating Gaussians);
  - `pauli`: at most two of the electrons can sit in `φ`;
  - `slice_bound`: three electrons have energy at least `E(3,2)`;
  - `E2_le`: `E(4,2) ≤ E(2,2) ≤ -2.745`, by a trial state with two Gaussians;
  - `pot_ge`: an inequality in the four radii and six distances. The angles are removed by
    `w/d + K d²/2 ≥ (3/2) w^(2/3) K^(1/3)` with `K_ij = v_i v_j`; the radii up to 128 are covered by 6324 boxes, checked in
    the kernel with integers by `chk`, and the rest follows from a homogeneous inequality (8 boxes).
* `tails`: near-minimisers have uniformly small tails, so the cutoff costs nothing in the limit.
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

section
namespace HeFour
/-- quadratic minorants on a dyadic tree of intervals -/
inductive QT
  | lf (a b c : Int) : QT
  | nd (a b c : Int) (m : Nat) (l r : QT) : QT
/-- certificate tree -/
inductive CT
  | N : CT
  | L (a b c d : Nat) : CT
  | S (i : Nat) (x y : CT) : CT
def QT.q2 : QT → Int | .lf a _ _ => a | .nd a _ _ _ _ _ => a
def QT.q1 : QT → Int | .lf _ b _ => b | .nd _ b _ _ _ _ => b
def QT.q0 : QT → Int | .lf _ _ c => c | .nd _ _ c _ _ _ => c
def nwt (n x : Nat) : Nat := Nat.div (Nat.add (Nat.mul 2 x) (Nat.div n (Nat.mul x x))) 3
/-- a value slightly below `x` -/
def cby (x : Nat) : Nat := x - (x / 1048576 + 1)
def cbf (n x : Nat) : Nat :=
  bif Nat.ble (x * x * x) n then x else bif Nat.ble (cby x * cby x * cby x) n then cby x else 0
/-- first guess for the cube root, from the binary length `k` -/
def cb0 (k : Nat) : Nat := Nat.div (Nat.mul (Nat.pow 2 (Nat.div k 3)) (bif Nat.beq (Nat.mod k 3) 0 then 9 else bif Nat.beq (Nat.mod k 3) 1 then 11 else 14)) 8
def cbrt (n : Nat) : Nat := cbf n (nwt n (nwt n (nwt n (cb0 (Nat.log2 n)))))
def nmax (a b : Nat) : Nat := bif Nat.ble a b then b else a
def nmin (a b : Nat) : Nat := bif Nat.ble a b then a else b
def cdiv (a b : Nat) : Nat := (a + b - 1) / b
def ile (a b : Int) : Bool := match b - a with | .ofNat _ => true | .negSucc _ => false
def imin (a b : Int) : Int := bif ile a b then a else b
/-- slope and intercept of the chord for one pair -/
def slo (k Wl Wh : Nat) : Nat := (k * cbrt (Wh * Wh * 68719476736) - k * cbrt (Wl * Wl * 68719476736)) / (Wh - Wl)
def itc (k Wl Wh s : Nat) : Int :=
  imin ((k * cbrt (Wl * Wl * 68719476736) : Nat) - (s * Wl : Nat)) ((k * cbrt (Wh * Wh * 68719476736) : Nat) - (s * Wh : Nat))
def ev (A B C : Int) (r : Nat) : Int := (A * r + B) * r + C
def qmin (A B C : Int) (lo hi : Nat) : Int :=
  bif ile A 0 then imin (ev A B C lo) (ev A B C hi)
  else bif ile 0 (2 * A * lo + B) then ev A B C lo
  else bif ile (2 * A * hi + B) 0 then ev A B C hi
  else C - (cdiv (B.natAbs * B.natAbs) (4 * A.natAbs) : Nat)
def kap (w V : Nat) : Nat := cdiv (w * w * w * V) 268435456
def core2 (l1 h1 l2 h2 l3 h3 l4 h4 b : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 V : Nat)
    (s12 s13 s14 s23 s24 s34 : Nat) : Int :=
  t0 + itc (3*w1*w2) (l1*l1+l2*l2+b) (h1*h1+h2*h2+b) s12 + itc (3*w1*w3) (l1*l1+l3*l3+b) (h1*h1+h3*h3+b) s13
   + itc (3*w1*w4) (l1*l1+l4*l4+b) (h1*h1+h4*h4+b) s14 + itc (3*w2*w3) (l2*l2+l3*l3+b) (h2*h2+h3*h3+b) s23
   + itc (3*w2*w4) (l2*l2+l4*l4+b) (h2*h2+h4*h4+b) s24 + itc (3*w3*w4) (l3*l3+l4*l4+b) (h3*h3+h4*h4+b) s34
   + ((s12+s13+s14+s23+s24+s34)*b : Nat)
   + qmin ((s12+s13+s14 : Nat) - (kap w1 V : Nat) + q1.q2) (q1.q1 - 17179869184) q1.q0 l1 h1
   + qmin ((s12+s23+s24 : Nat) - (kap w2 V : Nat) + q2.q2) (q2.q1 - 17179869184) q2.q0 l2 h2
   + qmin ((s13+s23+s34 : Nat) - (kap w3 V : Nat) + q3.q2) (q3.q1 - 17179869184) q3.q0 l3 h3
   + qmin ((s14+s24+s34 : Nat) - (kap w4 V : Nat) + q4.q2) (q4.q1 - 17179869184) q4.q0 l4 h4
def core (l1 h1 l2 h2 l3 h3 l4 h4 b : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 : Nat) : Int :=
  core2 l1 h1 l2 h2 l3 h3 l4 h4 b t0 q1 q2 q3 q4 w1 w2 w3 w4 (w1*w1*w1+w2*w2*w2+w3*w3*w3+w4*w4*w4)
    (slo (3*w1*w2) (l1*l1+l2*l2+b) (h1*h1+h2*h2+b)) (slo (3*w1*w3) (l1*l1+l3*l3+b) (h1*h1+h3*h3+b))
    (slo (3*w1*w4) (l1*l1+l4*l4+b) (h1*h1+h4*h4+b)) (slo (3*w2*w3) (l2*l2+l3*l3+b) (h2*h2+h3*h3+b))
    (slo (3*w2*w4) (l2*l2+l4*l4+b) (h2*h2+h4*h4+b)) (slo (3*w3*w4) (l3*l3+l4*l4+b) (h3*h3+h4*h4+b))
/-- lower bound for `Φ` in units `1/4096` -/
def plo (l1 l2 l3 l4 : Nat) : Nat := 1099511627776 /
  (cdiv 1099511627776 (l1*l1) + cdiv 1099511627776 (l2*l2) + cdiv 1099511627776 (l3*l3) + cdiv 1099511627776 (l4*l4))
def phiU (h1 h2 h3 h4 : Nat) : Nat := cdiv 1099511627776
  (1099511627776/(h1*h1) + 1099511627776/(h2*h2) + 1099511627776/(h3*h3) + 1099511627776/(h4*h4))
def br (l1 l2 l3 l4 : Nat) : Int := 23026728 - (cdiv 1073741824 l1 + cdiv 1073741824 l2 + cdiv 1073741824 l3 + cdiv 1073741824 l4 : Nat)
def CON : Int := 1308418837053   -- (2.39 - 0.01) * 2^39, rounded down
def tcon (l1 l2 l3 l4 h1 h2 h3 h4 : Nat) : Int :=
  bif Nat.beq l1 0 then CON - (cdiv (34359738368 * h1) 5 : Nat)
  else bif ile 0 (br l1 l2 l3 l4) then CON + ((br l1 l2 l3 l4).toNat * plo l1 l2 l3 l4 * 16 / 5 : Nat)
  else CON - (cdiv ((- br l1 l2 l3 l4).toNat * phiU h1 h2 h3 h4 * 16) 5 : Nat)
def bcon (l1 l2 l3 l4 : Nat) : Nat := bif Nat.beq l1 0 then 8192 else 8192 + plo l1 l2 l3 l4 / 5
/-- leaf test; `md = true` is the main inequality, `md = false` the homogeneous one -/
def leaf3 (md : Bool) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 l1 l2 l3 l4 h1 h2 h3 h4 : Nat) : Bool :=
  bif Nat.ble l1 h1 && Nat.ble l2 h2 && Nat.ble l3 h3 && Nat.ble l4 h4 then
    Nat.ble h4 8192 && ile 0 (core l1 h1 l2 h2 l3 h3 l4 h4 (cond md (bcon l1 l2 l3 l4) 0) (cond md (tcon l1 l2 l3 l4 h1 h2 h3 h4) 0) q1 q2 q3 q4 w1 w2 w3 w4)
  else true
def leaf (md : Bool) (l1 h1 l2 h2 l3 h3 l4 h4 : Nat) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 : Nat) : Bool :=
  leaf3 md q1 q2 q3 q4 w1 w2 w3 w4 l1 (nmax l1 l2) (nmax (nmax l1 l2) l3) (nmax (nmax (nmax l1 l2) l3) l4)
    (nmin h1 (nmin h2 (nmin h3 h4))) (nmin h2 (nmin h3 h4)) (nmin h3 h4) h4
/-! the same leaf test, evaluated strictly: casing on a number makes the kernel reduce it to a literal -/
def fo {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n
def fi {α : Type} (z : Int) (f : Int → α) : α :=
  match z with | .ofNat n => fo n fun n => f (.ofNat n) | .negSucc n => fo n fun n => f (.negSucc n)
theorem fo_eq {α : Type} (n : Nat) (f : Nat → α) : fo n f = f n := by cases n <;> rfl
theorem fi_eq {α : Type} (z : Int) (f : Int → α) : fi z f = f z := by
  cases z with
  | ofNat n => exact fo_eq n fun n => f (.ofNat n)
  | negSucc n => exact fo_eq n fun n => f (.negSucc n)
def cw3 {α : Type} (n : Nat) (f : Nat → α) (x : Nat) : α := fo (cbf n x) f
def cw2 {α : Type} (n : Nat) (f : Nat → α) (x : Nat) : α := fo (nwt n x) (cw3 n f)
def cw1 {α : Type} (n : Nat) (f : Nat → α) (x : Nat) : α := fo (nwt n x) (cw2 n f)
def cw1a {α : Type} (n : Nat) (f : Nat → α) (x : Nat) : α := fo (nwt n x) (cw1 n f)
def cw0 {α : Type} (f : Nat → α) (n : Nat) : α := fo (cb0 (Nat.log2 n)) (cw1a n f)
def cwF {α : Type} (W : Nat) (f : Nat → α) : α := fo (Nat.mul (Nat.mul W W) 68719476736) (cw0 f)
def pa6 {α : Type} (f : Nat → Int → α) (s : Nat) (a b : Int) : α := fi (imin a b) (f s)
def pa5 {α : Type} (f : Nat → Int → α) (k Wh ch s : Nat) (a : Int) : α := fi (Int.sub (Int.ofNat (Nat.mul k ch)) (Int.ofNat (Nat.mul s Wh))) (pa6 f s a)
def pa4 {α : Type} (f : Nat → Int → α) (k Wl Wh cl ch s : Nat) : α := fi (Int.sub (Int.ofNat (Nat.mul k cl)) (Int.ofNat (Nat.mul s Wl))) (pa5 f k Wh ch s)
def pa3 {α : Type} (f : Nat → Int → α) (k Wl Wh cl ch : Nat) : α :=
  fo (Nat.div (Nat.sub (Nat.mul k ch) (Nat.mul k cl)) (Nat.sub Wh Wl)) (pa4 f k Wl Wh cl ch)
def pa2 {α : Type} (f : Nat → Int → α) (k Wl Wh cl : Nat) : α := cwF Wh (pa3 f k Wl Wh cl)
def pa1 {α : Type} (f : Nat → Int → α) (k Wl Wh : Nat) : α := cwF Wl (pa2 f k Wl Wh)
def pa0 {α : Type} (f : Nat → Int → α) (k Wh Wl : Nat) : α := fo Wh (pa1 f k Wl)
def paF {α : Type} (k Wl Wh : Nat) (f : Nat → Int → α) : α := fo k fun k => fo Wl (pa0 f k Wh)
def qz (S K : Nat) (q : QT) (l h : Nat) (t : Int) (f : Int → Int) : Int :=
  fi (Int.add (Int.sub (Int.ofNat S) (Int.ofNat K)) q.q2) fun a => fi (qmin a (q.q1 - 17179869184) q.q0 l h) fun m => fi (Int.add t m) f
def ze4 (S : Nat) (w V : Nat) (q : QT) (l h : Nat) (t : Int) : Int := qz S (kap w V) q l h t id
def ze3 (S S4 : Nat) (w w4 V : Nat) (q q4 : QT) (l h l4 h4 : Nat) (t : Int) : Int := qz S (kap w V) q l h t (ze4 S4 w4 V q4 l4 h4)
def ze2 (S S3 S4 : Nat) (w w3 w4 V : Nat) (q q3 q4 : QT) (l h l3 h3 l4 h4 : Nat) (t : Int) : Int := qz S (kap w V) q l h t (ze3 S3 S4 w3 w4 V q3 q4 l3 h3 l4 h4)
def ze1 (S1 S2 S3 S4 : Nat) (w1 w2 w3 w4 V : Nat) (q1 q2 q3 q4 : QT) (l1 h1 l2 h2 l3 h3 l4 h4 : Nat) (t : Int) : Int :=
  qz S1 (kap w1 V) q1 l1 h1 t (ze2 S2 S3 S4 w2 w3 w4 V q2 q3 q4 l2 h2 l3 h3 l4 h4)
def co6 (l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 s13 s14 s23 s24 : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) (s34 : Nat) (i : Int) : Int :=
  fi (Int.add (Int.add t0 i) (Int.ofNat ((s12+s13+s14+s23+s24+s34)*b))) (ze1 (s12+s13+s14) (s12+s23+s24) (s13+s23+s34) (s14+s24+s34) w1 w2 w3 w4 V q1 q2 q3 q4 l1 h1 l2 h2 l3 h3 l4 h4)
def co5K (l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 s13 s14 s23 : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) (s24 : Nat) (i : Int) : Int :=
  fi (Int.add t0 i) fun t => paF (3*w3*w4) (l3*l3+l4*l4+b) (h3*h3+h4*h4+b) (co6 l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 s13 s14 s23 s24 t q1 q2 q3 q4)
def co4K (l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 s13 s14 : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) (s23 : Nat) (i : Int) : Int :=
  fi (Int.add t0 i) fun t => paF (3*w2*w4) (l2*l2+l4*l4+b) (h2*h2+h4*h4+b) (co5K l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 s13 s14 s23 t q1 q2 q3 q4)
def co3K (l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 s13 : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) (s14 : Nat) (i : Int) : Int :=
  fi (Int.add t0 i) fun t => paF (3*w2*w3) (l2*l2+l3*l3+b) (h2*h2+h3*h3+b) (co4K l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 s13 s14 t q1 q2 q3 q4)
def co2K (l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) (s13 : Nat) (i : Int) : Int :=
  fi (Int.add t0 i) fun t => paF (3*w1*w4) (l1*l1+l4*l4+b) (h1*h1+h4*h4+b) (co3K l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 s13 t q1 q2 q3 q4)
def co1K (l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) (s12 : Nat) (i : Int) : Int :=
  fi (Int.add t0 i) fun t => paF (3*w1*w3) (l1*l1+l3*l3+b) (h1*h1+h3*h3+b) (co2K l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V s12 t q1 q2 q3 q4)
def core2F (l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) : Int :=
  paF (3*w1*w2) (l1*l1+l2*l2+b) (h1*h1+h2*h2+b) (co1K l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V t0 q1 q2 q3 q4)
def lfD (md : Bool) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 l1 l2 l3 l4 h1 h2 h3 h4 b : Nat) (t : Int) (V : Nat) : Bool :=
  ile 0 (core2F l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V t q1 q2 q3 q4)
def lfC (md : Bool) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 l1 l2 l3 l4 h1 h2 h3 h4 b : Nat) (t : Int) : Bool :=
  fo (w1*w1*w1+w2*w2*w2+w3*w3*w3+w4*w4*w4) (lfD md q1 q2 q3 q4 w1 w2 w3 w4 l1 l2 l3 l4 h1 h2 h3 h4 b t)
def lfB (md : Bool) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 l1 l2 l3 l4 h1 h2 h3 h4 b : Nat) : Bool :=
  fi (cond md (tcon l1 l2 l3 l4 h1 h2 h3 h4) 0) (lfC md q1 q2 q3 q4 w1 w2 w3 w4 l1 l2 l3 l4 h1 h2 h3 h4 b)
def leaf3F (md : Bool) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 l1 l2 l3 l4 h1 h2 h3 h4 : Nat) : Bool :=
  bif Nat.ble l1 h1 && Nat.ble l2 h2 && Nat.ble l3 h3 && Nat.ble l4 h4 then
    Nat.ble h4 8192 && fo (cond md (bcon l1 l2 l3 l4) 0) (lfB md q1 q2 q3 q4 w1 w2 w3 w4 l1 l2 l3 l4 h1 h2 h3 h4)
  else true
def leafF (md : Bool) (l1 h1 l2 h2 l3 h3 l4 h4 : Nat) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 : Nat) : Bool :=
  fo w1 fun w1 => fo w2 fun w2 => fo w3 fun w3 => fo w4 fun w4 =>
  fo (nmax l1 l2) fun m2 => fo (nmax m2 l3) fun m3 => fo (nmax m3 l4) fun m4 =>
  fo (nmin h3 h4) fun k3 => fo (nmin h2 k3) fun k2 => fo (nmin h1 k2) fun k1 => leaf3F md q1 q2 q3 q4 w1 w2 w3 w4 l1 m2 m3 m4 k1 k2 k3 h4
theorem cwF_eq {α : Type} (W : Nat) (f : Nat → α) : cwF W f = f (cbrt (W * W * 68719476736)) := by
  simp only [cwF, cw0, cw1a, cw1, cw2, cw3, fo_eq]; rfl
theorem paF_eq {α : Type} (k Wl Wh : Nat) (f : Nat → Int → α) : paF k Wl Wh f = f (slo k Wl Wh) (itc k Wl Wh (slo k Wl Wh)) := by
  simp only [paF, pa0, pa1, pa2, pa3, pa4, pa5, pa6, fo_eq, fi_eq, cwF_eq]; rfl
theorem core2F_eq (l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V : Nat) (t0 : Int) (q1 q2 q3 q4 : QT) :
    core2F l1 h1 l2 h2 l3 h3 l4 h4 b w1 w2 w3 w4 V t0 q1 q2 q3 q4 = core2 l1 h1 l2 h2 l3 h3 l4 h4 b t0 q1 q2 q3 q4 w1 w2 w3 w4 V
    (slo (3*w1*w2) (l1*l1+l2*l2+b) (h1*h1+h2*h2+b)) (slo (3*w1*w3) (l1*l1+l3*l3+b) (h1*h1+h3*h3+b))
    (slo (3*w1*w4) (l1*l1+l4*l4+b) (h1*h1+h4*h4+b)) (slo (3*w2*w3) (l2*l2+l3*l3+b) (h2*h2+h3*h3+b))
    (slo (3*w2*w4) (l2*l2+l4*l4+b) (h2*h2+h4*h4+b)) (slo (3*w3*w4) (l3*l3+l4*l4+b) (h3*h3+h4*h4+b)) := by
  simp only [core2F, co1K, co2K, co3K, co4K, co5K, co6, ze1, ze2, ze3, ze4, qz, id, fi_eq, paF_eq]; rfl
theorem leafF_eq (md : Bool) (l1 h1 l2 h2 l3 h3 l4 h4 : Nat) (q1 q2 q3 q4 : QT) (w1 w2 w3 w4 : Nat) :
    leafF md l1 h1 l2 h2 l3 h3 l4 h4 q1 q2 q3 q4 w1 w2 w3 w4 = leaf md l1 h1 l2 h2 l3 h3 l4 h4 q1 q2 q3 q4 w1 w2 w3 w4 := by
  simp only [leafF, leaf, leaf3F, leaf3, lfB, lfC, lfD, core, core2F_eq, fo_eq, fi_eq]
def chk (md : Bool) : CT → Nat → Nat → QT → Nat → Nat → QT → Nat → Nat → QT → Nat → Nat → QT → Bool
  | .N, l1, h1, _, l2, h2, _, l3, h3, _, l4, h4, _ => Nat.ble h2 l1 || Nat.ble h3 l2 || Nat.ble h4 l3
  | .L a b c d, l1, h1, q1, l2, h2, q2, l3, h3, q3, l4, h4, q4 => leafF md l1 h1 l2 h2 l3 h3 l4 h4 q1 q2 q3 q4 a b c d
  | .S 0 x y, l1, h1, .nd _ _ _ m u v, l2, h2, q2, l3, h3, q3, l4, h4, q4 =>
      chk md x l1 m u l2 h2 q2 l3 h3 q3 l4 h4 q4 && chk md y m h1 v l2 h2 q2 l3 h3 q3 l4 h4 q4
  | .S 1 x y, l1, h1, q1, l2, h2, .nd _ _ _ m u v, l3, h3, q3, l4, h4, q4 =>
      chk md x l1 h1 q1 l2 m u l3 h3 q3 l4 h4 q4 && chk md y l1 h1 q1 m h2 v l3 h3 q3 l4 h4 q4
  | .S 2 x y, l1, h1, q1, l2, h2, q2, l3, h3, .nd _ _ _ m u v, l4, h4, q4 =>
      chk md x l1 h1 q1 l2 h2 q2 l3 m u l4 h4 q4 && chk md y l1 h1 q1 l2 h2 q2 m h3 v l4 h4 q4
  | .S 3 x y, l1, h1, q1, l2, h2, q2, l3, h3, q3, l4, h4, .nd _ _ _ m u v =>
      chk md x l1 h1 q1 l2 h2 q2 l3 h3 q3 l4 m u && chk md y l1 h1 q1 l2 h2 q2 l3 h3 q3 m h4 v
  | _, _, _, _, _, _, _, _, _, _, _, _, _ => false
end HeFour
end

section
namespace HeFour

lemma nble {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

lemma ile_iff {a b : Int} : ile a b = true ↔ a ≤ b := by
  unfold ile
  constructor
  · intro h; split at h
    · rename_i n hn; have : (0:Int) ≤ Int.ofNat n := Int.natCast_nonneg n; omega
    · simp at h
  · intro h; split
    · rfl
    · rename_i n hn; have : Int.negSucc n < 0 := Int.negSucc_lt_zero n; omega

lemma imin_le (a b : Int) : imin a b ≤ a ∧ imin a b ≤ b := by
  unfold imin
  cases h : ile a b
  · have : ¬ a ≤ b := fun h' => by rw [ile_iff.2 h'] at h; exact Bool.noConfusion h
    simp; omega
  · have := ile_iff.1 h; simp; omega
lemma le_nmax (a b : Nat) : a ≤ nmax a b ∧ b ≤ nmax a b := by
  unfold nmax; cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [nble.2 h'] at h; exact Bool.noConfusion h
    simp; omega
  · have := nble.1 h; simp; omega
lemma nmax_or (a b : Nat) : nmax a b = a ∨ nmax a b = b := by
  unfold nmax; cases Nat.ble a b <;> simp
lemma nmin_or (a b : Nat) : nmin a b = a ∨ nmin a b = b := by
  unfold nmin; cases Nat.ble a b <;> simp
lemma le_cdiv (a b : Nat) (hb : 0 < b) : (a:ℝ) / b ≤ cdiv a b := by
  unfold cdiv
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have : a ≤ (a + b - 1) / b * b := by rw [mul_comm]; omega
  exact_mod_cast this
lemma div_le' (a b : Nat) : ((a / b : Nat):ℝ) ≤ (a:ℝ) / b := Nat.cast_div_le

lemma cbf_sound (n x : Nat) : (cbf n x) ^ 3 ≤ n := by
  unfold cbf
  cases h : Nat.ble (x * x * x) n
  · cases h2 : Nat.ble (cby x * cby x * cby x) n
    · simp
    · have := nble.1 h2; simp only [cond_false, cond_true]; nlinarith
  · have := nble.1 h; simp only [cond_true]; nlinarith
lemma cbrt_sound (n : Nat) : (cbrt n) ^ 3 ≤ n := cbf_sound _ _

/-- the tangent bound `W/d + K d²/2 ≥ (3/2) W^{2/3} K^{1/3}` in integer units -/
lemma young {W δ O c : ℝ} (hW : 0 ≤ W) (hδ : 0 < δ) (hO : 0 ≤ O) (hc : 0 ≤ c)
    (h : O ^ 3 ≤ W * W * 68719476736) : 3 * c * O ≤ 8589934592 * W / δ + c ^ 3 / 268435456 * δ ^ 2 := by
  set s := √(O / 4096) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = O / 4096 := Real.sq_sqrt (by positivity)
  have hsW : s ^ 3 ≤ W := by
    refine le_of_sq_le_sq ?_ hW
    have : (s ^ 3) ^ 2 = (s ^ 2) ^ 3 := by ring
    rw [this, hs2, div_pow]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set t := c * δ / 1048576 with ht
  have ht0 : 0 ≤ t := by positivity
  have key : 0 ≤ s ^ 3 + t ^ 3 / 2 - 3 / 2 * s ^ 2 * t := by
    have : s ^ 3 + t ^ 3 / 2 - 3 / 2 * s ^ 2 * t = (t - s) ^ 2 * (t + 2 * s) / 2 := by ring
    rw [this]; positivity
  have k2 : 0 ≤ 8589934592 * W + 8589934592 * (t ^ 3 / 2) - 8589934592 * (3 / 2 * s ^ 2 * t) := by linarith
  have e : 8589934592 * W / δ + c ^ 3 / 268435456 * δ ^ 2 - 3 * c * O =
      (8589934592 * W + 8589934592 * (t ^ 3 / 2) - 8589934592 * (3 / 2 * s ^ 2 * t)) / δ := by
    rw [hs2, ht]; field_simp; ring
  have := div_nonneg k2 hδ.le
  linarith

lemma pair_sound (c Wl Wh s : Nat) {W δ : ℝ} (h1 : (Wl:ℝ) ≤ W) (h2 : W ≤ Wh) (hδ : 0 < δ) :
    ((itc (3 * c) Wl Wh s : Int) : ℝ) + s * W ≤ 8589934592 * W / δ + (c:ℝ) ^ 3 / 268435456 * δ ^ 2 := by
  have y : ∀ V : Nat, 3 * (c:ℝ) * (cbrt (V * V * 68719476736) : ℝ) ≤
      8589934592 * V / δ + (c:ℝ) ^ 3 / 268435456 * δ ^ 2 := fun V =>
    young (Nat.cast_nonneg _) hδ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by
      have := cbrt_sound (V * V * 68719476736); exact_mod_cast this)
  have a := y Wl
  have b := y Wh
  obtain ⟨i1, i2⟩ := imin_le (((3 * c) * cbrt (Wl * Wl * 68719476736) : Nat) - (s * Wl : Nat))
    (((3 * c) * cbrt (Wh * Wh * 68719476736) : Nat) - (s * Wh : Nat))
  have i1' : ((itc (3 * c) Wl Wh s : Int) : ℝ) ≤ 3 * c * cbrt (Wl * Wl * 68719476736) - s * Wl := by
    have := (Int.cast_le (R := ℝ)).2 i1; push_cast at this; unfold itc; push_cast; linarith
  have i2' : ((itc (3 * c) Wl Wh s : Int) : ℝ) ≤ 3 * c * cbrt (Wh * Wh * 68719476736) - s * Wh := by
    have := (Int.cast_le (R := ℝ)).2 i2; push_cast at this; unfold itc; push_cast; linarith
  set I := ((itc (3 * c) Wl Wh s : Int) : ℝ)
  set K := (c:ℝ) ^ 3 / 268435456 * δ ^ 2
  -- affine in `W`, nonnegative at both ends
  set m := 8589934592 / δ - s
  have e1 : 0 ≤ m * Wl + K - I := by
    have : m * Wl = 8589934592 * Wl / δ - s * Wl := by simp only [m]; ring
    linarith
  have e2 : 0 ≤ m * Wh + K - I := by
    have : m * Wh = 8589934592 * Wh / δ - s * Wh := by simp only [m]; ring
    linarith
  have e3 : 0 ≤ m * W + K - I := by
    rcases le_total 0 m with hm | hm
    · nlinarith [mul_le_mul_of_nonneg_left h1 hm]
    · nlinarith [mul_le_mul_of_nonpos_left h2 hm]
  have : m * W = 8589934592 * W / δ - s * W := by simp only [m]; ring
  linarith

lemma qmin_sound (A B C : Int) (lo hi : Nat) {ρ : ℝ} (h1 : (lo:ℝ) ≤ ρ) (h2 : ρ ≤ hi) :
    ((qmin A B C lo hi : Int) : ℝ) ≤ A * ρ ^ 2 + B * ρ + C := by
  have hl : (0:ℝ) ≤ lo := Nat.cast_nonneg _
  have ev_c : ∀ r : Nat, ((ev A B C r : Int) : ℝ) = (A * r + B) * r + C := fun r => by simp [ev]
  unfold qmin
  cases hA : ile A 0
  · have hA' : (0:ℝ) < A := by
      have : ¬ A ≤ 0 := fun h' => by rw [ile_iff.2 h'] at hA; exact Bool.noConfusion hA
      exact_mod_cast not_le.1 this
    cases hB : ile 0 (2 * A * lo + B)
    · cases hD : ile (2 * A * hi + B) 0
      · simp only [cond_false]
        have hp : 0 < 4 * A.natAbs := by
          have : A ≠ 0 := by rintro rfl; simp at hA'
          have := Int.natAbs_pos.2 this; omega
        have h := le_cdiv (B.natAbs * B.natAbs) (4 * A.natAbs) hp
        have e1 : ((B.natAbs * B.natAbs : Nat) : ℝ) = (B:ℝ) ^ 2 := by
          push_cast; rw [Nat.cast_natAbs]; push_cast; rw [← sq, sq_abs]
        have e2 : ((4 * A.natAbs : Nat) : ℝ) = 4 * A := by
          push_cast; rw [Nat.cast_natAbs]; push_cast; rw [abs_of_pos hA']
        rw [e1, e2] at h
        push_cast
        have : (B:ℝ) ^ 2 / (4 * A) = -(A * ρ ^ 2 + B * ρ) + A * (ρ + B / (2 * A)) ^ 2 := by field_simp; ring
        have : 0 ≤ (A:ℝ) * (ρ + B / (2 * A)) ^ 2 := by positivity
        linarith
      · simp only [cond_false, cond_true, ev_c]
        have hD' : 2 * (A:ℝ) * hi + B ≤ 0 := by exact_mod_cast ile_iff.1 hD
        nlinarith [mul_nonneg hA'.le (sq_nonneg ((hi:ℝ) - ρ)), mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 hD')]
    · simp only [cond_false, cond_true, ev_c]
      have hB' : 0 ≤ 2 * (A:ℝ) * lo + B := by exact_mod_cast ile_iff.1 hB
      nlinarith [mul_nonneg hA'.le (sq_nonneg (ρ - lo)), mul_nonneg (sub_nonneg.2 h1) hB']
  · simp only [cond_true]
    have hA' : (A:ℝ) ≤ 0 := by exact_mod_cast ile_iff.1 hA
    obtain ⟨i1, i2⟩ := imin_le (ev A B C lo) (ev A B C hi)
    have j1 := (Int.cast_le (R := ℝ)).2 i1
    have j2 := (Int.cast_le (R := ℝ)).2 i2
    rw [ev_c] at j1 j2
    rcases (h1.trans h2).eq_or_lt with h | h
    · have : ρ = lo := le_antisymm (h ▸ h2) h1
      rw [this]; linarith
    · -- concave: chord
      set I := ((imin (ev A B C lo) (ev A B C hi) : Int) : ℝ)
      have a1 : 0 ≤ (hi - ρ) * (((A:ℝ) * lo + B) * lo + C - I) := mul_nonneg (sub_nonneg.2 h2) (by linarith)
      have a2 : 0 ≤ (ρ - lo) * (((A:ℝ) * hi + B) * hi + C - I) := mul_nonneg (sub_nonneg.2 h1) (by linarith)
      have a3 : 0 ≤ -(A:ℝ) * ((hi - ρ) * (ρ - lo) * (hi - lo)) :=
        mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)) (by linarith))
      have : 0 ≤ ((hi:ℝ) - lo) * ((A:ℝ) * ρ ^ 2 + B * ρ + C - I) := by nlinarith
      have := nonneg_of_mul_nonneg_right this (sub_pos.2 h)
      linarith
end HeFour
end

section
namespace HeFour

/-- scaled radii `ρ` and distances `δ` of four points -/
structure Cfg (ρ1 ρ2 ρ3 ρ4 a b c d e f : ℝ) : Prop where
  p1 : 0 < ρ1
  h12 : ρ1 ≤ ρ2
  h23 : ρ2 ≤ ρ3
  h34 : ρ3 ≤ ρ4
  a0 : 0 < a
  b0 : 0 < b
  c0 : 0 < c
  d0 : 0 < d
  e0 : 0 < e
  f0 : 0 < f
  ker : ∀ x y z w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w →
    x*y*a^2 + x*z*b^2 + x*w*c^2 + y*z*d^2 + y*w*e^2 + z*w*f^2 ≤
      (x*ρ1^2 + y*ρ2^2 + z*ρ3^2 + w*ρ4^2) * (x+y+z+w)

lemma kap_sound (w V : Nat) : (w:ℝ)^3 * V / 268435456 ≤ (kap w V : ℝ) := by
  have := le_cdiv (w * w * w * V) 268435456 (by norm_num)
  refine le_trans (le_of_eq ?_) this
  push_cast; ring

lemma qt_term {ρ g : ℝ} (S k : Nat) (z2 z1 z0 : Int) (lo hi : Nat) (h1 : (lo:ℝ) ≤ ρ) (h2 : ρ ≤ hi)
    (hg : (z2:ℝ) * ρ^2 + z1 * ρ + z0 ≤ g) :
    ((qmin ((S : Nat) - (k : Nat) + z2) (z1 - 17179869184) z0 lo hi : Int) : ℝ) ≤
      S * ρ^2 - k * ρ^2 + g - 17179869184 * ρ := by
  have := qmin_sound ((S : Nat) - (k : Nat) + z2) (z1 - 17179869184) z0 lo hi h1 h2
  push_cast at this ⊢
  nlinarith

set_option maxHeartbeats 1600000 in
lemma core2_sound {ρ1 ρ2 ρ3 ρ4 a b c d e f : ℝ} (H : Cfg ρ1 ρ2 ρ3 ρ4 a b c d e f)
    {l1 h1 l2 h2 l3 h3 l4 h4 : Nat} (L1 : (l1:ℝ) ≤ ρ1) (U1 : ρ1 ≤ h1) (L2 : (l2:ℝ) ≤ ρ2) (U2 : ρ2 ≤ h2)
    (L3 : (l3:ℝ) ≤ ρ3) (U3 : ρ3 ≤ h3) (L4 : (l4:ℝ) ≤ ρ4) (U4 : ρ4 ≤ h4)
    (n : Nat) {B : ℝ} (hB : (n:ℝ) ≤ B) (t0 : Int) (q1 q2 q3 q4 : QT) {g1 g2 g3 g4 : ℝ}
    (G1 : (q1.q2:ℝ) * ρ1^2 + q1.q1 * ρ1 + q1.q0 ≤ g1) (G2 : (q2.q2:ℝ) * ρ2^2 + q2.q1 * ρ2 + q2.q0 ≤ g2)
    (G3 : (q3.q2:ℝ) * ρ3^2 + q3.q1 * ρ3 + q3.q0 ≤ g3) (G4 : (q4.q2:ℝ) * ρ4^2 + q4.q1 * ρ4 + q4.q0 ≤ g4)
    (w1 w2 w3 w4 : Nat) (s12 s13 s14 s23 s24 s34 : Nat) :
    ((core2 l1 h1 l2 h2 l3 h3 l4 h4 n t0 q1 q2 q3 q4 w1 w2 w3 w4 (w1*w1*w1+w2*w2*w2+w3*w3*w3+w4*w4*w4)
      s12 s13 s14 s23 s24 s34 : Int) : ℝ) ≤
    t0 + 8589934592 * ((ρ1^2+ρ2^2+B)/a + (ρ1^2+ρ3^2+B)/b + (ρ1^2+ρ4^2+B)/c + (ρ2^2+ρ3^2+B)/d
      + (ρ2^2+ρ4^2+B)/e + (ρ3^2+ρ4^2+B)/f) + (g1+g2+g3+g4) - 17179869184 * (ρ1+ρ2+ρ3+ρ4) := by
  have r2 : 0 < ρ2 := H.p1.trans_le H.h12
  have r3 : 0 < ρ3 := r2.trans_le H.h23
  have r4 : 0 < ρ4 := r3.trans_le H.h34
  have sq : ∀ {l h : Nat} {ρ : ℝ}, (l:ℝ) ≤ ρ → ρ ≤ h → (l:ℝ)*l ≤ ρ^2 ∧ ρ^2 ≤ (h:ℝ)*h := by
    intro l h ρ a1 a2
    have : (0:ℝ) ≤ l := Nat.cast_nonneg l
    constructor <;> nlinarith
  obtain ⟨a1, a2⟩ := sq L1 U1
  obtain ⟨b1, b2⟩ := sq L2 U2
  obtain ⟨c1, c2⟩ := sq L3 U3
  obtain ⟨d1, d2⟩ := sq L4 U4
  have pr : ∀ {l h l' h' : Nat} {ρ ρ' δ : ℝ} (w w' s : Nat), (l:ℝ)*l ≤ ρ^2 → ρ^2 ≤ (h:ℝ)*h →
      (l':ℝ)*l' ≤ ρ'^2 → ρ'^2 ≤ (h':ℝ)*h' → 0 < δ →
      ((itc (3*w*w') (l*l+l'*l'+n) (h*h+h'*h'+n) s : Int) : ℝ) + s * (ρ^2+ρ'^2+n) ≤
        8589934592 * ((ρ^2+ρ'^2+B)/δ) + ((w:ℝ)^3*(w':ℝ)^3*δ^2)/268435456 := by
    intro l h l' h' ρ ρ' δ w w' s x1 x2 x3 x4 hδ
    have := pair_sound (w*w') (l*l+l'*l'+n) (h*h+h'*h'+n) s (W := ρ^2+ρ'^2+n) (δ := δ)
      (by push_cast; linarith) (by push_cast; linarith) hδ
    rw [← mul_assoc] at this
    have m : (ρ^2+ρ'^2+n)/δ ≤ (ρ^2+ρ'^2+B)/δ := by gcongr
    push_cast at this
    have e1 : 8589934592 * (ρ^2+ρ'^2+n)/δ = 8589934592 * ((ρ^2+ρ'^2+n)/δ) := by ring
    have e2 : ((w:ℝ)*w')^3/268435456*δ^2 = ((w:ℝ)^3*(w':ℝ)^3*δ^2)/268435456 := by ring
    rw [e1, e2] at this
    linarith
  have P12 := pr w1 w2 s12 a1 a2 b1 b2 H.a0
  have P13 := pr w1 w3 s13 a1 a2 c1 c2 H.b0
  have P14 := pr w1 w4 s14 a1 a2 d1 d2 H.c0
  have P23 := pr w2 w3 s23 b1 b2 c1 c2 H.d0
  have P24 := pr w2 w4 s24 b1 b2 d1 d2 H.e0
  have P34 := pr w3 w4 s34 c1 c2 d1 d2 H.f0
  have K := H.ker ((w1:ℝ)^3) ((w2:ℝ)^3) ((w3:ℝ)^3) ((w4:ℝ)^3) (by positivity) (by positivity) (by positivity) (by positivity)
  set V : Nat := w1*w1*w1+w2*w2*w2+w3*w3*w3+w4*w4*w4 with hV
  have eV : (V:ℝ) = (w1:ℝ)^3+(w2:ℝ)^3+(w3:ℝ)^3+(w4:ℝ)^3 := by rw [hV]; push_cast; ring
  rw [← eV] at K
  have k1 := mul_le_mul_of_nonneg_right (kap_sound w1 V) (sq_nonneg ρ1)
  have k2 := mul_le_mul_of_nonneg_right (kap_sound w2 V) (sq_nonneg ρ2)
  have k3 := mul_le_mul_of_nonneg_right (kap_sound w3 V) (sq_nonneg ρ3)
  have k4 := mul_le_mul_of_nonneg_right (kap_sound w4 V) (sq_nonneg ρ4)
  have Q1 := qt_term (s12+s13+s14) (kap w1 V) q1.q2 q1.q1 q1.q0 l1 h1 L1 U1 G1
  have Q2 := qt_term (s12+s23+s24) (kap w2 V) q2.q2 q2.q1 q2.q0 l2 h2 L2 U2 G2
  have Q3 := qt_term (s13+s23+s34) (kap w3 V) q3.q2 q3.q1 q3.q0 l3 h3 L3 U3 G3
  have Q4 := qt_term (s14+s24+s34) (kap w4 V) q4.q2 q4.q1 q4.q0 l4 h4 L4 U4 G4
  have K' : ((w1:ℝ)^3*(w2:ℝ)^3*a^2)/268435456 + ((w1:ℝ)^3*(w3:ℝ)^3*b^2)/268435456 + ((w1:ℝ)^3*(w4:ℝ)^3*c^2)/268435456
      + ((w2:ℝ)^3*(w3:ℝ)^3*d^2)/268435456 + ((w2:ℝ)^3*(w4:ℝ)^3*e^2)/268435456 + ((w3:ℝ)^3*(w4:ℝ)^3*f^2)/268435456 ≤
      (kap w1 V:ℝ)*ρ1^2 + (kap w2 V:ℝ)*ρ2^2 + (kap w3 V:ℝ)*ρ3^2 + (kap w4 V:ℝ)*ρ4^2 := by
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add k1 k2) k3) k4)
    have := div_le_div_of_nonneg_right K (show (0:ℝ) ≤ 268435456 by norm_num)
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have ex : ∀ i1 i2 i3 i4 i5 i6 m1 m2 m3 m4 : Int, ∀ N : Nat,
      ((t0 + i1 + i2 + i3 + i4 + i5 + i6 + (N : Nat) + m1 + m2 + m3 + m4 : Int) : ℝ) =
      t0 + i1 + i2 + i3 + i4 + i5 + i6 + N + m1 + m2 + m3 + m4 := by intros; push_cast; ring
  unfold core2
  rw [ex]
  have eN : (((s12+s13+s14+s23+s24+s34)*n : Nat) : ℝ) = (s12+s13+s14+s23+s24+s34)*n := by push_cast; ring
  rw [eN]
  push_cast at Q1 Q2 Q3 Q4 ⊢
  linarith only [P12, P13, P14, P23, P24, P34, Q1, Q2, Q3, Q4, K']
end HeFour
end

section
namespace HeFour

def QT.ok (g : ℝ → ℝ) : QT → Nat → Nat → Prop
  | .lf a b c, l, h => ∀ ρ : ℝ, (l:ℝ) ≤ ρ → ρ ≤ h → (a:ℝ) * ρ^2 + b * ρ + c ≤ g ρ
  | .nd a b c m u v, l, h => (∀ ρ : ℝ, (l:ℝ) ≤ ρ → ρ ≤ h → (a:ℝ) * ρ^2 + b * ρ + c ≤ g ρ) ∧ u.ok g l m ∧ v.ok g m h
lemma QT.ok.top {g : ℝ → ℝ} {q : QT} {l h : Nat} (H : q.ok g l h) {ρ : ℝ} (h1 : (l:ℝ) ≤ ρ) (h2 : ρ ≤ h) :
    (q.q2:ℝ) * ρ^2 + q.q1 * ρ + q.q0 ≤ g ρ := by
  cases q with
  | lf a b c => exact H ρ h1 h2
  | nd a b c m u v => exact H.1 ρ h1 h2

noncomputable def Fi (ρ1 ρ2 ρ3 ρ4 : ℝ) : ℝ := (1/ρ1^2 + 1/ρ2^2 + 1/ρ3^2 + 1/ρ4^2)⁻¹
noncomputable def Bi (ρ1 ρ2 ρ3 ρ4 : ℝ) : ℝ := 1/ρ1 + 1/ρ2 + 1/ρ3 + 1/ρ4
noncomputable def tR (ρ1 ρ2 ρ3 ρ4 : ℝ) : ℝ :=
  1308418837053 + 134217728/5 * Fi ρ1 ρ2 ρ3 ρ4 * (2.745 - 128 * Bi ρ1 ρ2 ρ3 ρ4)
noncomputable def bR (ρ1 ρ2 ρ3 ρ4 : ℝ) : ℝ := 8192 + Fi ρ1 ρ2 ρ3 ρ4 / 5

section
variable {ρ1 ρ2 ρ3 ρ4 : ℝ} (p1 : 0 < ρ1) (p2 : 0 < ρ2) (p3 : 0 < ρ3) (p4 : 0 < ρ4)
include p1 p2 p3 p4
lemma Fi_pos : 0 < Fi ρ1 ρ2 ρ3 ρ4 := by unfold Fi; positivity
lemma Fi_le : Fi ρ1 ρ2 ρ3 ρ4 ≤ ρ1^2 := by
  unfold Fi
  rw [inv_le_comm₀ (by positivity) (by positivity), ← one_div]
  have : 0 < 1/ρ2^2 + 1/ρ3^2 + 1/ρ4^2 := by positivity
  linarith
lemma FiBi : Fi ρ1 ρ2 ρ3 ρ4 * Bi ρ1 ρ2 ρ3 ρ4 ≤ 2 * ρ1 := by
  have h0 := Fi_pos p1 p2 p3 p4
  have h1 := Fi_le p1 p2 p3 p4
  have hB : 0 < Bi ρ1 ρ2 ρ3 ρ4 := by unfold Bi; positivity
  have h2 : (Bi ρ1 ρ2 ρ3 ρ4)^2 ≤ 4 * (Fi ρ1 ρ2 ρ3 ρ4)⁻¹ := by
    unfold Bi Fi; rw [inv_inv]
    have e : ∀ x : ℝ, 1/x^2 = (1/x)^2 := fun x => by rw [div_pow, one_pow]
    rw [e, e, e, e]
    nlinarith [sq_nonneg (1/ρ1-1/ρ2), sq_nonneg (1/ρ1-1/ρ3), sq_nonneg (1/ρ1-1/ρ4), sq_nonneg (1/ρ2-1/ρ3),
      sq_nonneg (1/ρ2-1/ρ4), sq_nonneg (1/ρ3-1/ρ4)]
  refine le_of_sq_le_sq ?_ (by positivity)
  set F := Fi ρ1 ρ2 ρ3 ρ4
  calc (F * Bi ρ1 ρ2 ρ3 ρ4)^2 = F^2 * (Bi ρ1 ρ2 ρ3 ρ4)^2 := by ring
    _ ≤ F^2 * (4 * F⁻¹) := by gcongr
    _ = 4 * F := by field_simp
    _ ≤ (2*ρ1)^2 := by linarith

lemma plo_le {l1 l2 l3 l4 : Nat} (a1 : 0 < l1) (a2 : 0 < l2) (a3 : 0 < l3) (a4 : 0 < l4)
    (L1 : (l1:ℝ) ≤ ρ1) (L2 : (l2:ℝ) ≤ ρ2) (L3 : (l3:ℝ) ≤ ρ3) (L4 : (l4:ℝ) ≤ ρ4) :
    (plo l1 l2 l3 l4 : ℝ) ≤ Fi ρ1 ρ2 ρ3 ρ4 := by
  unfold plo Fi
  refine (div_le' _ _).trans ?_
  have key : ∀ {l : Nat} {ρ : ℝ}, 0 < l → (l:ℝ) ≤ ρ → 1099511627776 * (1/ρ^2) ≤ (cdiv 1099511627776 (l*l) : ℝ) := by
    intro l ρ h0 h
    have hl : (0:ℝ) < l := by exact_mod_cast h0
    refine le_trans ?_ (le_cdiv 1099511627776 (l*l) (by positivity))
    push_cast
    rw [mul_one_div, ← sq]; gcongr
  have k1 := key a1 L1
  have k2 := key a2 L2
  have k3 := key a3 L3
  have k4 := key a4 L4
  have S : 0 < 1/ρ1^2 + 1/ρ2^2 + 1/ρ3^2 + 1/ρ4^2 := by positivity
  push_cast
  rw [div_le_iff₀ (by linarith), ← div_eq_inv_mul, le_div_iff₀ S]
  linarith

lemma le_phiU {h1 h2 h3 h4 : Nat} (U1 : ρ1 ≤ h1) (U2 : ρ2 ≤ h2) (U3 : ρ3 ≤ h3) (U4 : ρ4 ≤ h4)
    (b1 : h1 ≤ 8192) : Fi ρ1 ρ2 ρ3 ρ4 ≤ (phiU h1 h2 h3 h4 : ℝ) := by
  unfold phiU Fi
  have q1 : (0:ℝ) < h1 := p1.trans_le U1
  have q1' : 0 < h1 := by exact_mod_cast q1
  have hD : 0 < 1099511627776/(h1*h1) := Nat.div_pos (by nlinarith) (by positivity)
  have hS : 0 < 1099511627776/(h1*h1) + 1099511627776/(h2*h2) + 1099511627776/(h3*h3) + 1099511627776/(h4*h4) :=
    lt_of_lt_of_le hD (by rw [add_assoc, add_assoc]; exact Nat.le_add_right _ _)
  refine le_trans ?_ (le_cdiv _ _ hS)
  have key : ∀ {h : Nat} {ρ : ℝ}, 0 < ρ → ρ ≤ h → ((1099511627776/(h*h) : Nat) : ℝ) ≤ 1099511627776 * (1/ρ^2) := by
    intro h ρ h0 hh
    refine (div_le' _ _).trans ?_
    push_cast
    rw [mul_one_div, ← sq]; gcongr
  have k1 := key p1 U1
  have k2 := key p2 U2
  have k3 := key p3 U3
  have k4 := key p4 U4
  have S : 0 < 1/ρ1^2 + 1/ρ2^2 + 1/ρ3^2 + 1/ρ4^2 := by positivity
  have hD' : (0:ℝ) < ((1099511627776/(h1*h1) + 1099511627776/(h2*h2) + 1099511627776/(h3*h3) + 1099511627776/(h4*h4) : Nat) : ℝ) := by
    exact_mod_cast hS
  rw [le_div_iff₀ hD', ← div_eq_inv_mul, div_le_iff₀ S]
  push_cast at k1 k2 k3 k4 ⊢
  linarith

lemma br_le {l1 l2 l3 l4 : Nat} (a1 : 0 < l1) (a2 : 0 < l2) (a3 : 0 < l3) (a4 : 0 < l4)
    (L1 : (l1:ℝ) ≤ ρ1) (L2 : (l2:ℝ) ≤ ρ2) (L3 : (l3:ℝ) ≤ ρ3) (L4 : (l4:ℝ) ≤ ρ4) :
    ((br l1 l2 l3 l4 : Int) : ℝ) ≤ 8388608 * (2.745 - 128 * Bi ρ1 ρ2 ρ3 ρ4) := by
  have key : ∀ {l : Nat} {ρ : ℝ}, 0 < l → (l:ℝ) ≤ ρ → 1073741824 * (1/ρ) ≤ (cdiv 1073741824 l : ℝ) := by
    intro l ρ h0 h
    have hl : (0:ℝ) < l := by exact_mod_cast h0
    refine le_trans ?_ (le_cdiv 1073741824 l h0)
    push_cast
    rw [mul_one_div]; gcongr
  have k1 := key a1 L1
  have k2 := key a2 L2
  have k3 := key a3 L3
  have k4 := key a4 L4
  unfold br Bi
  push_cast
  linarith

lemma bcon_le {l1 l2 l3 l4 : Nat} (o1 : l1 ≤ l2) (o2 : l2 ≤ l3) (o3 : l3 ≤ l4)
    (L1 : (l1:ℝ) ≤ ρ1) (L2 : (l2:ℝ) ≤ ρ2) (L3 : (l3:ℝ) ≤ ρ3) (L4 : (l4:ℝ) ≤ ρ4) :
    (bcon l1 l2 l3 l4 : ℝ) ≤ bR ρ1 ρ2 ρ3 ρ4 := by
  have h0 := Fi_pos p1 p2 p3 p4
  unfold bcon bR
  cases h : Nat.beq l1 0
  · have h' : l1 ≠ 0 := fun e => by rw [e] at h; exact Bool.noConfusion h
    have := plo_le p1 p2 p3 p4 (l1 := l1) (l2 := l2) (l3 := l3) (l4 := l4) (by omega) (by omega) (by omega) (by omega) L1 L2 L3 L4
    have h2 := div_le' (plo l1 l2 l3 l4) 5
    simp only [cond_false]
    push_cast at h2 ⊢
    linarith
  · simp only [cond_true]; push_cast; linarith

lemma tcon_le {l1 l2 l3 l4 h1 h2 h3 h4 : Nat} (o1 : l1 ≤ l2) (o2 : l2 ≤ l3) (o3 : l3 ≤ l4)
    (L1 : (l1:ℝ) ≤ ρ1) (L2 : (l2:ℝ) ≤ ρ2) (L3 : (l3:ℝ) ≤ ρ3) (L4 : (l4:ℝ) ≤ ρ4)
    (U1 : ρ1 ≤ h1) (U2 : ρ2 ≤ h2) (U3 : ρ3 ≤ h3) (U4 : ρ4 ≤ h4) (b1 : h1 ≤ 8192) :
    ((tcon l1 l2 l3 l4 h1 h2 h3 h4 : Int) : ℝ) ≤ tR ρ1 ρ2 ρ3 ρ4 := by
  have h0 := Fi_pos p1 p2 p3 p4
  unfold tcon tR
  cases h : Nat.beq l1 0
  · have h' : l1 ≠ 0 := fun e => by rw [e] at h; exact Bool.noConfusion h
    have B := br_le p1 p2 p3 p4 (l1 := l1) (l2 := l2) (l3 := l3) (l4 := l4) (by omega) (by omega) (by omega) (by omega) L1 L2 L3 L4
    set X := (2.745 - 128 * Bi ρ1 ρ2 ρ3 ρ4 : ℝ)
    set F := Fi ρ1 ρ2 ρ3 ρ4
    set r := br l1 l2 l3 l4
    have e : 16/5 * F * (r:ℝ) ≤ 134217728/5 * F * X := by nlinarith [mul_le_mul_of_nonneg_left B h0.le]
    cases hh : ile 0 r
    · have hr : ¬ 0 ≤ r := fun h' => by rw [ile_iff.2 h'] at hh; exact Bool.noConfusion hh
      simp only [cond_false]
      have P := le_phiU p1 p2 p3 p4 U1 U2 U3 U4 b1
      have c := le_cdiv ((-r).toNat * phiU h1 h2 h3 h4 * 16) 5 (by norm_num)
      have en : (((-r).toNat : Nat) : ℝ) = -(r:ℝ) := by
        have : (((-r).toNat : Nat) : Int) = -r := Int.toNat_of_nonneg (by omega)
        exact_mod_cast congrArg (Int.cast (R := ℝ)) this
      have hr' : (0:ℝ) ≤ -(r:ℝ) := by rw [← en]; exact Nat.cast_nonneg _
      have m := mul_le_mul_of_nonneg_left P hr'
      rw [Nat.cast_mul, Nat.cast_mul, en] at c
      simp only [CON]
      push_cast at c ⊢
      try rw [en] at c
      nlinarith
    · have hr : 0 ≤ r := ile_iff.1 hh
      simp only [cond_false, cond_true]
      have P := plo_le p1 p2 p3 p4 (l1 := l1) (l2 := l2) (l3 := l3) (l4 := l4) (by omega) (by omega) (by omega) (by omega) L1 L2 L3 L4
      have c := div_le' (r.toNat * plo l1 l2 l3 l4 * 16) 5
      have en : ((r.toNat : Nat) : ℝ) = (r:ℝ) := by
        have : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg hr
        exact_mod_cast congrArg (Int.cast (R := ℝ)) this
      have hr' : (0:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
      have m := mul_le_mul_of_nonneg_left P hr'
      rw [Nat.cast_mul, Nat.cast_mul, en] at c
      rw [Int.cast_add, Int.cast_natCast]
      have hC : ((CON : Int) : ℝ) = 1308418837053 := by simp [CON]
      rw [hC]
      generalize ((r.toNat * plo l1 l2 l3 l4 * 16 / 5 : Nat) : ℝ) = N at c ⊢
      norm_num at c
      nlinarith
  · simp only [cond_true]
    have c := le_cdiv (34359738368 * h1) 5 (by norm_num)
    have f := FiBi p1 p2 p3 p4
    push_cast at c ⊢
    simp only [CON]; push_cast
    nlinarith
end

noncomputable def Val (md : Bool) (g1 g2 g3 g4 : ℝ → ℝ) (ρ1 ρ2 ρ3 ρ4 a b c d e f : ℝ) : ℝ :=
  (cond md (tR ρ1 ρ2 ρ3 ρ4) 0) + 8589934592 * ((ρ1^2+ρ2^2+cond md (bR ρ1 ρ2 ρ3 ρ4) 0)/a
      + (ρ1^2+ρ3^2+cond md (bR ρ1 ρ2 ρ3 ρ4) 0)/b + (ρ1^2+ρ4^2+cond md (bR ρ1 ρ2 ρ3 ρ4) 0)/c
      + (ρ2^2+ρ3^2+cond md (bR ρ1 ρ2 ρ3 ρ4) 0)/d + (ρ2^2+ρ4^2+cond md (bR ρ1 ρ2 ρ3 ρ4) 0)/e
      + (ρ3^2+ρ4^2+cond md (bR ρ1 ρ2 ρ3 ρ4) 0)/f)
    + (g1 ρ1+g2 ρ2+g3 ρ3+g4 ρ4) - 17179869184 * (ρ1+ρ2+ρ3+ρ4)

lemma nmin_leb (a b : Nat) : nmin a b ≤ b := by
  unfold nmin; cases h : Nat.ble a b
  · simp
  · simpa using nble.1 h
lemma nmin_lt {a b : Nat} {x : ℝ} (h1 : x < a) (h2 : x < b) : x < (nmin a b : Nat) := by
  rcases nmin_or a b with h | h <;> rw [h] <;> assumption
lemma nmax_leR {a b : Nat} {x : ℝ} (h1 : (a:ℝ) ≤ x) (h2 : (b:ℝ) ≤ x) : ((nmax a b : Nat):ℝ) ≤ x := by
  rcases nmax_or a b with h | h <;> rw [h] <;> assumption

section
variable {g1 g2 g3 g4 : ℝ → ℝ} {ρ1 ρ2 ρ3 ρ4 a b c d e f : ℝ}
variable (H : Cfg ρ1 ρ2 ρ3 ρ4 a b c d e f)
include H
set_option maxHeartbeats 1600000 in
lemma leaf_sound {md : Bool} {l1 h1 l2 h2 l3 h3 l4 h4 : Nat} {q1 q2 q3 q4 : QT} {w1 w2 w3 w4 : Nat}
    (C : leaf md l1 h1 l2 h2 l3 h3 l4 h4 q1 q2 q3 q4 w1 w2 w3 w4 = true)
    (O1 : q1.ok g1 l1 h1) (O2 : q2.ok g2 l2 h2) (O3 : q3.ok g3 l3 h3) (O4 : q4.ok g4 l4 h4)
    (L1 : (l1:ℝ) ≤ ρ1) (U1 : ρ1 < h1) (L2 : (l2:ℝ) ≤ ρ2) (U2 : ρ2 < h2)
    (L3 : (l3:ℝ) ≤ ρ3) (U3 : ρ3 < h3) (L4 : (l4:ℝ) ≤ ρ4) (U4 : ρ4 < h4) :
    0 ≤ Val md g1 g2 g3 g4 ρ1 ρ2 ρ3 ρ4 a b c d e f := by
  have r2 : 0 < ρ2 := H.p1.trans_le H.h12
  have r3 : 0 < ρ3 := r2.trans_le H.h23
  have r4 : 0 < ρ4 := r3.trans_le H.h34
  have G1 := O1.top L1 U1.le
  have G2 := O2.top L2 U2.le
  have G3 := O3.top L3 U3.le
  have G4 := O4.top L4 U4.le
  unfold leaf at C
  have M2 : ((nmax l1 l2 : Nat):ℝ) ≤ ρ2 := nmax_leR (L1.trans H.h12) L2
  have M3 : ((nmax (nmax l1 l2) l3 : Nat):ℝ) ≤ ρ3 := nmax_leR (M2.trans H.h23) L3
  have M4 : ((nmax (nmax (nmax l1 l2) l3) l4 : Nat):ℝ) ≤ ρ4 := nmax_leR (M3.trans H.h34) L4
  have N3 : ρ3 < ((nmin h3 h4 : Nat):ℝ) := nmin_lt U3 (H.h34.trans_lt U4)
  have N2 : ρ2 < ((nmin h2 (nmin h3 h4) : Nat):ℝ) := nmin_lt U2 (H.h23.trans_lt N3)
  have N1 : ρ1 < ((nmin h1 (nmin h2 (nmin h3 h4)) : Nat):ℝ) := nmin_lt U1 (H.h12.trans_lt N2)
  have o1 := (le_nmax l1 l2).1
  have o2 := (le_nmax (nmax l1 l2) l3).1
  have o3 := (le_nmax (nmax (nmax l1 l2) l3) l4).1
  have o4 : nmin h1 (nmin h2 (nmin h3 h4)) ≤ h4 := (nmin_leb _ _).trans ((nmin_leb _ _).trans (nmin_leb _ _))
  generalize nmax l1 l2 = m2 at *
  generalize nmax m2 l3 = m3 at *
  generalize nmax m3 l4 = m4 at *
  generalize nmin h3 h4 = k3 at *
  generalize nmin h2 k3 = k2 at *
  generalize nmin h1 k2 = k1 at *
  have c1 : l1 ≤ k1 := by exact_mod_cast (L1.trans N1.le)
  have c2 : m2 ≤ k2 := by exact_mod_cast (M2.trans N2.le)
  have c3 : m3 ≤ k3 := by exact_mod_cast (M3.trans N3.le)
  have c4 : m4 ≤ h4 := by exact_mod_cast (M4.trans U4.le)
  unfold leaf3 at C
  rw [nble.2 c1, nble.2 c2, nble.2 c3, nble.2 c4] at C
  simp only [Bool.and_true, cond_true, Bool.and_eq_true] at C
  obtain ⟨C0, C⟩ := C
  have C0 := nble.1 C0
  have C := ile_iff.1 C
  unfold core at C
  have C' := (Int.cast_le (R := ℝ)).2 C
  rw [Int.cast_zero] at C'
  refine C'.trans ?_
  cases md
  · refine (core2_sound H L1 N1.le M2 N2.le M3 N3.le M4 U4.le 0 (B := 0) (by simp) 0 q1 q2 q3 q4 G1 G2 G3 G4 w1 w2 w3 w4
      _ _ _ _ _ _).trans ?_
    simp only [Val, cond_false]; push_cast; linarith
  · have hb := bcon_le H.p1 r2 r3 r4 o1 o2 o3 L1 M2 M3 M4
    have ht := tcon_le H.p1 r2 r3 r4 o1 o2 o3 L1 M2 M3 M4 N1.le N2.le N3.le U4.le (by omega : k1 ≤ 8192)
    refine (core2_sound H L1 N1.le M2 N2.le M3 N3.le M4 U4.le (bcon l1 m2 m3 m4) hb (tcon l1 m2 m3 m4 k1 k2 k3 h4)
      q1 q2 q3 q4 G1 G2 G3 G4 w1 w2 w3 w4 _ _ _ _ _ _).trans ?_
    simp only [Val, cond_true]; linarith

set_option maxHeartbeats 1600000 in
theorem chk_sound {md : Bool} (t : CT) : ∀ {l1 h1 l2 h2 l3 h3 l4 h4 : Nat} {q1 q2 q3 q4 : QT},
    chk md t l1 h1 q1 l2 h2 q2 l3 h3 q3 l4 h4 q4 = true →
    q1.ok g1 l1 h1 → q2.ok g2 l2 h2 → q3.ok g3 l3 h3 → q4.ok g4 l4 h4 →
    (l1:ℝ) ≤ ρ1 → ρ1 < h1 → (l2:ℝ) ≤ ρ2 → ρ2 < h2 → (l3:ℝ) ≤ ρ3 → ρ3 < h3 → (l4:ℝ) ≤ ρ4 → ρ4 < h4 →
    0 ≤ Val md g1 g2 g3 g4 ρ1 ρ2 ρ3 ρ4 a b c d e f := by
  induction t with
  | N =>
    intro l1 h1 l2 h2 l3 h3 l4 h4 q1 q2 q3 q4 C _ _ _ _ L1 U1 L2 U2 L3 U3 L4 U4
    exfalso
    simp only [chk, Bool.or_eq_true, nble] at C
    have := H.h12
    have := H.h23
    have := H.h34
    rcases C with (C | C) | C
    · have : (h2:ℝ) ≤ l1 := by exact_mod_cast C
      linarith
    · have : (h3:ℝ) ≤ l2 := by exact_mod_cast C
      linarith
    · have : (h4:ℝ) ≤ l3 := by exact_mod_cast C
      linarith
  | L a b c d =>
    intro l1 h1 l2 h2 l3 h3 l4 h4 q1 q2 q3 q4 C O1 O2 O3 O4 L1 U1 L2 U2 L3 U3 L4 U4
    exact leaf_sound H (by simpa only [chk, leafF_eq] using C) O1 O2 O3 O4 L1 U1 L2 U2 L3 U3 L4 U4
  | S i x y ihx ihy =>
    intro l1 h1 l2 h2 l3 h3 l4 h4 q1 q2 q3 q4 C O1 O2 O3 O4 L1 U1 L2 U2 L3 U3 L4 U4
    match i with
    | 0 =>
      cases q1 with
      | lf => simp [chk] at C
      | nd _ _ _ m u v =>
        simp only [chk, Bool.and_eq_true] at C
        rcases lt_or_ge ρ1 m with h | h
        · exact ihx C.1 O1.2.1 O2 O3 O4 L1 h L2 U2 L3 U3 L4 U4
        · exact ihy C.2 O1.2.2 O2 O3 O4 h U1 L2 U2 L3 U3 L4 U4
    | 1 =>
      cases q2 with
      | lf => simp [chk] at C
      | nd _ _ _ m u v =>
        simp only [chk, Bool.and_eq_true] at C
        rcases lt_or_ge ρ2 m with h | h
        · exact ihx C.1 O1 O2.2.1 O3 O4 L1 U1 L2 h L3 U3 L4 U4
        · exact ihy C.2 O1 O2.2.2 O3 O4 L1 U1 h U2 L3 U3 L4 U4
    | 2 =>
      cases q3 with
      | lf => simp [chk] at C
      | nd _ _ _ m u v =>
        simp only [chk, Bool.and_eq_true] at C
        rcases lt_or_ge ρ3 m with h | h
        · exact ihx C.1 O1 O2 O3.2.1 O4 L1 U1 L2 U2 L3 h L4 U4
        · exact ihy C.2 O1 O2 O3.2.2 O4 L1 U1 L2 U2 h U3 L4 U4
    | 3 =>
      cases q4 with
      | lf => simp [chk] at C
      | nd _ _ _ m u v =>
        simp only [chk, Bool.and_eq_true] at C
        rcases lt_or_ge ρ4 m with h | h
        · exact ihx C.1 O1 O2 O3 O4.2.1 L1 U1 L2 U2 L3 U3 L4 h
        · exact ihy C.2 O1 O2 O3 O4.2.2 L1 U1 L2 U2 L3 U3 h U4
    | (n+4) => simp [chk] at C
end
end HeFour
end

section
namespace HeFour
/-! polynomials with integer coefficients (ascending), and a kernel-friendly positivity test -/
def pev (p : List Int) (x : ℝ) : ℝ := p.foldr (fun c a => (c:ℝ) + x * a) 0
@[simp] lemma pev_nil (x : ℝ) : pev [] x = 0 := rfl
@[simp] lemma pev_cons (c : Int) (p : List Int) (x : ℝ) : pev (c :: p) x = c + x * pev p x := rfl
def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q
def psm (k : Int) : List Int → List Int
  | [] => []
  | a :: p => (k * a) :: psm k p
def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => padd (psm a q) (0 :: pmul p q)
def psh (a : Int) : List Int → List Int
  | [] => []
  | c :: p => padd (c :: psh a p) (psm a (psh a p))
def plw (w : Int) : List Int → Int
  | [] => 0
  | c :: p => c + imin 0 (w * plw w p)
def pall : List Int → Bool
  | [] => true
  | c :: p => ile 0 c && pall p
def pnn : Nat → Nat → Nat → List Int → Bool
  | 0, _, _, _ => false
  | f + 1, l, h, p => ile 0 (plw (h - l : Int) (psh l p)) ||
      (pnn f l ((l + h) / 2) p && pnn f ((l + h) / 2) h p)

lemma pev_add : ∀ (p q : List Int) (x : ℝ), pev (padd p q) x = pev p x + pev q x
  | [], q, x => by simp [padd]
  | a :: p, [], x => by simp [padd]
  | a :: p, b :: q, x => by simp [padd, pev_add p q x]; ring
lemma pev_sm (k : Int) : ∀ (p : List Int) (x : ℝ), pev (psm k p) x = k * pev p x
  | [], x => by simp [psm]
  | a :: p, x => by simp [psm, pev_sm k p x]; ring
lemma pev_mul : ∀ (p q : List Int) (x : ℝ), pev (pmul p q) x = pev p x * pev q x
  | [], q, x => by simp [pmul]
  | a :: p, q, x => by simp [pmul, pev_add, pev_sm, pev_mul p q x]; ring
lemma pev_sh (a : Int) : ∀ (p : List Int) (x : ℝ), pev (psh a p) x = pev p (a + x)
  | [], x => by simp [psh]
  | c :: p, x => by simp [psh, pev_add, pev_sm, pev_sh a p x]; ring
lemma plw_le {w : Int} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ w) : ∀ p : List Int, (plw w p : ℝ) ≤ pev p x
  | [] => by simp [plw]
  | c :: p => by
    have ih := plw_le h0 h1 p
    obtain ⟨i1, i2⟩ := imin_le 0 (w * plw w p)
    have j1 := (Int.cast_le (R := ℝ)).2 i1
    have j2 := (Int.cast_le (R := ℝ)).2 i2
    simp only [plw, pev_cons]
    push_cast at j1 j2 ⊢
    have := mul_le_mul_of_nonneg_left ih h0
    rcases le_total 0 (plw w p : ℝ) with h | h
    · have : 0 ≤ x * (plw w p : ℝ) := mul_nonneg h0 h
      linarith
    · have : (w:ℝ) * plw w p ≤ x * plw w p := mul_le_mul_of_nonpos_right h1 h
      linarith
lemma pall_nn {x : ℝ} (h0 : 0 ≤ x) : ∀ p : List Int, pall p = true → 0 ≤ pev p x
  | [], _ => by simp
  | c :: p, h => by
    simp only [pall, Bool.and_eq_true] at h
    have h1 : (0:ℝ) ≤ c := by exact_mod_cast ile_iff.1 h.1
    have := pall_nn h0 p h.2
    simp only [pev_cons]; positivity
lemma pnn_sound : ∀ (f l h : Nat) (p : List Int), pnn f l h p = true → ∀ x : ℝ, (l:ℝ) ≤ x → x ≤ h → 0 ≤ pev p x
  | 0, _, _, _, H => by simp [pnn] at H
  | f + 1, l, h, p, H => by
    intro x h0 h1
    simp only [pnn, Bool.or_eq_true, Bool.and_eq_true] at H
    rcases H with H | ⟨H1, H2⟩
    · have := plw_le (w := (h - l : Int)) (x := x - l) (by linarith) (by push_cast; linarith) (psh l p)
      rw [pev_sh] at this
      have e : ((l:Int):ℝ) + (x - l) = x := by push_cast; ring
      rw [e] at this
      exact le_trans (by exact_mod_cast ile_iff.1 H) this
    · rcases le_total x (((l + h) / 2 : Nat) : ℝ) with h2 | h2
      · exact pnn_sound f _ _ p H1 x h0 h2
      · exact pnn_sound f _ _ p H2 x h2 h1
lemma pinf_sound (a : Int) (p : List Int) (H : pall (psh a p) = true) {x : ℝ} (h : (a:ℝ) ≤ x) : 0 ≤ pev p x := by
  have := pall_nn (x := x - a) (by linarith) _ H
  rwa [pev_sh, add_sub_cancel] at this

/-! the screened one-electron potential `q` -/
noncomputable def Dq (r : ℝ) : ℝ := 107*r^4 + 840*r^3 + 2010*r^2 + 2010*r + 1000
noncomputable def Nq (r : ℝ) : ℝ := 1144900*r^8 + 6795249*r^7 + 10740660*r^6 + 45319740*r^5 + 342390940*r^4
  + 991794900*r^3 + 1385465200*r^2 + 915080100*r + 205020000
noncomputable def qR (r : ℝ) : ℝ := -(Nq r) / (50 * Dq r ^ 2)
lemma Dq_pos {r : ℝ} (h : 0 ≤ r) : 0 < Dq r := by unfold Dq; positivity
/-- in units `1/64` and `2^-39` -/
noncomputable def gq (ρ : ℝ) : ℝ := 549755813888 * qR (ρ / 64)
def Dh : List Int := [16777216000, 526909440, 8232960, 53760, 107]
def Nh : List Int := [57707999725218693120000, 4024564841185699430400, 95208443579937587200, 1064931664959897600, 5744366756823040, 11880297922560, 43993743360, 434895936, 1144900]
def D2 : List Int := pmul Dh Dh
/-- `2^39 q - quadratic`, cleared of denominators -/
def lfp (a b c : Int) : List Int := padd (psm (-549755813888) Nh) (psm (-50) (pmul [c, b, a] D2))
def qdf (u : QT) (a b c : Int) (l h : Nat) : Bool := ile 0 (qmin (u.q2 - a) (u.q1 - b) (u.q0 - c) l h)
def okq : QT → Nat → Nat → Bool
  | .lf a b c, l, h => pnn 14 l h (lfp a b c)
  | .nd a b c m u v, l, h => qdf u a b c l m && qdf v a b c m h && okq u l m && okq v m h

lemma lfp_sound {a b c : Int} {x : ℝ} (hx : 0 ≤ x) (H : 0 ≤ pev (lfp a b c) x) : (a:ℝ) * x^2 + b * x + c ≤ gq x := by
  have hD := Dq_pos (r := x / 64) (by positivity)
  have e1 : pev Dh x = 16777216 * Dq (x/64) := by simp [Dh, Dq]; ring
  have e2 : pev Nh x = 281474976710656 * Nq (x/64) := by simp [Nh, Nq]; ring
  have e3 : pev (lfp a b c) x = -549755813888 * (281474976710656 * Nq (x/64)) - 50 * ((a:ℝ) * x^2 + b * x + c) * (16777216 * Dq (x/64))^2 := by
    simp only [lfp, D2, pev_add, pev_sm, pev_mul, e1, e2]; simp; ring
  rw [e3] at H
  unfold gq qR
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith
lemma okq_top : ∀ (q : QT) (l h : Nat), okq q l h = true → ∀ ρ : ℝ, (l:ℝ) ≤ ρ → ρ ≤ h →
    (q.q2:ℝ) * ρ^2 + q.q1 * ρ + q.q0 ≤ gq ρ
  | .lf a b c, l, h, H => fun ρ h1 h2 =>
    lfp_sound ((Nat.cast_nonneg l).trans h1) (pnn_sound _ _ _ _ (by simpa only [okq, QT.q2, QT.q1, QT.q0] using H) ρ h1 h2)
  | .nd a b c m u v, l, h, H => fun ρ h1 h2 => by
    simp only [okq, Bool.and_eq_true] at H
    obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := H
    simp only [QT.q2, QT.q1, QT.q0]
    rcases le_total ρ m with h3 | h3
    · have a1 := okq_top u l m H3 ρ h1 h3
      have a3 := qmin_sound (u.q2 - a) (u.q1 - b) (u.q0 - c) l m h1 h3
      have a2 := (Int.cast_le (R := ℝ)).2 (ile_iff.1 H1)
      push_cast at a2 a3
      nlinarith
    · have a1 := okq_top v m h H4 ρ h3 h2
      have a3 := qmin_sound (v.q2 - a) (v.q1 - b) (v.q0 - c) m h h3 h2
      have a2 := (Int.cast_le (R := ℝ)).2 (ile_iff.1 H2)
      push_cast at a2 a3
      nlinarith
lemma okq_ok : ∀ (q : QT) (l h : Nat), okq q l h = true → q.ok gq l h
  | .lf a b c, l, h, H => okq_top _ _ _ H
  | .nd a b c m u v, l, h, H => by
    have H' := H
    simp only [okq, Bool.and_eq_true] at H'
    exact ⟨okq_top _ _ _ H, okq_ok u l m H'.1.2, okq_ok v m h H'.2⟩
end HeFour
end

section
namespace HeFour
def q255 : QT := .lf 0 (-28008448) (-868236046336)
def q254 : QT := .lf 0 (-30466048) (-858609672192)
def q253 : QT := .lf 0 (-33132544) (-848632438784)
def q252 : QT := .lf 0 (-36020224) (-838317543424)
def q251 : QT := .lf 0 (-39145472) (-827631116288)
def q250 : QT := .lf 0 (-42532864) (-816570347520)
def q249 : QT := .lf 0 (-46190592) (-805151338496)
def q248 : QT := .lf 0 (-50143232) (-793352990720)
def q247 : QT := .lf 0 (-54423552) (-781147979776)
def q246 : QT := .lf 0 (-59056128) (-768528658432)
def q245 : QT := .lf 0 (-64040960) (-755543973888)
def q244 : QT := .lf 4096 (-69419008) (-742162694144)
def q243 : QT := .lf 4096 (-75227136) (-728351166464)
def q242 : QT := .lf 4096 (-81465344) (-714167504896)
def q241 : QT := .lf 4096 (-88182784) (-699572150272)
def q240 : QT := .lf 4096 (-95412224) (-684559716352)
def q239 : QT := .lf 8192 (-103174144) (-669160828928)
def q238 : QT := .lf 8192 (-111525888) (-653322481664)
def q237 : QT := .lf 8192 (-120492032) (-637079764992)
def q236 : QT := .lf 8192 (-130084864) (-620471373824)
def q235 : QT := .lf 12288 (-140349440) (-603492122624)
def q234 : QT := .lf 12288 (-151293952) (-586192945152)
def q233 : QT := .lf 16384 (-162959360) (-568567197696)
def q232 : QT := .lf 16384 (-175452160) (-550533246976)
def q231 : QT := .lf 20480 (-188784640) (-532139524096)
def q230 : QT := .lf 24576 (-202915840) (-513518370816)
def q229 : QT := .lf 24576 (-217890816) (-494661767168)
def q228 : QT := .lf 28672 (-233762816) (-475558117376)
def q227 : QT := .lf 32768 (-250617856) (-456181907456)
def q226 : QT := .lf 36864 (-268439552) (-436605501440)
def q225 : QT := .lf 40960 (-287215616) (-416901091328)
def q224 : QT := .lf 45056 (-306905088) (-397162467328)
def q223 : QT := .lf 53248 (-327577600) (-377363300352)
def q222 : QT := .lf 57344 (-349302784) (-357484384256)
def q221 : QT := .lf 65536 (-371896320) (-337736085504)
def q220 : QT := .lf 69632 (-395419648) (-318096023552)
def q219 : QT := .lf 77824 (-419770368) (-298676928512)
def q218 : QT := .lf 86016 (-444825600) (-279586209792)
def q217 : QT := .lf 94208 (-470827008) (-260658454528)
def q216 : QT := .lf 106496 (-497442816) (-242157600768)
def q215 : QT := .lf 114688 (-524496896) (-224194334720)
def q214 : QT := .lf 126976 (-551997440) (-206758580224)
def q213 : QT := .lf 139264 (-579461120) (-190126673920)
def q212 : QT := .lf 147456 (-606851072) (-174278926336)
def q211 : QT := .lf 163840 (-634130432) (-159206182912)
def q210 : QT := .lf 176128 (-660955136) (-145053712384)
def q209 : QT := .lf 188416 (-686649344) (-132111065088)
def q208 : QT := .lf 200704 (-711049216) (-120373923840)
def q207 : QT := .lf 212992 (-733900800) (-109880369152)
def q206 : QT := .lf 225280 (-754118656) (-101017968640)
def q205 : QT := .lf 233472 (-771387392) (-93786251264)
def q204 : QT := .lf 241664 (-785387520) (-88187740160)
def q203 : QT := .lf 249856 (-794963968) (-84531724288)
def q202 : QT := .lf 253952 (-799432704) (-82897526784)
def q201 : QT := .lf 249856 (-797790208) (-83460132864)
def q200 : QT := .lf 245760 (-789053440) (-86345478144)
def q199 : QT := .lf 229376 (-771854336) (-91771432960)
def q198 : QT := .lf 208896 (-745664512) (-99659743232)
def q197 : QT := .lf 176128 (-708419584) (-110369902592)
def q196 : QT := .lf 131072 (-658505728) (-124061831168)
def q195 : QT := .lf 69632 (-593833984) (-140984930304)
def q194 : QT := .lf (-12288) (-512585728) (-161248428032)
def q193 : QT := .lf (-114688) (-414851072) (-184493486080)
def q192 : QT := .lf (-245760) (-297259008) (-211171340288)
def q191 : QT := .lf (-405504) (-157888512) (-241328558080)
def q190 : QT := .lf (-602112) 5046272 (-274958954496)
def q189 : QT := .lf (-847872) 198909952 (-313115021312)
def q188 : QT := .lf (-1155072) 428040192 (-356058017792)
def q187 : QT := .lf (-1519616) 689311744 (-402679287808)
def q186 : QT := .lf (-1953792) 984592384 (-452865400832)
def q185 : QT := .lf (-2461696) 1313878016 (-506200551424)
def q184 : QT := .lf (-3072000) 1690427392 (-564334608384)
def q183 : QT := .lf (-3801088) 2118488064 (-627252576256)
def q182 : QT := .lf (-4632576) 2584821760 (-692537307136)
def q181 : QT := .lf (-5615616) 3107749888 (-762300350464)
def q180 : QT := .lf (-6811648) 3715956736 (-839485423616)
def q179 : QT := .lf (-8159232) 4365058048 (-917770256384)
def q178 : QT := .lf (-9723904) 5083475968 (-1000266223616)
def q177 : QT := .lf (-11522048) 5868613632 (-1085935788032)
def q176 : QT := .lf (-13586432) 6726975488 (-1175068622848)
def q175 : QT := .lf (-15933440) 7652192256 (-1266317672448)
def q174 : QT := .lf (-18587648) 8648962048 (-1359865053184)
def q173 : QT := .lf (-21733376) 9769627648 (-1459644403712)
def q172 : QT := .lf (-25055232) 10892398592 (-1554571149312)
def q171 : QT := .lf (-28950528) 12144799744 (-1655214714880)
def q170 : QT := .lf (-33513472) 13532643328 (-1760754884608)
def q169 : QT := .lf (-38195200) 14881857536 (-1857975074816)
def q168 : QT := .lf (-43208704) 16255197184 (-1952006098944)
def q167 : QT := .lf (-48930816) 17741316096 (-2048558718976)
def q166 : QT := .lf (-55439360) 19341479936 (-2146921779200)
def q165 : QT := .lf (-62251008) 20924358656 (-2238837448704)
def q164 : QT := .lf (-69259264) 22465445888 (-2323568275456)
def q163 : QT := .lf (-76972032) 24069058560 (-2406929428480)
def q162 : QT := .lf (-84643840) 25575223296 (-2480853790720)
def q161 : QT := .lf (-92082176) 26958057472 (-2545146212352)
def q160 : QT := .lf (-99860480) 28326821888 (-2605367721984)
def q159 : QT := .lf (-107819008) 29647937536 (-2660197085184)
def q158 : QT := .lf (-115691520) 30876540928 (-2708125683712)
def q157 : QT := .lf (-122384384) 31856353280 (-2743997394944)
def q156 : QT := .lf (-127623168) 32580161536 (-2768987963392)
def q155 : QT := .lf (-131743744) 33116663808 (-2786452475904)
def q154 : QT := .lf (-134144000) 33410490368 (-2795453861888)
def q153 : QT := .lf (-133988352) 33394606080 (-2795054891008)
def q152 : QT := .lf (-130953216) 33073643520 (-2786564730880)
def q151 : QT := .lf (-125366272) 32516407296 (-2772668588032)
def q150 : QT := .lf (-114216960) 31475601408 (-2748377792512)
def q149 : QT := .lf (-96940032) 29987008512 (-2716312969216)
def q148 : QT := .lf (-75575296) 28281069568 (-2682253893632)
def q147 : QT := .lf (-52195328) 26544439296 (-2650001240064)
def q146 : QT := .lf (-22388736) 24471969792 (-2613974872064)
def q145 : QT := .lf 23117824 21565059072 (-2567544688640)
def q144 : QT := .lf 70606848 18796613632 (-2527189430272)
def q143 : QT := .lf 116215808 16336080896 (-2493999067136)
def q142 : QT := .lf 169398272 13679448064 (-2460818345984)
def q141 : QT := .lf 248213504 10089025536 (-2419927474176)
def q140 : QT := .lf 341536768 6327353344 (-2382004064256)
def q139 : QT := .lf 428617728 3195994112 (-2353847058432)
def q138 : QT := .lf 501428224 840273920 (-2334787870720)
def q137 : QT := .lf 581799936 (-1538883584) (-2317182640128)
def q136 : QT := .lf 700170240 (-4612288512) (-2297224024064)
def q135 : QT := .lf 797663232 (-6791929856) (-2285034082304)
def q134 : QT := .lf 903823360 (-8873517056) (-2274832904192)
def q133 : QT := .lf 1057406976 (-11326406656) (-2265026940928)
def q132 : QT := .lf 1181655040 (-12862033920) (-2260272652288)
def q131 : QT := .lf 1268871168 (-13733531648) (-2258093830144)
def q130 : QT := .lf 1405837312 (-14776119296) (-2256113090560)
def q129 : QT := .lf 1548894208 (-15400640512) (-2255420715008)
def q128 : QT := .lf 1647394816 (-15597461504) (-2255320383488)
def q127 : QT := .nd 0 (-36179968) (-946491412480) 7830 q254 q255
def q126 : QT := .nd 0 (-42627072) (-933337280512) 7152 q252 q253
def q125 : QT := .nd 0 (-50356224) (-917838766080) 6533 q250 q251
def q124 : QT := .nd 4096 (-59297792) (-901289021440) 5968 q248 q249
def q123 : QT := .nd 4096 (-69799936) (-883643125760) 5451 q246 q247
def q122 : QT := .nd (-49152) 33132544 (-74670415872) 4979 q244 q245
def q121 : QT := .nd 12288 (-95920128) (-843772067840) 4547 q242 q243
def q120 : QT := .nd 12288 (-112230400) (-821285314560) 4153 q240 q241
def q119 : QT := .nd 20480 (-131059712) (-796962664448) 3793 q238 q239
def q118 : QT := .nd 24576 (-152498176) (-771186286592) 3463 q236 q237
def q117 : QT := .nd 32768 (-176685056) (-743963316224) 3162 q234 q235
def q116 : QT := .nd 45056 (-204705792) (-713842552832) 2888 q232 q233
def q115 : QT := .nd 0 (-174489600) (-448488013824) 2636 q230 q231
def q114 : QT := .nd 12288 (-214876160) (-449971392512) 2407 q228 q229
def q113 : QT := .nd 32768 (-258920448) (-445007884288) 2197 q226 q227
def q112 : QT := .nd 45056 (-280244224) (-461025562624) 2005 q224 q225
def q111 : QT := .nd 77824 (-357806080) (-419341725696) 1830 q222 q223
def q110 : QT := .nd 106496 (-411942912) (-397368463360) 1670 q220 q221
def q109 : QT := .nd 81920 (-432463872) (-289717506048) 1524 q218 q219
def q108 : QT := .nd 81920 (-521682944) (-171270463488) 1390 q216 q217
def q107 : QT := .nd 110592 (-556367872) (-180129329152) 1268 q214 q215
def q106 : QT := .nd 192512 (-617537536) (-223320342528) 1157 q212 q213
def q105 : QT := .nd 172032 (-650256384) (-155964444672) 1055 q210 q211
def q104 : QT := .nd 196608 (-701308928) (-129168801792) 962 q208 q209
def q103 : QT := .nd 212992 (-750669824) (-96636784640) 876 q206 q207
def q102 : QT := .nd 241664 (-781451264) (-93820473344) 799 q204 q205
def q101 : QT := .nd 229376 (-781619200) (-83939864576) 728 q202 q203
def q100 : QT := .nd 192512 (-758657024) (-85422993408) 663 q200 q201
def q99 : QT := .nd 208896 (-766812160) (-88874778624) 603 q198 q199
def q98 : QT := .nd 151552 (-686792704) (-115319324672) 549 q196 q197
def q97 : QT := .nd 32768 (-552964096) (-152871747584) 499 q194 q195
def q96 : QT := .nd (-159744) (-361963520) (-200341135360) 454 q192 q193
def q95 : QT := .nd (-507904) (-80314368) (-256632827904) 413 q190 q191
def q94 : QT := .nd (-987136) 316133376 (-338086215680) 375 q188 q189
def q93 : QT := .nd (-1728512) 832843776 (-427616915456) 340 q186 q187
def q92 : QT := .nd (-2744320) 1495568384 (-535667695616) 309 q184 q185
def q91 : QT := .nd (-4210688) 2344525824 (-658860097536) 280 q182 q183
def q90 : QT := .nd (-6238208) 3421229056 (-801975795712) 254 q180 q181
def q89 : QT := .nd (-8908800) 4717170688 (-959436148736) 230 q178 q179
def q88 : QT := .nd (-12627968) 6329569280 (-1134211469312) 208 q176 q177
def q87 : QT := .nd (-17321984) 8180101120 (-1316780265472) 188 q174 q175
def q86 : QT := .nd (-23351296) 10335166464 (-1509231009792) 169 q172 q173
def q85 : QT := .nd (-31076352) 12807548928 (-1707087769600) 152 q170 q171
def q84 : QT := .nd (-40685568) 15576023040 (-1906562211840) 137 q168 q169
def q83 : QT := .nd (-52142080) 18549878784 (-2099677339648) 123 q166 q167
def q82 : QT := .nd (-65716224) 21704368128 (-2282936545280) 110 q164 q165
def q81 : QT := .nd (-80478208) 24774180864 (-2442576506880) 98 q162 q163
def q80 : QT := .nd (-95956992) 27656634368 (-2576804372480) 88 q160 q161
def q79 : QT := .nd (-111792128) 30283169792 (-2685763125248) 78 q158 q159
def q78 : QT := .nd (-125087744) 32236220416 (-2757521661952) 69 q156 q157
def q77 : QT := .nd (-133128192) 33292177408 (-2792196161536) 61 q154 q155
def q76 : QT := .nd (-132796416) 33263165440 (-2791610073088) 53 q152 q153
def q75 : QT := .nd (-119398400) 31942737920 (-2759079141376) 47 q150 q151
def q74 : QT := .nd (-86634496) 29136437248 (-2698958479360) 40 q148 q149
def q73 : QT := .nd (-35074048) 25323089920 (-2628420845568) 35 q146 q147
def q72 : QT := .nd 42221568 20401709056 (-2550046658560) 29 q144 q145
def q71 : QT := .nd 142368768 14984110080 (-2476728098816) 25 q142 q143
def q70 : QT := .nd 285913088 8471187456 (-2402827087872) 20 q140 q141
def q69 : QT := .nd 454942720 2300653568 (-2346425851904) 16 q138 q139
def q68 : QT := .nd 640245760 (-3157577728) (-2306217553920) 13 q136 q137
def q67 : QT := .nd 865898496 (-8189624320) (-2278081216512) 10 q134 q135
def q66 : QT := .nd 1102802944 (-11962380288) (-2263009648640) 6 q132 q133
def q65 : QT := .nd 1357008896 (-14481494016) (-2256722489344) 4 q130 q131
def q64 : QT := .nd 1597825024 (-15540527104) (-2255501611008) 1 q128 q129
def q63 : QT := .nd 0 (-1331200) (-1291905445888) 7483 q126 q127
def q62 : QT := .nd (-16384) (-39149568) (-356453187584) 6244 q124 q125
def q61 : QT := .nd 425984 (-4519804928) 10646883295232 5209 q122 q123
def q60 : QT := .nd 16384 (-25067520) (-1292509720576) 4346 q120 q121
def q59 : QT := .nd 8192 (-63692800) (-915556540416) 3624 q118 q119
def q58 : QT := .nd (-8192) (-125386752) (-540131311616) 3022 q116 q117
def q57 : QT := .nd (-65536) 270708736 (-1184818081792) 2519 q114 q115
def q56 : QT := .nd (-49152) 131629056 (-913237782528) 2099 q112 q113
def q55 : QT := .nd (-24576) (-80281600) (-600049889280) 1748 q110 q111
def q54 : QT := .nd 389120 (-1295171584) 298144350208 1456 q108 q109
def q53 : QT := .nd (-446464) 825958400 (-1042957529088) 1211 q106 q107
def q52 : QT := .nd 192512 (-699256832) (-128824066048) 1007 q104 q105
def q51 : QT := .nd 98304 (-519970816) (-214722162688) 837 q102 q103
def q50 : QT := .nd 385024 (-964481024) (-36742287360) 694 q100 q101
def q49 : QT := .nd 57344 (-598396928) (-136765829120) 576 q98 q99
def q48 : QT := .nd (-163840) (-357003264) (-202586603520) 476 q96 q97
def q47 : QT := .nd (-966656) 288669696 (-331289124864) 394 q94 q95
def q46 : QT := .nd (-2256896) 1187221504 (-487660630016) 324 q92 q93
def q45 : QT := .nd (-5111808) 2847358976 (-729471901696) 267 q90 q91
def q44 : QT := .nd (-10506240) 5442342912 (-1042039132160) 218 q88 q89
def q43 : QT := .nd (-20271104) 9272872960 (-1418312040448) 178 q86 q87
def q42 : QT := .nd (-35258368) 14076104704 (-1803471847424) 144 q84 q85
def q41 : QT := .nd (-58335232) 20060971008 (-2192032825344) 116 q82 q83
def q40 : QT := .nd (-87818240) 26210000896 (-2512987697152) 93 q80 q81
def q39 : QT := .nd (-117874688) 31228305408 (-2722657562624) 73 q78 q79
def q38 : QT := .nd (-133578752) 33345568768 (-2793952694272) 57 q76 q77
def q37 : QT := .nd (-105390080) 30652989440 (-2729784811520) 43 q74 q75
def q36 : QT := .nd 1785856 22811017216 (-2586100736000) 32 q72 q73
def q35 : QT := .nd 218316800 11267473408 (-2431911825408) 23 q70 q71
def q34 : QT := .nd 556085248 (-948084736) (-2320884609024) 15 q68 q69
def q33 : QT := .nd 982282240 (-10349367296) (-2268571619328) 8 q66 q67
def q32 : QT := .nd 1457111040 (-15180029952) (-2255897407488) 2 q64 q65
def q31 : QT := .nd 90112 (-1293357056) 3232398942208 6836 q62 q63
def q30 : QT := .nd (-57344) 328323072 (-1571946643456) 4758 q60 q61
def q29 : QT := .nd 131072 (-954945536) 666256900096 3309 q58 q59
def q28 : QT := .nd 32768 (-320696320) (-355248074752) 2300 q56 q57
def q27 : QT := .nd (-24576) (-121196544) (-535355637760) 1595 q54 q55
def q26 : QT := .nd 217088 (-797818880) (-60420026368) 1105 q52 q53
def q25 : QT := .nd 274432 (-857407488) (-61545082880) 762 q50 q51
def q24 : QT := .nd (-77824) (-446443520) (-180853329920) 524 q48 q49
def q23 : QT := .nd (-1413120) 632164352 (-397640216576) 357 q46 q47
def q22 : QT := .nd (-7430144) 4074049536 (-892186456064) 241 q44 q45
def q21 : QT := .nd (-26746880) 11559227392 (-1620291399680) 161 q42 q43
def q20 : QT := .nd (-71135232) 23022592000 (-2363544838144) 104 q40 q41
def q19 : QT := .nd (-126345216) 32473997312 (-2768624668672) 65 q38 q39
def q18 : QT := .nd (-64233472) 27142119424 (-2657301024768) 37 q36 q37
def q17 : QT := .nd 360271872 4989800448 (-2366065008640) 18 q34 q35
def q16 : QT := .nd 1194639360 (-13629284352) (-2258352881664) 5 q32 q33
def q15 : QT := .nd 24576 (-298106880) (-774929088512) 5704 q30 q31
def q14 : QT := .nd 49152 (-419229696) (-235299008512) 2759 q28 q29
def q13 : QT := .nd 90112 (-496852992) (-240750485504) 1328 q26 q27
def q12 : QT := .nd 188416 (-735272960) (-106329567232) 632 q24 q25
def q11 : QT := .nd (-3407872) 2049105920 (-649585876992) 294 q22 q23
def q10 : QT := .nd (-43073536) 16793739264 (-2040038006784) 130 q20 q21
def q9 : QT := .nd (-114016256) 31018594304 (-2732928352256) 50 q18 q19
def q8 : QT := .nd 676962304 (-6688866304) (-2281774116864) 11 q16 q17
def q7 : QT := .nd 36864 (-576487424) 103081082880 3969 q14 q15
def q6 : QT := .nd 139264 (-644911104) (-151000748032) 918 q12 q13
def q5 : QT := .nd (-12279808) 7472906240 (-1478713286656) 197 q10 q11
def q4 : QT := .nd 54546432 13579980800 (-2446917378048) 27 q8 q9
def q3 : QT := .nd 20480 (-440471552) (-241367478272) 1916 q6 q7
def q2 : QT := .nd (-26882048) 15015796736 (-2453246758759) 83 q4 q5
def q1 : QT := .nd (-106496) 604987392 (-2453319458816) 433 q2 q3
namespace DD
/-- a leaf, with four two-digit weights packed into one number -/
def l (n : Nat) : CT := .L (8*(n/1000000)) (8*(n/10000%100)) (8*(n/100%100)) (8*(n%100))
def A (x y : CT) : CT := .S 0 x y
def B (x y : CT) : CT := .S 1 x y
def C (x y : CT) : CT := .S 2 x y
def D (x y : CT) : CT := .S 3 x y
def c0 : CT := (C (C (D (D (A (B (C (l 88888855) (l 85875759)) (B (B (C .N (C (l 84776960) (l 83765761))) (C .N (C (l 83696961) (D .N (l 82695959))))) (C .N (D .N (B (B (B (l 83695858) (l 79665959)) (A (l 86625858) (A (l 84625858) (l 81635959)))) (A (l 83575858) (A (l 81585858) (l 79585858)))))))) (A (A (A (B .N (B (B (B (l 80806161) (C .N (l 79776062))) (C .N (C (l 79696962) (D .N (l 80695959))))) (D (l 86696977) (C .N (B (B (l 80665959) (l 79635959)) (l 75595959)))))) (B .N (B (C .N (C (l 76696962) (D .N (C (l 76696360) (l 75695858))))) (D (l 80696978) (C .N (B (B (B (l 72676161) (l 73666060)) (l 73646060)) (l 74595959))))))) (A (C (l 77777760) (C (B .N (D .N (l 73697061))) (D .N (C (B .N (B (l 73696360) (C (l 73666660) (l 72636360)))) (B .N (B (l 71685959) (B (l 71645960) (C (l 71616160) (l 71605959))))))))) (C (l 73737961) (D .N (B .N (B (C (l 69707061) (C (l 69696361) (l 69685959))) (B (B (B (A (C .N (C (l 70686361) (l 70675959))) (C .N (C (l 69676361) (l 68675960)))) (A (D (l 70676768) (D (l 70666363) (l 70666159))) (C .N (C (l 69666361) (l 68665960))))) (B (A (D (l 70666666) (D (l 70646363) (l 69646159))) (D (l 69666666) (D (l 68646363) (l 68646160)))) (A (l 71636060) (l 69646060)))) (B (l 69616060) (l 68595959))))))))) (C (l 69698161) (D .N (B .N (A (A (A (C (l 68686860) (C (C (l 68666661) (l 67646361)) (C (C (l 67636260) (l 67636160)) (C (B .N (l 68626059)) (D .N (B .N (B (l 67645858) (l 67605959)))))))) (B .N (B (B (C .N (C (l 66666361) (l 66666060))) (B (D (l 67666666) (D (l 66646363) (l 66646160))) (C .N (C (l 66636360) (l 65636060))))) (B (l 66616060) (l 65596060))))) (A (B .N (B (C .N (C (l 65636361) (l 64636060))) (B (B (l 65626060) (l 64616060)) (l 65596060)))) (B .N (B (C .N (C (l 63636361) (l 63636061))) (B (B (l 63626060) (l 63616060)) (l 63596060)))))) (A (A (B .N (D (l 64646465) (C .N (D (l 63636363) (D (l 62616161) (l 63606059)))))) (l 61606060)) (l 60606060)))))))) (D (A (D (B (l 86865947) (B (D (B (l 83776152) (C .N (l 80686154))) (B (l 82776148) (C .N (l 80706050)))) (C .N (B (D (A (l 88625852) (A (l 83635953) (l 79636054))) (B (l 79665951) (l 78635951))) (D (A (l 83575854) (A (l 81585854) (l 78585955))) (A (l 82575850) (A (l 79585851) (l 76595952)))))))) (B (l 83836042) (B (B (l 81766144) (C .N (l 77686145))) (C .N (B (l 78636046) (A (l 80585846) (A (l 78585846) (l 75595947)))))))) (A (A (D (A (D (C (l 87878747) (C (l 79696953) (B .N (B (l 78705954) (B (l 78646054) (l 74595955)))))) (B .N (B (B (l 79766249) (C .N (l 77706150))) (C .N (B (l 75636051) (l 73595952)))))) (C (l 81838347) (C (B .N (l 76696952)) (B .N (B (D (l 74686055) (l 74696051)) (B (C (l 73636353) (l 74645953)) (D (l 72605956) (l 72595952)))))))) (A (C (l 87878739) (C (l 77696945) (B .N (B (l 76695946) (B (l 73636047) (l 74595947)))))) (C (l 81818141) (C (l 74696945) (B .N (B (l 73686046) (B (l 72636047) (l 72595947)))))))) (D (B .N (B (C .N (C (l 68686853) (C (D (l 69696355) (l 68696352)) (D (l 68695955) (l 69695952))))) (C .N (B (D (B (A (l 71666155) (B (l 69686155) (l 68666156))) (A (l 71646055) (l 68636156))) (B (A (l 70656152) (l 68666152)) (A (l 70636152) (l 68636052)))) (D (A (l 70606056) (B (l 68616056) (l 68595956))) (A (l 70606053) (l 68606053))))))) (B .N (B (C .N (C (l 68686846) (l 68696047))) (C .N (B (B (l 68656147) (l 69636048)) (l 69596048))))))) (D (B .N (C .N (A (D (A (A (D (D (B .N (B (B (l 68666157) (l 68636157)) (l 67606058))) (C (l 69696955) (C (l 67646456) (C (l 67636156) (C (l 67636056) (l 66625957)))))) (D (C (l 69696954) (C (l 67646455) (C (l 67636155) (C (l 67636055) (l 67625956))))) (C (l 69696953) (C (l 66646454) (C (l 67636155) (l 66625955)))))) (D (D (B .N (B (B (l 66666157) (l 66636158)) (l 65606158))) (B .N (B (B (l 66666156) (l 65636156)) (l 65606157)))) (D (B .N (B (B (l 66666155) (l 66636156)) (l 65606156))) (B .N (B (B (l 66666154) (l 66636155)) (l 65606154)))))) (D (A (D (B .N (B (l 64646158) (l 64606158))) (B .N (B (l 64636157) (l 64606157)))) (D (C (l 65646657) (C (l 63636358) (l 63616058))) (C (l 65646656) (C (l 63636357) (l 63616057))))) (A (D (C (l 66666655) (C (l 64636356) (C (l 65636156) (l 64625956)))) (B .N (B (l 64636154) (l 64606155)))) (D (B .N (l 63616156)) (l 64616155))))) (A (A (D (D (B .N (B (B (l 68666153) (l 67636153)) (l 67606054))) (B .N (B (l 67646252) (l 67606053)))) (B .N (B (l 67646251) (l 66606051)))) (D (C (l 67676752) (C (l 65646453) (C (l 66636153) (l 65625954)))) (C (l 67676750) (C (l 65646451) (l 65626052))))) (A (D (D (B .N (B (l 64646153) (l 64606154))) (B .N (B (l 64646152) (l 64606153)))) (C (l 66666651) (C (l 64636351) (l 64616052)))) (l 63616153)))) (D (A (D (A (l 62616158) (l 61606058)) (l 62616156)) (l 60606057)) (A (l 61616153) (l 59606054)))))) (B .N (C .N (A (A (A (D (C (l 68686848) (C (l 66646449) (l 66626049))) (l 66626246)) (D (D (D (B .N (B (l 65646149) (l 65606050))) (l 65616248)) (l 66616148)) (l 66616146))) (D (l 64616150) (l 63616146))) (l 60606049))))))) (A (D (B (l 80816037) (B (l 78696339) (l 76596340))) (l 74646436)) (A (D (A (A (C (l 87878733) (C (l 76696939) (l 72646041))) (C (l 81818135) (C (l 74696939) (l 72646041)))) (C (l 76767737) (B .N (B (l 68686241) (l 68616142))))) (l 69646436)) (D (A (C (l 69697938) (B .N (l 64616142))) (l 59626243)) (l 60646437)))))) (D (D (l 64646430) (l 64646424)) (l 64646415))) (D (D .N (D (D (A (C (B (l 83874747) (B (D (l 79685354) (A (l 88704847) (A (l 85705048) (l 75695251)))) (D (B (A (l 84635253) (A (l 80635354) (l 77635455))) (A (l 82585354) (A (l 79585455) (l 76595455)))) (B (D (A (l 84635150) (A (l 81635251) (l 77635352))) (A (l 83635049) (A (l 81635149) (l 77645250)))) (A (l 80585251) (A (l 78585251) (A (l 75585352) (l 74595352)))))))) .N) (A (A (C (D (B .N (B (A (l 76695354) (l 74695454)) (B (A (l 74635455) (l 72645555)) (A (l 73595556) (l 72605556))))) (B .N (B (A (l 74695251) (l 74695251)) (B (A (l 75635251) (l 72645352)) (A (D (l 74595453) (l 73595351)) (D (l 72595453) (l 72595351))))))) .N) (B .N (B (C (D (A (l 71685455) (l 68685556)) (A (l 71685351) (l 68695352))) .N) (C (D (B (A (l 71645556) (l 68645556)) (A (l 70605556) (D (l 68605657) (l 68605555)))) (B (A (D (l 70645453) (l 70645351)) (D (l 68645454) (l 68645451))) (A (D (l 70605454) (l 70605351)) (D (l 68605554) (l 68605452))))) .N)))) (B .N (A (C (D (A (D (A (C (D (l 67625758) (B .N (l 66625757))) .N) (D (l 65625758) (C (l 65625756) .N))) (A (C (D (B .N (B (l 66645756) (l 66605756))) (B .N (B (l 67645655) (l 67605655)))) .N) (D (C (l 65625755) .N) (C (l 65625655) .N)))) (D (A (l 64625658) (l 63615658)) (A (D (l 64625656) (l 64625555)) (l 63615656)))) (A (D (A (D (C (C (l 67625654) (l 66625454)) .N) (C (C (l 67625653) (l 66625453)) .N)) (D (C (l 65625653) .N) (C (C (l 65625652) (l 65625453)) .N))) (A (D (C (C (l 67625652) (l 66625352)) .N) (C (C (l 67625651) (l 66625351)) .N)) (D (C (C (l 66625652) (l 65625352)) .N) (C (C (l 65625651) (l 65625351)) .N)))) (D (A (D (l 64625554) (l 64625553)) (l 63615554)) (A (D (C (l 64615552) .N) (l 64615451)) (l 63615452))))) .N) (C (D (A (D (l 62615658) (l 62615656)) (l 60605657)) (A (D (l 62615554) (l 62615452)) (l 59605554))) .N))))) (A (C (C (B (l 83834742) (B (C (l 77685346) (l 77695045)) (C (D (A (l 77605448) (B (l 76635448) (A (l 76585448) (l 74595549)))) (l 74615545)) (A (l 78595046) (D (B (l 75635148) (A (l 76595148) (l 72595249))) (B (l 74635145) (l 72595246))))))) (D (B (l 80804444) (B (l 77684747) (A (l 77604848) (B (l 73634848) (A (l 74594848) (l 72594949)))))) (B (l 78774342) (B (l 75684644) (C (A (l 75604845) (A (l 73604846) (l 72604946))) (l 71604646)))))) .N) (A (A (C (C (A (B .N (B (l 75695246) (C (l 73615547) (l 73615147)))) (B .N (B (l 73695246) (C (l 71615547) (l 71615247))))) (D (B .N (B (l 71694848) (l 72604949))) (B .N (B (l 71694645) (l 71604746))))) .N) (C (C (B .N (B (C (l 68685547) (l 68685147)) (B (C (l 69645548) (l 69645248)) (C (l 69595548) (l 69595248))))) (B .N (B (l 68684747) (D (l 68614949) (l 68614846))))) .N)) (B .N (C (C (A (C (A (D (l 66625650) (l 65625647)) (l 63615649)) (A (D (l 66625350) (l 65625247)) (l 63615349))) (C (l 60605649) (l 60605349))) (A (D (l 64625050) (l 64614847)) (l 59604949))) .N))))) (C (D (C (A (B (l 77774938) (B (l 75695140) (l 71615242))) (A (A (A (B .N (l 72635242)) (B .N (l 69635242))) (B .N (B (l 68685242) (l 68615343)))) (B .N (A (l 64615343) (l 59605344))))) (A (B (l 77774338) (B (l 74684540) (C (l 70604842) (l 70604642)))) (A (A (C (B .N (B (l 71694741) (l 69604842))) (B .N (B (l 71694541) (l 69604642)))) (B .N (B (l 68684642) (l 67604743)))) (B .N (A (l 64614843) (l 59594844)))))) (C (A (l 71655137) (A (l 69655137) (l 61645239))) (A (l 71644637) (A (l 69644637) (l 60644739))))) (D (A (D (B (l 76773940) (l 69634343)) (B (l 75753838) (l 70634241))) (A (A (D (l 70644343) (l 68644241)) (D (l 67644343) (l 67644241))) (B .N (l 60604344)))) (C (A (l 68644138) (A (A (l 67644238) (l 65644238)) (l 59624339))) (A (l 66633838) (A (l 65633838) (l 58613939)))))))) (D (D (C (D (l 64644734) (l 63634731)) (D (C (l 63634235) (l 62623935)) (l 61614032))) (l 57574328)) (D (l 53534424) (l 50504520))))) (C (D .N (D (D (D (l 61613535) (l 58583433)) (C (l 54543529) (l 50503030))) (D (l 46463226) (l 43433423)))) (D .N (D .N (D (l 44442727) (l 38382424))))))
def c1 : CT := (D (C (A (D (C (B (D (A (l 81535454) (C (A (l 79555554) (l 74555655)) (A (l 78545454) (l 74545555)))) (A (l 76545552) (A (l 75545552) (A (l 74545552) (l 74545552))))) .N) (B (A (l 76525151) (C (A (l 75535352) (A (l 73545352) (l 73545352))) (A (l 74535151) (A (l 73535151) (l 72535151))))) .N)) (B (C (A (l 76545447) (D (A (l 74545549) (l 73545549)) (A (l 73545546) (l 72545546)))) (D (A (l 74535249) (A (l 72535249) (A (l 72535249) (l 71535250)))) (A (l 72525146) (A (l 71535247) (l 69535247))))) .N)) (A (D (C (A (B (D (A (l 74545555) (l 72555656)) (A (l 73545552) (l 71555653))) .N) (B (D (A (l 70555656) (l 68555656)) (A (l 70555653) (l 68555653))) .N)) (A (B (A (C (l 72545352) (l 70535252)) (C (l 71545352) (l 71535251))) .N) (B (A (C (l 69545353) (l 68545252)) (C (l 68545453) (l 67545252))) .N))) (A (B (C (A (l 71545548) (l 70545648)) (D (A (l 70535250) (l 69535250)) (l 69535247))) .N) (B (C (A (l 69545648) (l 67555649)) (A (D (l 68535250) (l 67535247)) (D (l 67545350) (l 65535248)))) .N))) (C (D (A (B (D (C (l 65565857) (l 65565656)) (A (l 66555653) (l 64555753))) .N) (C (D (B (l 61565857) .N) (l 61575854)) (B (l 61565654) .N))) (A (B (l 65555649) .N) (B (l 60555649) .N))) (D (B (A (C (l 65555453) (l 64545252)) (C (l 60555454) (l 60545353))) .N) (B (A (D (l 64545250) (l 64535248)) (D (l 60545351) (l 60545348))) .N))))) (C (A (B (B (A (l 72534947) (B (A (l 72544848) (l 71554948)) (A (C (l 71515048) (l 70514847)) (A (l 71514948) (l 70514948))))) (A (l 71494948) (C (A (l 70505048) (A (l 69505048) (l 69505048))) (A (l 70494847) (l 68494947))))) .N) (A (B (A (B (B (l 70554948) (A (l 69514948) (l 69524948))) (A (l 67494948) (l 65494949))) (B (B (l 68554948) (A (l 67525049) (l 66525049))) (A (l 66494948) (l 64505049)))) .N) (B (A (B (B (l 64555049) (l 64525049)) (l 64505049)) (B (B (l 60565050) (l 59525049)) (l 59505049))) .N))) (A (B (B (A (l 70524746) (A (l 69524747) (l 70524746))) (B (A (l 68494746) (A (l 67494746) (l 67494746))) (A (l 67474746) (A (l 66474746) (l 66474746))))) .N) (A (B (A (B (l 68524747) (B (l 65494747) (l 65474746))) (B (l 68524747) (l 64484747))) .N) (B (B (l 61534847) (A (l 62484847) (l 58484847))) .N))))) (D (C (A (B (A (l 69525343) (D (C (l 71555543) (A (l 69535244) (l 70525144))) (l 68535342))) .N) (A (B (A (l 67535343) (l 66535344)) .N) (B (A (l 64535344) (l 59535344)) .N))) (A (B (B (C (D (A (l 69524945) (A (l 69524944) (l 68524945))) (l 67524942)) (D (A (l 68524745) (A (l 67524745) (l 67524745))) (l 66524743))) (B (D (C (A (l 68494945) (A (l 67494945) (l 67494945))) (A (l 66494745) (A (l 66494745) (l 66494745)))) (A (l 66494743) (C (l 66494943) (l 65494743)))) (D (A (l 65474745) (A (l 65474745) (l 65474745))) (A (l 64474743) (A (l 64474743) (l 64474743)))))) .N) (A (B (A (B (C (l 67524943) (l 66524744)) (B (D (l 65494845) (l 64494843)) (D (l 64474745) (l 63474743)))) (B (C (l 65524944) (l 64524744)) (B (D (l 64494845) (l 63494843)) (l 62474744)))) .N) (B (B (A (l 62524844) (l 59524945)) (A (B (l 62494844) (l 61474744)) (l 57484845))) .N)))) (C (A (l 67525239) (A (l 66525239) (l 61525240))) (A (B (B (l 65524740) (D (l 63474741) (l 62474739))) .N) (A (A (B (l 63484740) .N) (B (l 61484741) .N)) (A (B (l 60484741) .N) (B (l 57474841) .N)))))))
def c2 : CT := (A (C (A (B (C (D .N (D (l 68554543) (l 66564539))) (l 66554440)) (C (B (D .N (D (l 67544543) (l 65544539))) (D .N (D (l 66524543) (l 64534540)))) (B (l 65544441) (B (l 65534441) (l 64524441))))) (B (A (C (D .N (D (l 67554543) (l 65564539))) (l 65554440)) (A (C (A (D .N (D (l 67554543) (l 65564539))) (B (D .N (D (l 68574543) (l 65574539))) (D .N (D (l 67554543) (l 65564539))))) (l 65554440)) (C (B (A (D .N (D (l 67574543) (l 65574539))) (D .N (D (l 67574543) (l 65574539)))) (A (D .N (D (l 67554543) (l 65564539))) (D .N (D (l 66554543) (l 64564539))))) (l 65554441)))) (C (A (B (A (D .N (D (l 67544543) (l 65544539))) (D .N (D (l 67544543) (l 65544540)))) (A (D .N (D (l 66524543) (l 64524540))) (D .N (D (l 66524544) (l 64534540))))) (A (B (A (D .N (D (l 66544543) (l 64544540))) (D .N (D (l 66544543) (l 64544540)))) (A (D .N (D (l 66524544) (l 64534540))) (D .N (D (l 66524544) (l 64534540))))) (B (A (D .N (D (l 66544543) (l 64544540))) (D .N (D (l 66544543) (l 64544540)))) (A (D .N (D (l 65524544) (l 64534540))) (D .N (D (l 65524544) (l 63534540))))))) (A (B (l 65544441) (A (B (l 64534441) (C (l 64524441) (l 64524441))) (B (l 64534441) (l 64524441)))) (A (B (l 65544441) (A (B (l 64534441) (l 64524441)) (B (l 64534441) (C (l 64524441) (l 64524441))))) (B (l 64544441) (A (l 64524441) (l 63524441)))))))) (A (l 64524341) (B (l 64564240) (A (l 63534341) (l 63524341))))) (A (A (C (A (B (C (A (B (D .N (D (l 67574543) (l 65574539))) (D .N (D (l 66554543) (l 64564539)))) (B (D .N (D (l 66574543) (l 65574539))) (D .N (D (l 66554543) (l 64564539))))) (l 64554441)) (C (A (B (D .N (D (l 66544543) (l 64544540))) (D .N (D (l 65524544) (l 63534540)))) (B (D .N (D (l 65544544) (l 63544540))) (D .N (D (l 65524544) (l 63534540))))) (A (l 63524441) (l 63524441)))) (B (C (B (D .N (D (l 66574543) (l 64574539))) (D .N (D (l 65554543) (l 64554540)))) (l 64554441)) (C (B (D .N (D (l 65544544) (l 63544540))) (D .N (D (l 64524544) (l 63534540)))) (l 63524441)))) (l 63534341)) (C (A (B (C (B (l 64574541) (A (D .N (l 64554541)) (l 63554541))) (l 63554441)) (C (B (A (D .N (D (l 64544544) (l 63544540))) (D .N (D (l 64544544) (l 62544540)))) (A (D .N (D (l 64524644) (l 62534540))) (D .N (D (l 63524644) (l 62534540))))) (l 62524441))) (B (B (l 63574441) (C (l 63554541) (l 62554441))) (C (B (A (D .N (l 62544541)) (l 62544542)) (A (B (D .N (l 62534541)) (D .N (D (l 63524644) (l 62534540)))) (B (l 62534542) (D .N (l 61524541))))) (l 62524441)))) (l 62524341))) (A (C (B (A (B (l 62574541) (l 62554541)) (l 61554542)) (A (B (C (l 61544542) (l 61544441)) (C (A (l 61524542) (l 61524542)) (l 61524541))) (B (l 60544542) (C (l 60524542) (l 60524542))))) (l 60524341)) (C (B (A (l 59554542) (l 57554542)) (A (B (l 58544542) (l 58524542)) (B (l 57544542) (l 57524542)))) (l 57524442)))))
def c3 : CT := (C (B (A (C (B (D .N (D (l 66514544) (l 64514540))) (C (D .N (D (l 65494644) (l 63504640))) (B (D .N (D (l 65504543) (l 63504540))) (D .N (D (l 65494544) (l 63504540)))))) (B (B (C (D .N (D (l 65514443) (l 64524440))) (l 64524441)) (C (D .N (D (l 65514543) (l 63514440))) (l 64514441))) (B (C (D .N (D (l 65504543) (l 63504540))) (l 63504441)) (C (D .N (D (l 64494543) (l 63504540))) (A (l 63504441) (A (l 63504441) (l 63504441))))))) (C (A (B (A (D .N (D (l 65514544) (l 63514540))) (D .N (D (l 65514544) (l 63514540)))) (A (C (D .N (D (l 65494644) (l 63504640))) (B (D .N (D (l 65504544) (l 63504540))) (D .N (D (l 64494544) (l 63504540))))) (C (D .N (D (l 65494644) (l 63504640))) (B (D .N (D (l 65504544) (l 63504540))) (D .N (D (l 64494544) (l 63504540))))))) (A (B (A (D .N (D (l 65514544) (l 63514540))) (D .N (D (l 65514544) (l 63514540)))) (A (B (D .N (D (l 65504544) (l 63504540))) (C (D .N (D (l 65494644) (l 63504640))) (D .N (D (l 64494544) (l 63504540))))) (B (D .N (D (l 65504544) (l 63504540))) (C (D .N (D (l 64494644) (l 63504640))) (D .N (D (l 64494544) (l 63504540))))))) (B (A (D .N (D (l 65514544) (l 63514540))) (D .N (D (l 64514544) (l 63514540)))) (A (B (D .N (D (l 64504544) (l 63504540))) (C (D .N (D (l 64494644) (l 63504640))) (D .N (D (l 64494544) (l 62504540))))) (B (D .N (D (l 64504544) (l 63504540))) (C (D .N (D (l 64494644) (l 62504640))) (D .N (D (l 64494544) (l 62504540))))))))) (A (B (A (B (C (A (l 64524441) (D .N (l 64524441))) (l 64524441)) (C (A (D .N (D (l 65514543) (l 63514440))) (D .N (D (l 65514543) (l 63514440)))) (l 63514441))) (B (C (D .N (D (l 65514443) (l 63524440))) (l 64524441)) (C (D .N (D (l 65514543) (l 63514540))) (l 63514441)))) (A (B (C (A (D .N (D (l 65504543) (l 63514540))) (D .N (D (l 64504543) (l 63514540)))) (l 63504441)) (C (A (D .N (D (l 64494543) (l 63504540))) (D .N (D (l 64494543) (l 63504540)))) (A (l 63504441) (D .N (D (l 64494443) (l 62504440)))))) (B (C (D .N (D (l 64504543) (l 63514540))) (l 63504441)) (C (D .N (D (l 64494543) (l 63504540))) (A (D .N (D (l 64494443) (l 62504440))) (D .N (D (l 64494443) (l 62504440)))))))) (A (B (A (B (C (D .N (D (l 65524443) (l 63524440))) (l 64524441)) (C (D .N (D (l 65514543) (l 63514540))) (l 63514441))) (B (C (D .N (D (l 65524443) (l 63524440))) (l 63524441)) (C (D .N (D (l 64514543) (l 63514540))) (l 63514441)))) (A (B (C (D .N (D (l 64504543) (l 63504540))) (l 63504441)) (C (D .N (D (l 64494543) (l 62504540))) (D .N (D (l 64494443) (l 62504440))))) (B (C (D .N (D (l 64504543) (l 63504540))) (l 63504441)) (C (D .N (D (l 64494544) (l 62504540))) (D .N (D (l 64494443) (l 62504440))))))) (B (A (B (C (D .N (l 63524441)) (l 63524441)) (C (D .N (D (l 64514543) (l 63514540))) (l 63514441))) (B (C (l 63524441) (l 63524441)) (C (D .N (D (l 64514543) (l 63514540))) (l 63514441)))) (A (B (C (D .N (D (l 64504543) (l 62504540))) (l 63504441)) (C (D .N (D (l 64494544) (l 62504540))) (D .N (l 62504441)))) (B (C (D .N (D (l 64504544) (l 62514540))) (l 62504441)) (C (D .N (D (l 63494544) (l 62504540))) (l 62504441))))))))) (A (C (B (C (B (D .N (D (l 65484644) (l 63494640))) (D .N (D (l 65484644) (l 63484640)))) (B (D .N (D (l 64494544) (l 63494540))) (D .N (D (l 64484544) (l 62484640))))) (C (B (D .N (D (l 64474644) (l 63484640))) (D .N (D (l 64464644) (l 62474640)))) (B (D .N (D (l 64474544) (l 62484640))) (D .N (D (l 63474544) (l 62474640)))))) (B (C (B (D .N (D (l 64494543) (l 62494540))) (D .N (D (l 64484544) (l 62484540)))) (B (A (l 63494441) (A (l 63494441) (A (l 63494441) (l 63494441)))) (A (l 62484441) (A (D .N (l 62484441)) (A (D .N (D (l 64484443) (l 62484440))) (D .N (D (l 64484443) (l 62484440)))))))) (C (B (D .N (D (l 63474544) (l 62484540))) (A (D .N (D (l 63474544) (l 62474540))) (A (D .N (D (l 63474544) (l 62474540))) (A (D .N (D (l 63474544) (l 62474540))) (D .N (D (l 63474544) (l 62474540))))))) (B (A (l 62484441) (A (D .N (D (l 63474443) (l 62484440))) (A (D .N (D (l 63474443) (l 62484440))) (D .N (D (l 63474443) (l 62484440)))))) (A (l 62474441) (A (A (l 62474441) (D .N (D (l 63474443) (l 61474541)))) (A (D .N (D (l 63474443) (l 61474541))) (D .N (D (l 63474443) (l 61474441)))))))))) (C (A (B (C (A (B (D .N (D (l 64484644) (l 63494640))) (D .N (D (l 64484644) (l 63484640)))) (B (D .N (D (l 64484644) (l 63494640))) (D .N (D (l 64484644) (l 63484640))))) (A (B (D .N (D (l 64494544) (l 63494540))) (D .N (D (l 64484544) (l 62484640)))) (B (D .N (D (l 64494544) (l 63494540))) (D .N (D (l 64484544) (l 62484640)))))) (C (B (A (D .N (D (l 64474644) (l 62484640))) (D .N (D (l 64474644) (l 62484640)))) (A (D .N (D (l 64464644) (l 62474640))) (D .N (D (l 63464644) (l 62474640))))) (A (B (A (D .N (D (l 64474544) (l 62484640))) (D .N (D (l 64474544) (l 62484640)))) (A (D .N (D (l 63474544) (l 62474640))) (D .N (D (l 63474544) (l 62474640))))) (B (D .N (D (l 63474544) (l 62484640))) (D .N (D (l 63474544) (l 62474640))))))) (A (B (C (A (B (D .N (D (l 64484644) (l 63494640))) (D .N (D (l 64484644) (l 62484640)))) (B (D .N (D (l 64484644) (l 62494640))) (D .N (D (l 64484644) (l 62484640))))) (A (B (D .N (D (l 64494544) (l 62494640))) (D .N (D (l 64484544) (l 62484640)))) (B (D .N (D (l 64494544) (l 62494640))) (D .N (D (l 64484544) (l 62484640)))))) (C (B (A (D .N (D (l 64474644) (l 62484640))) (D .N (D (l 63474644) (l 62484640)))) (A (D .N (D (l 63474644) (l 62474640))) (D .N (D (l 63474644) (l 62474640))))) (A (B (D .N (D (l 63474544) (l 62484640))) (D .N (D (l 63474544) (l 62474640)))) (B (D .N (D (l 63474544) (l 62484640))) (D .N (D (l 63474544) (l 62474640))))))) (B (A (C (B (D .N (D (l 64484644) (l 62494640))) (D .N (D (l 64484644) (l 62484640)))) (B (D .N (D (l 64494544) (l 62494640))) (D .N (D (l 63484544) (l 62484640))))) (C (B (D .N (D (l 64484644) (l 62494640))) (D .N (D (l 63484644) (l 62484640)))) (B (D .N (D (l 63494544) (l 62494640))) (D .N (D (l 63484544) (l 62484640)))))) (C (A (B (D .N (D (l 63474644) (l 62484640))) (D .N (D (l 63474644) (l 62474640)))) (B (D .N (D (l 63474644) (l 62484640))) (D .N (D (l 63474644) (l 61474641))))) (A (B (D .N (D (l 63474544) (l 62484640))) (D .N (D (l 63474544) (l 61474640)))) (B (D .N (D (l 63474544) (l 62484640))) (D .N (D (l 63474544) (l 61474640))))))))) (A (B (A (C (B (A (D .N (D (l 64494543) (l 62494540))) (D .N (D (l 64494544) (l 62494540)))) (A (D .N (D (l 64484544) (l 62484540))) (D .N (D (l 64484544) (l 62484540))))) (B (A (D .N (D (l 64494443) (l 62494440))) (D .N (D (l 64494443) (l 62494440)))) (A (D .N (D (l 63484443) (l 62484440))) (D .N (D (l 63484443) (l 62484440)))))) (C (B (D .N (D (l 64494544) (l 62494540))) (D .N (D (l 63484544) (l 62484540)))) (B (A (D .N (D (l 64494443) (l 62494440))) (D .N (D (l 63494443) (l 62494440)))) (A (D .N (D (l 63484443) (l 62484440))) (D .N (D (l 63484443) (l 62484440))))))) (A (C (B (A (D .N (D (l 63474544) (l 62484540))) (D .N (D (l 63474544) (l 62484541)))) (A (D .N (D (l 63474544) (l 62474540))) (D .N (D (l 63474544) (l 62474540))))) (B (A (D .N (D (l 63474443) (l 62484440))) (D .N (D (l 63474443) (l 62484440)))) (A (D .N (D (l 63474443) (l 61474541))) (D .N (D (l 63474443) (l 61474541)))))) (C (B (A (D .N (D (l 63474544) (l 62484540))) (D .N (D (l 63474544) (l 62484540)))) (A (D .N (D (l 63474544) (l 62474541))) (D .N (D (l 63474544) (l 62474540))))) (B (A (D .N (D (l 63474443) (l 62484440))) (D .N (D (l 63474443) (l 62484440)))) (A (D .N (D (l 63474443) (l 61474541))) (D .N (D (l 63474443) (l 61474441)))))))) (A (B (A (C (B (D .N (D (l 64494544) (l 62494540))) (D .N (D (l 63484544) (l 62484540)))) (B (D .N (D (l 63494443) (l 62494440))) (D .N (D (l 63484443) (l 62494440))))) (C (B (D .N (D (l 64494544) (l 62494540))) (D .N (D (l 63484544) (l 62494540)))) (B (D .N (D (l 63494443) (l 62494440))) (D .N (D (l 63484443) (l 62494440)))))) (A (C (B (D .N (D (l 63474544) (l 62484540))) (D .N (D (l 63474544) (l 61474540)))) (B (D .N (D (l 63474443) (l 61484440))) (D .N (D (l 63474443) (l 61474541))))) (C (B (D .N (D (l 63474544) (l 62484540))) (D .N (D (l 63474544) (l 61474541)))) (B (D .N (D (l 63474443) (l 61484440))) (D .N (D (l 62474443) (l 61474541))))))) (B (A (C (B (D .N (D (l 63494544) (l 62494540))) (D .N (D (l 63484544) (l 62494540)))) (B (D .N (D (l 63494443) (l 62494440))) (D .N (D (l 63484443) (l 61494440))))) (C (B (D .N (D (l 63494544) (l 62494540))) (D .N (D (l 63484544) (l 61494540)))) (B (D .N (D (l 63494443) (l 62494440))) (D .N (D (l 63484443) (l 61494440)))))) (A (C (B (D .N (D (l 63474544) (l 61484541))) (D .N (D (l 63474544) (l 61474541)))) (B (D .N (D (l 62474444) (l 61484541))) (D .N (D (l 62474444) (l 61474541))))) (C (B (D .N (D (l 63474544) (l 61484541))) (D .N (D (l 62474544) (l 61474541)))) (B (D .N (D (l 62474444) (l 61484541))) (D .N (D (l 62474444) (l 61474541)))))))))))) (A (B (C (l 63504341) (l 62504341)) (C (B (C (B (l 62494441) (A (l 62484441) (A (l 62484441) (l 62484441)))) (l 62494341)) (C (B (A (l 62484441) (A (l 62484441) (A (l 62484441) (l 62484441)))) (A (l 62474441) (A (l 62474441) (A (D .N (D (l 63474443) (l 61474441))) (D .N (D (l 63474443) (l 61474441))))))) (B (l 61484341) (A (l 61474341) (A (l 61474341) (l 61474341)))))) (l 61474341))) (B (C (A (B (l 63514341) (A (l 62504341) (l 62504341))) (A (B (l 63514341) (l 62504341)) (l 62504441))) (A (l 62504341) (l 62504341))) (C (A (B (A (C (B (l 62494441) (A (l 62484441) (l 62484441))) (l 62494341)) (C (B (l 62494441) (A (l 62484441) (D .N (D (l 63484443) (l 62494440))))) (l 62494341))) (A (C (B (A (D .N (D (l 63474443) (l 61484440))) (D .N (D (l 63474443) (l 61484441)))) (A (D .N (D (l 63474443) (l 61474441))) (D .N (D (l 62474443) (l 61474441))))) (B (l 61484341) (A (l 61474341) (l 61474341)))) (C (B (A (D .N (D (l 63474443) (l 61484441))) (D .N (D (l 63474443) (l 61484441)))) (A (D .N (D (l 62474443) (l 61474441))) (D .N (D (l 62474443) (l 61474441))))) (B (l 61484341) (l 61474341))))) (A (B (A (C (B (l 62494441) (D .N (D (l 63484443) (l 61494440)))) (l 61494341)) (C (B (l 62494441) (D .N (D (l 63484443) (l 61494440)))) (l 61494341))) (A (C (B (D .N (D (l 63484443) (l 61484441))) (D .N (D (l 62474443) (l 61474441)))) (B (l 61484341) (l 61474341))) (C (B (D .N (D (l 63474443) (l 61484441))) (D .N (D (l 62474443) (l 61474441)))) (B (l 61484341) (l 61474341))))) (B (A (C (B (l 62494441) (l 61484441)) (l 61494341)) (C (l 61484441) (l 61494341))) (A (C (B (D .N (D (l 62474443) (l 61484441))) (D .N (D (l 62474443) (l 61474441)))) (l 61474341)) (B (C (D .N (D (l 62474443) (l 61484441))) (l 61484341)) (C (D .N (D (l 62474443) (l 61474441))) (l 61474341))))))) (A (B (l 61494341) (l 61474341)) (A (l 61474341) (l 60474341)))))))
def c4 : CT := (A (A (C (B (A (C (B (A (D .N (D (l 64514544) (l 63514540))) (D .N (D (l 64514544) (l 62514540)))) (A (B (D .N (D (l 64504544) (l 62504540))) (C (D .N (D (l 64494644) (l 62504640))) (D .N (D (l 64494544) (l 62504540))))) (B (D .N (D (l 64504544) (l 62504540))) (C (D .N (D (l 64494644) (l 62504640))) (D .N (D (l 63494544) (l 62504640))))))) (A (B (B (l 63524441) (C (D .N (D (l 64514543) (l 62514540))) (l 63514441))) (B (C (D .N (D (l 64504544) (l 62514540))) (l 62504441)) (C (D .N (D (l 63494544) (l 62504540))) (l 62504441)))) (B (B (l 63524441) (C (D .N (l 63514541)) (l 62514441))) (B (C (D .N (D (l 63504544) (l 62514540))) (l 62504441)) (C (D .N (D (l 63494544) (l 62504540))) (l 62504441)))))) (C (B (A (D .N (D (l 64514644) (l 62514540))) (D .N (D (l 63514644) (l 62514540)))) (A (B (D .N (D (l 63504644) (l 62504540))) (C (D .N (D (l 63494644) (l 62504640))) (D .N (D (l 63494544) (l 62504640))))) (B (D .N (D (l 63504644) (l 62504540))) (C (D .N (D (l 63494644) (l 62504640))) (D .N (D (l 63494544) (l 61504640))))))) (B (A (B (l 63524441) (l 62514441)) (l 62514441)) (A (B (C (D .N (D (l 63504544) (l 62514540))) (l 62504441)) (C (D .N (D (l 63494544) (l 62504540))) (l 62504441))) (B (l 62504441) (C (D .N (D (l 63494544) (l 61504540))) (l 61504441))))))) (A (C (B (A (C (B (D .N (D (l 63494644) (l 62494640))) (D .N (D (l 63484644) (l 62484640)))) (B (D .N (D (l 63494544) (l 62494640))) (D .N (D (l 63484544) (l 62484640))))) (C (B (D .N (D (l 63494644) (l 62494640))) (D .N (D (l 63484644) (l 62484640)))) (B (D .N (D (l 63494544) (l 62494640))) (D .N (D (l 63484544) (l 62484640)))))) (A (C (B (D .N (D (l 63474644) (l 62484640))) (D .N (D (l 63474644) (l 61474641)))) (B (D .N (D (l 63474544) (l 61484640))) (D .N (D (l 62474544) (l 61474641))))) (C (B (D .N (D (l 63474644) (l 62484640))) (D .N (D (l 63474644) (l 61474641)))) (B (D .N (D (l 62474544) (l 61484641))) (D .N (D (l 62474544) (l 61474641))))))) (B (A (C (B (D .N (D (l 63494544) (l 62494540))) (D .N (D (l 63484544) (l 61494540)))) (B (D .N (D (l 63494443) (l 61494440))) (D .N (D (l 63484444) (l 61494441))))) (B (C (D .N (D (l 63494544) (l 62494540))) (l 62494441)) (C (D .N (D (l 63484544) (l 61494541))) (D .N (D (l 62484443) (l 61494441)))))) (A (B (C (D .N (D (l 62474544) (l 61484541))) (D .N (D (l 62474444) (l 61484541)))) (C (D .N (D (l 62474544) (l 61474541))) (D .N (D (l 62474444) (l 61474541))))) (B (C (D .N (D (l 62474544) (l 61484541))) (D .N (D (l 62474444) (l 61484541)))) (C (D .N (D (l 62474544) (l 61474541))) (D .N (D (l 62474444) (l 61474541)))))))) (C (B (C (A (B (D .N (D (l 63494644) (l 62494640))) (D .N (D (l 63484644) (l 62484640)))) (B (D .N (D (l 63494644) (l 61494640))) (D .N (D (l 62484644) (l 61484640))))) (A (B (D .N (D (l 63494544) (l 61494640))) (D .N (D (l 63484544) (l 61484640)))) (B (D .N (D (l 63494544) (l 61494640))) (D .N (D (l 62484544) (l 61484641)))))) (C (B (A (D .N (D (l 63474644) (l 61484641))) (D .N (D (l 62474644) (l 61484641)))) (A (D .N (D (l 62474644) (l 61474641))) (D .N (D (l 62474644) (l 61474641))))) (B (A (D .N (D (l 62474544) (l 61484641))) (D .N (D (l 62474544) (l 61484641)))) (A (D .N (D (l 62474544) (l 61474641))) (D .N (D (l 62474544) (l 61474641))))))) (B (A (B (C (D .N (D (l 63494544) (l 61494540))) (l 61494441)) (C (D .N (D (l 62484544) (l 61494541))) (D .N (D (l 62484444) (l 61494441))))) (B (C (D .N (D (l 62494544) (l 61494541))) (l 61494441)) (C (D .N (D (l 62484544) (l 61494541))) (l 61484441)))) (B (A (C (D .N (D (l 62474544) (l 61484541))) (D .N (D (l 62474444) (l 61484541)))) (C (D .N (D (l 62474544) (l 61484541))) (D .N (D (l 61474544) (l 60484541))))) (C (A (D .N (D (l 62474544) (l 61474541))) (D .N (D (l 62474544) (l 60474541)))) (A (D .N (D (l 62474444) (l 61474541))) (D .N (D (l 61474544) (l 60474541)))))))))) (B (A (C (l 62504441) (l 61504341)) (l 61504341)) (A (C (B (A (l 61494441) (l 61494441)) (A (B (C (D .N (l 61484441)) (l 61484341)) (C (D .N (D (l 62474443) (l 61474441))) (l 61474341))) (B (C (l 61484441) (l 61484341)) (C (D .N (D (l 62474443) (l 60474441))) (l 60474341))))) (l 60474341)) (C (B (l 61494441) (B (l 61484441) (A (C (l 60474441) (l 60474341)) (l 60474441)))) (l 60474341))))) (C (B (A (C (B (A (D .N (D (l 63514644) (l 62514540))) (D .N (D (l 63514644) (l 61514540)))) (A (B (D .N (D (l 63504644) (l 62504540))) (C (D .N (D (l 63494644) (l 61504640))) (D .N (D (l 63494544) (l 61504640))))) (B (D .N (D (l 63504644) (l 61504540))) (C (D .N (D (l 62494644) (l 61504640))) (D .N (D (l 62494544) (l 61504641))))))) (B (l 62514441) (A (B (l 62504441) (C (l 61494542) (l 61504441))) (B (l 61504441) (l 61504542))))) (C (B (A (B (D .N (D (l 63514644) (l 61524540))) (D .N (D (l 62514644) (l 61514540)))) (B (D .N (D (l 62514644) (l 61524540))) (D .N (D (l 62514644) (l 61514540))))) (A (B (D .N (D (l 62504644) (l 61514640))) (C (D .N (D (l 62494644) (l 61504640))) (D .N (D (l 62494544) (l 61504641))))) (B (D .N (D (l 62504644) (l 61504641))) (C (D .N (D (l 61494644) (l 60504641))) (l 61504542))))) (B (l 61514541) (A (l 61504542) (l 60504542))))) (A (C (B (A (C (B (D .N (D (l 62494644) (l 61494640))) (D .N (D (l 62484644) (l 61484641)))) (B (D .N (D (l 62494544) (l 61494640))) (D .N (D (l 62484544) (l 61484641))))) (C (B (D .N (D (l 62494644) (l 61494641))) (D .N (D (l 62484644) (l 61484641)))) (B (D .N (D (l 62494544) (l 61494641))) (D .N (D (l 62484544) (l 61484641)))))) (A (C (B (D .N (D (l 62474644) (l 61484641))) (D .N (D (l 62474644) (l 61474641)))) (B (D .N (D (l 62474544) (l 61484641))) (D .N (D (l 62474544) (l 61474641))))) (C (B (D .N (D (l 62474644) (l 61484641))) (D .N (D (l 62474644) (l 60474641)))) (B (D .N (D (l 61474544) (l 60484641))) (D .N (D (l 61474544) (l 60474641))))))) (B (A (B (C (D .N (D (l 62494544) (l 61494541))) (l 61494441)) (C (D .N (D (l 62484544) (l 61494541))) (l 61484441))) (B (C (l 61494542) (l 61494441)) (C (D .N (D (l 62484544) (l 60494541))) (l 60484441)))) (A (B (C (D .N (D (l 62474544) (l 60484541))) (l 61484441)) (C (D .N (D (l 61474544) (l 60474541))) (D .N (D (l 61474544) (l 60474541))))) (B (C (D .N (D (l 61474544) (l 60484541))) (l 60484442)) (C (D .N (D (l 61474544) (l 60474541))) (l 60474442)))))) (C (B (A (C (B (D .N (D (l 62494644) (l 61494641))) (D .N (D (l 62484644) (l 61484641)))) (B (D .N (D (l 62494544) (l 60494641))) (D .N (D (l 61484544) (l 60484641))))) (C (B (D .N (D (l 61494644) (l 60494641))) (D .N (D (l 61484644) (l 60494641)))) (B (D .N (l 60494542)) (D .N (D (l 61484644) (l 60494641)))))) (C (B (A (D .N (D (l 61474644) (l 60484641))) (D .N (D (l 61474644) (l 60484641)))) (A (D .N (D (l 61474644) (l 60474641))) (D .N (D (l 61474644) (l 60474641))))) (A (B (D .N (D (l 61474544) (l 60484641))) (D .N (D (l 61474544) (l 60474641)))) (B (D .N (D (l 61474644) (l 60484641))) (D .N (D (l 61474544) (l 60474641))))))) (B (A (B (l 61494542) (C (l 60484542) (l 60484442))) (l 60484542)) (A (B (C (D .N (D (l 61474544) (l 60484541))) (l 60484442)) (C (D .N (D (l 61474544) (l 60474541))) (l 60474542))) (B (C (l 60484542) (l 60484442)) (C (D .N (l 60474542)) (l 60474542)))))))) (B (l 61504341) (A (C (B (l 60484441) (A (l 60474441) (l 60474441))) (l 60474341)) (C (l 60474442) (l 59474341)))))) (A (C (B (A (C (B (A (B (l 61524542) (D .N (D (l 61514644) (l 60514541)))) (B (l 61524542) (D .N (l 60514542)))) (A (B (D .N (D (l 61504644) (l 60514641))) (C (D .N (D (l 61494644) (l 60504641))) (l 60504542))) (B (D .N (D (l 61504644) (l 60514641))) (C (D .N (D (l 61494644) (l 60504641))) (l 60504542))))) (l 60504542)) (B (C (A (l 60514642) (l 59514642)) (l 60514542)) (C (A (B (D .N (l 60504642)) (C (D .N (l 60504642)) (l 60504542))) (B (l 59504642) (C (l 59504642) (l 59504642)))) (l 59504542)))) (A (C (B (A (C (B (D .N (D (l 61494644) (l 60494641))) (D .N (D (l 61484644) (l 60494641)))) (B (l 60494542) (D .N (l 60484642)))) (C (B (D .N (D (l 61494644) (l 60494641))) (D .N (D (l 60484644) (l 60484641)))) (B (l 60494642) (l 60484642)))) (A (C (B (D .N (D (l 61474644) (l 60484641))) (D .N (D (l 60474644) (l 60474741)))) (B (D .N (D (l 60474644) (l 59484641))) (D .N (D (l 60474644) (l 59474641))))) (C (B (D .N (D (l 60474644) (l 59484641))) (D .N (D (l 60474644) (l 59474741)))) (B (D .N (D (l 60474644) (l 59484641))) (D .N (D (l 60474644) (l 59474641))))))) (B (l 60484542) (A (B (l 59484542) (l 59474542)) (l 59474542)))) (C (B (A (C (B (D .N (D (l 60494644) (l 59494641))) (D .N (D (l 60484644) (l 59494641)))) (l 59484642)) (C (B (l 59494642) (D .N (D (l 59484644) (l 59494641)))) (l 59484642))) (C (B (A (D .N (D (l 60474644) (l 59484741))) (D .N (D (l 59474645) (l 59484741)))) (A (D .N (D (l 60474644) (l 59474741))) (D .N (D (l 59474645) (l 59474741))))) (B (l 59484642) (A (l 59474642) (l 59474642))))) (B (l 59484542) (l 59474542))))) (B (l 60504341) (A (l 59474342) (l 58474442)))) (C (B (A (B (C (l 58514642) (l 58514542)) (C (B (l 58504642) (A (l 58504642) (l 58504642))) (l 58504542))) (B (C (l 57514642) (l 57514542)) (C (A (l 57504642) (l 57504643)) (l 57504542)))) (A (C (B (A (B (l 58494642) (C (D .N (l 58484642)) (l 58484642))) (B (l 58494642) (C (l 58484642) (l 58484642)))) (C (B (A (D .N (D (l 59484645) (l 58484741))) (D .N (l 57484642))) (A (D .N (D (l 59474645) (l 58474741))) (D .N (D (l 58474645) (l 57474741))))) (l 57474642))) (l 57474542)) (C (B (A (B (l 57494642) (C (l 57484642) (l 57484642))) (B (l 57494643) (l 57494642))) (A (C (B (D .N (l 57484642)) (D .N (l 57474742))) (l 57474642)) (C (B (l 56484642) (l 56474743)) (l 56474642)))) (l 56474542)))) (B (l 56504442) (l 56484442)))))
def c5 : CT := (C (A (C (C (A (D .N (D (l 63464644) (l 62464640))) (A (A (D .N (D (l 63464644) (l 62464640))) (D .N (D (l 63464644) (l 62464640)))) (A (A (D .N (D (l 63464644) (l 62464640))) (D .N (D (l 63464644) (l 62464640)))) (A (D .N (D (l 63464644) (l 61464641))) (D .N (D (l 63464644) (l 61464641))))))) (A (B (D .N (D (l 63454544) (l 62464640))) .N) (A (A (B (A (D .N (D (l 63454544) (l 61464641))) (D .N (D (l 63454544) (l 61464641)))) .N) (B (D .N (D (l 63454544) (l 61464641))) .N)) (A (A (B (D .N (D (l 63454544) (l 61464641))) .N) (B (D .N (D (l 62454544) (l 61464641))) .N)) (A (B (D .N (D (l 62454544) (l 61464641))) .N) (B (D .N (D (l 62454544) (l 61464641))) .N)))))) (A (C (B (A (B (B (B (D .N (D (l 63464544) (l 62474541))) (D .N (D (l 63454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N) (A (B (B (B (D .N (D (l 63464544) (l 62474541))) (D .N (D (l 63454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N) (A (B (B (B (D .N (D (l 63464544) (l 61474541))) (D .N (D (l 63454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N) (B (B (B (D .N (D (l 63464544) (l 61474541))) (D .N (D (l 63454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N)))) .N) (B (A (B (B (B (D .N (D (l 63464443) (l 61474541))) (D .N (D (l 62464443) (l 61464541)))) (B (A (l 61454541) (A (D .N (D (l 62454444) (l 61454541))) (D .N (D (l 62454444) (l 61454541))))) (A (l 61454541) (A (D .N (D (l 62444444) (l 61454541))) (D .N (D (l 62444444) (l 61454541))))))) .N) (A (B (B (B (A (D .N (D (l 63464443) (l 61474541))) (D .N (D (l 63464443) (l 61474541)))) (A (D .N (D (l 62464443) (l 61464541))) (D .N (D (l 62464443) (l 61464541))))) (B (A (D .N (D (l 62454444) (l 61454541))) (D .N (D (l 62454444) (l 61454541)))) (A (D .N (D (l 62444444) (l 61454541))) (D .N (D (l 62444444) (l 61454541)))))) .N) (A (B (B (B (D .N (D (l 63464443) (l 61474541))) (D .N (D (l 62464443) (l 61464541)))) (B (D .N (D (l 62454444) (l 61454541))) (D .N (D (l 62444444) (l 61454541))))) .N) (B (B (B (D .N (D (l 63464443) (l 61474541))) (D .N (D (l 62464443) (l 61464541)))) (B (D .N (D (l 62454444) (l 61454541))) (D .N (D (l 62444444) (l 61454541))))) .N)))) .N)) (C (A (A (B (A (B (B (B (D .N (D (l 63464544) (l 61474541))) (D .N (D (l 62454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N) (B (B (B (D .N (D (l 63464544) (l 61474541))) (D .N (D (l 62454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N)) .N) (B (A (B (B (B (D .N (D (l 63464544) (l 61474541))) (D .N (D (l 62454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N) (B (B (B (D .N (D (l 63464544) (l 61474541))) (D .N (D (l 62454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N)) .N)) (A (A (B (B (B (B (D .N (D (l 63464544) (l 61474541))) (D .N (D (l 62454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N) .N) (B (B (B (B (D .N (D (l 62464544) (l 61474541))) (D .N (D (l 62454544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N) .N)) (A (B (B (B (B (D .N (D (l 62464544) (l 61474541))) (D .N (D (l 62464544) (l 61464541)))) (D .N (D (l 62454544) (l 61454541)))) .N) .N) (B (B (B (B (D .N (D (l 62464544) (l 61474541))) (D .N (D (l 62464544) (l 61464541)))) (D .N (D (l 62454544) (l 60454541)))) .N) .N)))) (A (A (B (A (B (B (B (D .N (D (l 62464443) (l 61474541))) (D .N (D (l 62464444) (l 61464541)))) (B (D .N (D (l 62454444) (l 61454541))) (D .N (D (l 62444444) (l 61454541))))) .N) (B (B (B (D .N (D (l 62464444) (l 61474541))) (D .N (D (l 62464444) (l 61464541)))) (B (D .N (D (l 62454444) (l 61454541))) (D .N (D (l 62444444) (l 60454541))))) .N)) .N) (B (A (B (B (B (D .N (D (l 62464443) (l 61474541))) (D .N (D (l 62464444) (l 61464541)))) (B (D .N (D (l 62454444) (l 61454541))) (D .N (D (l 62444444) (l 60454541))))) .N) (B (B (B (D .N (D (l 62464443) (l 61474541))) (D .N (D (l 62464444) (l 61464541)))) (B (D .N (D (l 62454444) (l 61454541))) (D .N (D (l 62444444) (l 60454541))))) .N)) .N)) (A (A (B (B (B (B (D .N (D (l 62464443) (l 61474541))) (D .N (D (l 62464444) (l 61464541)))) (B (D .N (D (l 62454444) (l 60454541))) (D .N (D (l 61444444) (l 60454541))))) .N) .N) (B (B (B (B (D .N (D (l 62464444) (l 61474541))) (D .N (D (l 62464444) (l 61464541)))) (B (D .N (D (l 62454444) (l 60454541))) (D .N (D (l 61444444) (l 60454541))))) .N) .N)) (A (B (B (B (B (D .N (D (l 62464444) (l 61474541))) (D .N (D (l 62464444) (l 61464541)))) (B (D .N (D (l 61454444) (l 60454541))) (D .N (D (l 61444444) (l 60454541))))) .N) .N) (B (B (B (B (D .N (D (l 62464444) (l 61474541))) (D .N (D (l 62464444) (l 60464541)))) (B (D .N (D (l 61454444) (l 60454541))) (D .N (D (l 61444444) (l 60454541))))) .N) .N))))))) (A (A (C (C (A (A (D .N (D (l 62464644) (l 61464641))) (D .N (D (l 62464644) (l 61464641)))) (A (D .N (D (l 62464644) (l 61464641))) (D .N (D (l 62464644) (l 61464641))))) (A (A (B (D .N (D (l 62454544) (l 61464641))) .N) (B (D .N (D (l 62464544) (l 61464641))) .N)) (A (B (D .N (D (l 62464544) (l 61464641))) .N) (B (D .N (D (l 61464544) (l 60464641))) .N)))) (C (A (A (B (B (B (B (D .N (D (l 62464544) (l 61474541))) (D .N (D (l 62464544) (l 61464541)))) (D .N (D (l 61454544) (l 60454541)))) .N) .N) (B (B (B (B (D .N (D (l 62464544) (l 61474541))) (D .N (D (l 62464544) (l 60464541)))) (D .N (D (l 61454544) (l 60454541)))) .N) .N)) (A (B (B (B (B (D .N (D (l 62464544) (l 60474541))) (D .N (D (l 61464544) (l 60464541)))) (D .N (D (l 61454544) (l 60454541)))) .N) .N) (B (B (B (B (D .N (D (l 61464544) (l 60474541))) (D .N (D (l 61464544) (l 60464541)))) (D .N (D (l 61454544) (l 60454541)))) .N) .N))) (A (A (B (B (B (B (D .N (D (l 62464444) (l 61474541))) (D .N (D (l 61464444) (l 60464541)))) (B (D .N (D (l 61454444) (l 60454541))) (D .N (D (l 61444444) (l 60454541))))) .N) .N) (B (B (B (B (D .N (D (l 62464444) (l 60474541))) (D .N (D (l 61464444) (l 60464541)))) (B (D .N (D (l 61454444) (l 60454541))) (D .N (D (l 61454544) (l 60454541))))) .N) .N)) (B (A (B (B (B (D .N (D (l 61464544) (l 60474541))) (D .N (D (l 61464444) (l 60464541)))) (B (D .N (D (l 61454444) (l 60454541))) (D .N (D (l 61454544) (l 60454541))))) .N) (B (B (B (D .N (D (l 61464544) (l 60474541))) (D .N (D (l 61464544) (l 60464541)))) (B (D .N (D (l 61454544) (l 60464541))) (D .N (D (l 60454544) (l 60454541))))) .N)) .N)))) (C (C (A (A (D .N (D (l 62464644) (l 60464641))) (D .N (D (l 61464644) (l 60474741)))) (A (D .N (D (l 61464644) (l 60474741))) (D .N (D (l 61464644) (l 60474741))))) (A (A (B (D .N (D (l 61464644) (l 60464641))) .N) (B (D .N (D (l 61464644) (l 60464641))) .N)) (A (B (D .N (D (l 61464644) (l 60464641))) .N) (B (D .N (D (l 60464644) (l 59464641))) .N)))) (A (C (A (B (B (B (B (D .N (D (l 61464544) (l 60474541))) (D .N (D (l 61464544) (l 60464541)))) (D .N (D (l 61454544) (l 60454541)))) .N) .N) (B (B (B (B (D .N (D (l 61464544) (l 60474541))) (D .N (D (l 61464544) (l 60464541)))) (D .N (D (l 60454544) (l 60454541)))) .N) .N)) (A (B (B (B (B (D .N (D (l 61464544) (l 60474541))) (D .N (D (l 61464544) (l 60464541)))) (B (D .N (D (l 60454544) (l 59464541))) (D .N (D (l 60454544) (l 59454541))))) .N) .N) (B (B (B (B (D .N (D (l 61464544) (l 60474541))) (D .N (D (l 60464544) (l 60464541)))) (B (D .N (D (l 60454544) (l 59464541))) (D .N (D (l 60454544) (l 59454541))))) .N) .N))) (C (A (B (B (B (B (D .N (D (l 61464544) (l 60474541))) (D .N (D (l 60464544) (l 60464541)))) (D .N (D (l 60454544) (l 59454541)))) .N) .N) (B (B (B (B (D .N (D (l 60464544) (l 59474541))) (D .N (D (l 60464544) (l 59464541)))) (D .N (D (l 60454544) (l 59454541)))) .N) .N)) (A (B (B (B (B (l 59464542) (D .N (D (l 60464544) (l 59464541)))) (B (D .N (D (l 60454544) (l 59464541))) (D .N (D (l 60454544) (l 59454541))))) .N) .N) (B (B (B (l 59464542) (B (l 59454542) (l 59454542))) .N) .N)))))) (A (C (C (A (A (D .N (D (l 60464644) (l 59474741))) (D .N (D (l 60464644) (l 59474741)))) (A (D .N (D (l 60464644) (l 59474741))) (D .N (D (l 59464645) (l 58474741))))) (A (A (B (D .N (D (l 60464644) (l 59464641))) .N) (B (D .N (D (l 60464644) (l 59464641))) .N)) (A (B (D .N (D (l 59464644) (l 59464641))) .N) (B (D .N (D (l 59464644) (l 58464641))) .N)))) (C (A (A (B (B (B (B (D .N (l 59474542)) (D .N (D (l 60464544) (l 59464541)))) (D .N (D (l 60454544) (l 59464641)))) .N) .N) (B (B (B (B (l 59474542) (l 59464542)) (D .N (D (l 59454544) (l 59464641)))) .N) .N)) (A (B (B (B (l 58464542) (l 58454542)) .N) .N) (B (l 58454542) .N))) (A (A (B (B (B (l 59464542) (l 59454542)) .N) .N) (B (B (B (l 59464542) (l 58454542)) .N) .N)) (A (l 58454542) (l 58454542))))) (C (A (C (A (D .N (D (l 58464645) (l 58474741))) (D .N (D (l 58464645) (l 57474741)))) (A (B (l 58464642) .N) (l 57464642))) (C (A (D .N (D (l 57464645) (l 57474741))) (D .N (D (l 57464645) (l 56474741)))) (A (l 57464642) (l 56464642)))) (A (C (A (l 57454542) (l 57454642)) (l 57454542)) (C (A (l 56464642) (l 56464642)) (l 56454542))))))) (A (C (C (A (B (B (B (B (A (l 61474441) (A (A (l 61474441) (D .N (D (l 62464443) (l 61474441)))) (A (D .N (D (l 62464443) (l 61474441))) (D .N (D (l 62464443) (l 61474441)))))) (A (l 61464441) (A (A (l 61464441) (D .N (D (l 62464443) (l 61464441)))) (A (D .N (D (l 62464443) (l 61464441))) (D .N (D (l 62464443) (l 61464441))))))) (B (A (A (l 61454441) (A (l 61454441) (l 61454441))) (A (A (D .N (D (l 62454443) (l 61454441))) (D .N (D (l 62454443) (l 61454441)))) (A (D .N (D (l 62454443) (l 61454441))) (D .N (D (l 62454443) (l 60454441)))))) (A (A (l 61454441) (A (l 61454441) (l 61454441))) (A (A (D .N (D (l 62444443) (l 60454441))) (D .N (D (l 62444443) (l 60454441)))) (A (D .N (D (l 61444443) (l 60454441))) (D .N (D (l 61444443) (l 60454441)))))))) (A (A (l 60444441) (A (B (l 61444441) .N) (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N))) (A (A (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N) (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N)) (A (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N) (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N))))) .N) (A (B (B (B (A (B (A (D .N (D (l 62464443) (l 61474441))) (D .N (D (l 62464443) (l 61474441)))) (A (D .N (D (l 62464443) (l 61464441))) (D .N (D (l 62464443) (l 61464441))))) (B (A (D .N (D (l 62464443) (l 61474441))) (D .N (D (l 62464443) (l 61474441)))) (A (D .N (D (l 62464443) (l 61464441))) (D .N (D (l 62464443) (l 61464441)))))) (A (B (A (D .N (D (l 62454443) (l 60454441))) (D .N (D (l 62454443) (l 60454441)))) (A (D .N (D (l 61444443) (l 60454441))) (D .N (D (l 61444443) (l 60454441))))) (B (A (D .N (D (l 62454443) (l 60454441))) (D .N (D (l 61454443) (l 60454441)))) (A (D .N (D (l 61454443) (l 60454441))) (D .N (D (l 61454443) (l 60454441))))))) (A (A (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N) (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N)) (A (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N) (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N)))) .N) (A (A (B (B (B (B (D .N (D (l 62464443) (l 61474441))) (D .N (D (l 62464443) (l 61464441)))) (B (D .N (D (l 61454443) (l 60454441))) (D .N (D (l 61454443) (l 60454441))))) (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N)) .N) (B (B (B (B (D .N (D (l 62464443) (l 61474441))) (D .N (D (l 62464443) (l 60464441)))) (B (D .N (D (l 61454443) (l 60454441))) (D .N (D (l 61454443) (l 60454441))))) (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N)) .N)) (A (B (B (B (B (D .N (D (l 62464443) (l 61474441))) (D .N (D (l 61464443) (l 60464441)))) (B (D .N (D (l 61454443) (l 60454441))) (D .N (D (l 61454443) (l 60454441))))) (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N)) .N) (B (B (B (B (D .N (D (l 62464443) (l 60474441))) (D .N (D (l 61464443) (l 60464441)))) (B (D .N (D (l 61454443) (l 60454441))) (D .N (D (l 61454443) (l 60454441))))) (B (B (D .N (D (l 61444443) (l 60444441))) .N) .N)) .N))))) (A (B (B (B (B (A (l 61474341) (A (l 61474341) (l 61474341))) (A (l 61464341) (A (l 61464341) (A (D .N (D (l 62464443) (l 61464341))) (D .N (D (l 62464443) (l 61464341))))))) (B (A (l 61454341) (A (A (l 61454341) (D .N (D (l 61454443) (l 60464441)))) (A (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 61454443) (l 60464441)))))) (A (l 60454441) (A (A (l 60454441) (D .N (D (l 61454443) (l 60454441)))) (A (D .N (D (l 61454443) (l 60454441))) (D .N (D (l 61454443) (l 60454441)))))))) (A (D .N (D (l 61444443) (l 60444441))) (A (D .N (D (l 61444443) (l 60444441))) (A (D .N (D (l 61444443) (l 60444441))) (D .N (D (l 61444443) (l 60444441))))))) .N) (A (B (B (B (A (B (A (D .N (D (l 62464343) (l 61474341))) (D .N (D (l 62464343) (l 61474341)))) (A (D .N (D (l 62464443) (l 60464341))) (D .N (D (l 62464443) (l 60464341))))) (B (A (D .N (D (l 62464443) (l 61474341))) (D .N (D (l 62464443) (l 61474341)))) (A (D .N (D (l 62464443) (l 60464441))) (D .N (D (l 61464443) (l 60464341)))))) (A (B (A (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 61454443) (l 60464441)))) (A (D .N (D (l 61454443) (l 60454441))) (D .N (D (l 61454443) (l 60454441))))) (B (A (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 61454443) (l 60464441)))) (A (D .N (D (l 61454443) (l 60454441))) (D .N (D (l 61454443) (l 60454441))))))) (A (A (D .N (D (l 61444443) (l 60444441))) (D .N (D (l 61444443) (l 59444441)))) (A (D .N (D (l 61444443) (l 59444441))) (D .N (D (l 61444443) (l 60444441)))))) .N) (A (B (B (B (A (B (D .N (D (l 62464443) (l 61474341))) (D .N (D (l 61464443) (l 60464341)))) (B (D .N (D (l 62464443) (l 60474341))) (D .N (D (l 61464443) (l 60464341))))) (A (B (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 61454443) (l 60454441)))) (B (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 61454443) (l 60454441)))))) (A (D .N (D (l 61444443) (l 59444441))) (D .N (D (l 60444443) (l 59444441))))) .N) (A (B (B (B (B (D .N (D (l 61464443) (l 60474341))) (D .N (D (l 61464443) (l 60464341)))) (B (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 61454443) (l 60454441))))) (D .N (D (l 60444443) (l 59444441)))) .N) (B (B (B (B (D .N (D (l 61464443) (l 60474341))) (D .N (D (l 61464443) (l 60464441)))) (B (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 61454443) (l 60454441))))) (D .N (D (l 60444443) (l 59444441)))) .N)))))) (C (A (B (B (B (B (l 61474341) (l 60464341)) (B (A (l 60464341) (A (l 60464341) (l 60464341))) (A (l 60454341) (A (l 60454341) (A (l 60454341) (D .N (l 60454341))))))) (B (B (D .N (D (l 61444343) (l 60444341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (D (l 60434342) (l 59444440)))))) .N) (A (B (B (B (A (B (l 61474341) (l 60464341)) (B (l 61474341) (l 60464341))) (A (B (A (D .N (D (l 61454343) (l 60464341))) (D .N (D (l 61454343) (l 60464341)))) (A (D .N (D (l 61454343) (l 60454341))) (D .N (D (l 61454343) (l 60454341))))) (B (A (D .N (D (l 61454343) (l 60464341))) (D .N (D (l 61454343) (l 60464341)))) (A (D .N (D (l 61454343) (l 60454341))) (D .N (D (l 61454343) (l 60454341))))))) (B (A (B (A (D .N (D (l 61444343) (l 60444341))) (D .N (D (l 60444343) (l 60444341)))) (A (D .N (D (l 60444343) (l 59444341))) (D .N (D (l 60444343) (l 59444341))))) (B (A (D .N (D (l 60444343) (l 59444341))) (D .N (D (l 60444343) (l 60444341)))) (D .N (D (l 60444343) (l 59444341))))) (A (A (D .N (D (l 60434343) (l 59434341))) (D .N (D (l 60434343) (l 59434341)))) (D .N (D (l 60434343) (D (l 59434342) (l 59434440))))))) .N) (A (A (B (B (B (l 60464341) (B (D .N (D (l 61454343) (l 60464341))) (D .N (D (l 61454343) (l 60454341))))) (B (B (D .N (D (l 60444343) (l 59444341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (l 59434341))))) .N) (B (B (B (B (l 60474341) (l 60464341)) (B (D .N (D (l 61454343) (l 60464341))) (D .N (D (l 61454343) (l 60454341))))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (l 59434341))))) .N)) (A (B (B (B (l 60464341) (B (D .N (D (l 61454343) (l 60464341))) (D .N (D (l 60454343) (l 59454341))))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (l 59434341))))) .N) (B (B (B (l 60464341) (B (l 60464341) (D .N (D (l 60454343) (l 59454341))))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (l 59434341))))) .N))))) (A (B (B (B (l 60464341) (B (l 60464341) (D .N (l 60454341)))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (D (l 59434342) (l 59434340)))))) .N) (A (A (B (B (B (l 60464341) (B (l 60464341) (D .N (l 60454341)))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (D (l 59434342) (l 59434340)))))) .N) (B (B (B (l 60464341) (B (l 60464341) (D .N (l 60454341)))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (D (l 59434342) (l 58434340)))))) .N)) (A (A (B (B (B (l 60464341) (B (l 60464341) (l 59454341))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (D (l 59434342) (l 58434340)))))) .N) (B (B (B (l 60464341) (B (l 60464341) (l 59454341))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 59434343) (D (l 59434342) (l 58434340)))))) .N)) (A (B (B (B (l 60464341) (l 59454341)) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 59434343) (D (l 59434342) (l 58434340)))))) .N) (B (B (l 59454341) (B (B (l 59454341) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 59434343) (l 58434341))))) .N))))))) (A (A (C (C (A (A (B (B (B (B (D .N (D (l 61464443) (l 60474441))) (D .N (D (l 61464443) (l 60464441)))) (B (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 61454443) (l 60454441))))) (B (B (D .N (D (l 61444443) (l 59444441))) .N) .N)) .N) (B (B (B (B (D .N (D (l 61464443) (l 60474441))) (D .N (D (l 61464443) (l 60464441)))) (B (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 61454444) (l 60454441))))) (B (B (D .N (D (l 60444443) (l 59444441))) .N) .N)) .N)) (B (B (B (B (A (D .N (D (l 61464443) (l 60474441))) (l 60474441)) (A (D .N (D (l 61464443) (l 60464441))) (D .N (D (l 61464443) (l 60464441))))) (B (A (D .N (D (l 61454444) (l 60464441))) (D .N (D (l 60454444) (l 59464441)))) (A (D .N (D (l 60454444) (l 59454441))) (D .N (D (l 60454444) (l 59454441)))))) (A (B (B (D .N (D (l 60444444) (l 59444441))) .N) .N) (B (B (D .N (D (l 60444444) (l 59444441))) .N) .N))) .N)) (A (A (B (B (B (B (l 60474341) (D .N (D (l 61464443) (l 60464441)))) (B (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 60454443) (l 60454441))))) (D .N (D (l 60444443) (l 59444441)))) .N) (B (B (B (B (l 60474341) (D .N (D (l 61464443) (l 60464441)))) (B (D .N (D (l 61454443) (l 60464441))) (D .N (D (l 60454443) (l 59454441))))) (D .N (D (l 60444443) (l 59444441)))) .N)) (B (B (B (A (l 60464441) (l 60464441)) (A (B (D .N (D (l 60454443) (l 59464441))) (D .N (D (l 60454443) (l 59454441)))) (B (l 59464441) (l 59454441)))) (A (D .N (D (l 60444443) (l 59444441))) (D .N (D (l 60444443) (l 59444441))))) .N))) (C (A (A (B (B (B (l 60464341) (B (l 60464341) (D .N (D (l 60454343) (l 59454341))))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 60434343) (l 59434341))))) .N) (B (B (B (l 60464341) (B (l 59464341) (l 59454341))) (B (B (D .N (D (l 60444343) (l 59454341))) (D .N (D (l 60444343) (l 59444341)))) (D .N (D (l 59434343) (l 59434341))))) .N)) (B (B (B (l 60464341) (l 59454341)) (B (A (B (l 59454341) (D .N (D (l 59444343) (l 59444341)))) (l 58444341)) (A (D .N (D (l 59434343) (l 59434341))) (l 58434341)))) .N)) (A (A (B (B (l 59454341) (B (B (l 59454341) (D .N (l 59444341))) (D .N (D (l 59434343) (l 58434341))))) .N) (B (B (l 59454341) (B (B (l 59454341) (l 59444341)) (D .N (D (l 59434343) (l 58434341))))) .N)) (B (B (l 59454341) (B (l 58444341) (A (D .N (l 58434341)) (l 58434341)))) .N)))) (C (C (A (A (B (B (B (B (l 60474441) (D .N (D (l 61464444) (l 60464441)))) (B (D .N (D (l 60454444) (l 59464441))) (D .N (D (l 60454444) (l 59454441))))) (B (B (D .N (D (l 60444444) (l 59444441))) .N) .N)) .N) (B (B (B (l 60464441) (B (D .N (D (l 60454444) (l 59464441))) (D .N (D (l 60454444) (l 59454441))))) (B (B (D .N (D (l 60444444) (l 59444441))) .N) .N)) .N)) (A (B (B (B (l 59464442) (B (l 59454441) (l 59454442))) (B (B (D .N (D (l 59444444) (l 59444441))) .N) .N)) .N) (B (B (l 59454442) (l 58444442)) .N))) (A (A (B (B (B (l 59464441) (l 59454441)) (D .N (D (l 60444443) (l 59444441)))) .N) (B (B (l 59454441) (D .N (D (l 59444443) (l 58444441)))) .N)) (A (B (B (l 59454441) (l 58444441)) .N) (B (B (l 58454441) (l 58444441)) .N)))) (C (A (A (B (B (l 59454341) (B (l 58444341) (l 58434341))) .N) (B (B (l 59454341) (l 58444341)) .N)) (A (B (B (l 59454341) (l 58444341)) .N) (l 58444341))) (A (A (B (B (l 59454341) (l 58434341)) .N) (B (B (l 58454341) (l 58434341)) .N)) (A (B (B (l 58454341) (l 58434341)) .N) (l 58444341)))))) (C (A (C (A (A (B (B (l 58454442) (l 58444442)) .N) (B (l 58454442) .N)) (l 58454442)) (A (A (l 58444441) (l 58444441)) (l 57444442))) (A (C (l 57454542) (l 56454442)) (C (l 56454542) (l 56454442)))) (A (C (A (l 58444341) (l 57444341)) (A (l 57444341) (l 57444341))) (A (l 56444341) (l 55444342)))))))
def c6 : CT := (B (B (A (l 61534040) (A (l 61534040) (l 58524140))) (A (C (A (l 60484240) (B (l 61504140) (A (l 60484240) (l 60484240)))) (l 59484040)) (A (A (C (l 60484241) (l 59484040)) (l 59484141)) (A (l 58484141) (l 55484141))))) (B (A (C (B (A (C (l 59454241) (l 59454240)) (C (A (B (l 60464241) (A (l 59454241) (l 59454241))) (A (B (l 60464241) (l 59454241)) (l 59454241))) (A (l 59454240) (l 59454240)))) (C (A (B (D .N (C (B (l 59454241) (l 59444241)) (l 59444241))) (D .N (C (B (A (l 59444241) (A (l 59444241) (l 59444241))) (A (l 59434241) (A (l 59434241) (l 59434241)))) (l 58434241)))) (A (B (D .N (A (C (B (l 59454241) (l 59444241)) (l 59444241)) (C (B (l 59454241) (l 59444241)) (l 59444241)))) (D .N (C (A (B (A (l 59444241) (D .N (D (l 59434242) (l 59444240)))) (A (D .N (D (l 59434242) (l 58434340))) (D .N (D (l 59434242) (l 58434340))))) (B (A (l 59444241) (D .N (D (l 59434242) (l 58444240)))) (A (D .N (D (l 59434242) (l 58434340))) (D .N (D (l 59434242) (l 58434340)))))) (A (l 58434241) (l 58434241))))) (A (B (D .N (A (C (l 59444241) (l 59444241)) (C (B (l 59454241) (l 59444241)) (l 59444241)))) (D .N (A (C (B (D .N (D (l 59434242) (l 58444240))) (D .N (D (l 59434242) (l 58434340)))) (l 58434241)) (C (B (D .N (D (l 59434242) (l 58444240))) (D .N (D (l 59434242) (l 58434340)))) (l 58434241))))) (B (D .N (A (l 59444241) (l 59444241))) (D .N (A (C (B (l 58444241) (D .N (D (l 59434242) (l 58434340)))) (l 58434241)) (C (B (l 58444241) (l 58434241)) (l 58434241)))))))) (A (D .N (l 58434241)) (D .N (A (B (l 58444141) (A (l 58434241) (l 58434241))) (A (B (l 58444241) (l 58434241)) (l 58434241))))))) (D .N (A (l 58434140) (B (l 58464040) (C (A (l 58434140) (l 58434140)) (l 57444040)))))) (A (C (A (B (A (C (l 59454241) (l 58454240)) (l 59454241)) (C (A (A (B (l 58444241) (D .N (C (l 58434241) (l 58434241)))) (B (l 58444241) (D .N (l 58434241)))) (B (l 58444241) (D .N (l 58434241)))) (A (l 58434240) (l 57434240)))) (B (l 58454241) (C (A (l 58434241) (l 57434241)) (l 57434240)))) (A (D .N (l 57434140)) (l 57444140))) (C (A (B (l 57454241) (l 57434241)) (l 55444241)) (l 55444140)))) (C (A (C (A (C (D .N (A (l 58424241) (A (l 58424241) (A (l 58424241) (l 58424341))))) (D .N (A (l 58424241) (A (l 58424241) (l 58424241))))) (C (A (D .N (A (A (B (B (D .N (D (l 59424242) (l 58434340))) .N) .N) (B (B (D .N (D (l 59424242) (l 58434340))) .N) .N)) (A (B (B (D .N (D (l 59424242) (l 58434340))) .N) .N) (B (B (D .N (D (l 59424242) (l 58434340))) .N) .N)))) (A (D .N (A (B (B (D .N (D (l 59424242) (l 58434340))) .N) .N) (B (B (D .N (D (l 59424242) (l 58434340))) .N) .N))) (D .N (A (B (B (D .N (D (l 58424242) (l 58434340))) .N) .N) (B (B (D .N (D (l 58424242) (l 58434340))) .N) .N))))) (D .N (A (A (A (l 58424241) (B (B (B (l 58434241) (l 58424241)) .N) .N)) (A (B (B (B (l 58434241) (l 58424241)) .N) .N) (B (B (B (l 58434241) (l 58424241)) .N) .N))) (A (A (B (B (B (l 58434241) (D .N (D (l 58424242) (l 58424240)))) .N) .N) (B (B (B (l 58434241) (D .N (D (l 58424242) (l 58424240)))) .N) .N)) (A (l 58424241) (l 58424241))))))) (D .N (A (C (A (l 58424241) (A (l 58424241) (l 58424241))) (A (l 57424141) (A (l 57424141) (l 57424141)))) (C (A (A (A (l 58424241) (l 58424241)) (A (l 57424241) (l 57424241))) (A (A (l 57424241) (B (B (l 58424241) (l 57424241)) .N)) (l 57424241))) (A (A (A (l 57424141) (l 57424141)) (A (l 57424141) (l 57424141))) (A (A (l 57424141) (l 57424141)) (l 57424141))))))) (A (A (C (A (C (D .N (A (l 58434341) (l 58434341))) (D .N (l 58424241))) (C (l 57434341) (l 57424240))) (D .N (C (A (l 57424241) (l 57424241)) (A (l 57424141) (l 57424141))))) (C (A (l 57424241) (l 57424241)) (D .N (l 57424241)))) (C (A (l 57424241) (l 55434341)) (A (l 56424240) (l 54424241))))) (A (D .N (B (A (C (l 57424140) (l 56424040)) (C (A (B (l 57424140) (l 57424140)) (A (l 57424140) (l 57424140))) (A (l 56424040) (l 56424040)))) (C (A (l 56414140) (A (C (l 57414140) (l 56414140)) (C (l 57414140) (l 56414140)))) (A (l 56404040) (B (A (l 56414040) (l 56414040)) (A (l 56404040) (l 56404040))))))) (A (D .N (B (A (C (l 57424141) (l 56424040)) (l 56424141)) (A (C (l 56414140) (l 55414040)) (l 56414140)))) (B (A (l 55424140) (l 54424140)) (D .N (l 54414141))))))))
def c7 : CT := (D (D (B (C (D (B (l 62534736) (l 60474837)) (l 58484834)) (D (C (B (l 60534437) (A (l 59484438) (A (l 59484438) (l 57484438)))) (B (l 59534037) (A (l 58484138) (A (l 58484138) (l 56484138))))) (l 56484235))) (D (B (B (A (B (D (B (A (l 58474138) (A (l 58474138) (l 58474238))) (A (l 58474138) (A (l 58474138) (l 58474138)))) (l 57474137)) (D (B (A (l 58464138) (A (l 58464138) (l 58464138))) (A (l 58464139) (A (l 58464139) (l 58464139)))) (l 57464137))) (A (A (B (D (l 58474238) (l 57474137)) (D (l 57464139) (l 57464137))) (B (l 57474138) (l 57464138))) (B (l 55474238) (l 55464138)))) (A (D (B (B (A (l 57454139) (A (l 57454139) (l 57454139))) (A (l 57454139) (A (l 57454139) (l 57454139)))) (A (B (l 57444139) (l 57444039)) (B (C .N (C (l 58444338) (C (l 57444239) (l 57444039)))) (C .N (C (l 58434339) (C (l 57444239) (l 57444039))))))) (l 56444137)) (A (A (D (B (l 57454139) (B (l 57444139) (l 56444039))) (l 56444137)) (B (D (l 57454139) (l 56454137)) (D (l 56444139) (l 55444137)))) (B (A (l 56454138) (l 54454139)) (A (l 55444138) (l 54444139)))))) (B (A (D (C .N (B (B (A (l 57434139) (A (l 57434139) (l 57434139))) (A (l 56434139) (A (l 56434139) (l 56434139)))) (A (l 56424139) (B (A (l 56424139) (l 56424139)) (A (l 56424039) (l 56424039)))))) (C .N (l 55424137))) (A (D (A (C .N (B (l 56434139) (l 56424139))) (C .N (l 56424139))) (A (l 55424038) (l 55424038))) (D (A (l 55424039) (l 54424040)) (l 53424038)))) (C .N (A (D (B (A (l 56414039) (A (l 56414039) (B (l 56414039) (l 55414039)))) (A (l 55404039) (D (A (l 55404040) (l 55404040)) (A (l 55404039) (l 55404039))))) (B (l 55414038) (l 54404038))) (A (D (A (B (l 55414039) (l 55404039)) (l 55404039)) (l 54404038)) (D (l 53414140) (l 53414038))))))) (B (B (l 55464135) (A (l 55444135) (l 55444035))) (C .N (B (A (l 54424136) (l 54424136)) (A (l 54404036) (A (l 54404136) (l 52414136)))))))) (B (l 54484330) (l 52424131))) (D (l 49434326) (l 47444421)))
def c8 : CT := (C (D .N (D (D (D (B (D (l 57483939) (l 56483837)) (D (B (A (l 56443939) (A (l 56443939) (l 54443939))) (A (B (D (A (l 56424040) (A (l 56424040) (l 56424040))) (A (l 55423939) (l 55423939))) (D (A (l 55404040) (B (A (l 55414040) (l 55414040)) (A (l 55404040) (l 55404040)))) (A (l 55403939) (D (A (l 55403939) (l 55403939)) (A (l 54403939) (l 54403939)))))) (A (A (B (l 55423939) (D (l 55404040) (l 54403939))) (B (l 55423939) (l 54403939))) (l 53413940)))) (B (A (l 55443838) (A (l 55443838) (l 53443838))) (A (D (B (l 55423938) (D (A (l 54403938) (A (l 54403938) (l 54403938))) (A (l 54403938) (A (l 54403938) (l 54403938))))) (D (B (l 54423937) (A (l 54413937) (A (l 54413937) (l 53403937)))) (B (l 54433837) (A (l 53413937) (l 53413937))))) (A (D (A (l 54413938) (l 54413938)) (A (l 53413937) (l 53413937))) (D (l 52413938) (l 52413937))))))) (D (B (l 55493735) (D (B (A (l 54453836) (l 54453836)) (A (D (B (l 54433836) (l 53413837)) (B (l 53433836) (l 53413836))) (A (A (l 53413837) (l 53413837)) (l 52413837)))) (B (l 53453735) (A (D (l 52413836) (l 52413835)) (A (D (l 52413836) (l 52413835)) (l 51413836)))))) (B (l 54483634) (D (B (l 53453735) (A (D (l 52413835) (l 52413735)) (A (l 52413735) (l 51413735)))) (D (B (l 52453734) (A (l 51413734) (A (l 51413734) (l 50413734)))) (B (l 52453733) (A (l 51413734) (A (l 51413734) (l 50413734))))))))) (C (C (D (l 51413933) (l 50423930)) (D (l 51413634) (l 49423631))) (D (l 50423434) (l 48423231)))) (D (C (l 47423727) (l 45423227)) (l 43413423)))) (D .N (D .N (D (l 43412728) (C (l 41402824) (l 39382424))))))
def c9 : CT := (B (C .N (C (D .N (D (C (D (C (D (C (D (A (C (A (l 55404039) (D (A (l 55404040) (l 55404040)) (A (l 54404039) (l 54404039)))) (A (l 54393939) (C (A (l 54393939) (l 54393939)) (A (l 54393939) (l 54393939))))) (A (A (C (l 54404039) (l 54393939)) (l 54393939)) (l 52393939))) (A (C (A (l 54404038) (A (l 54404038) (l 54404038))) (A (l 53393938) (D (A (l 54393938) (l 54393938)) (l 53393937)))) (A (A (l 53393938) (l 53393938)) (l 52393938)))) (C (A (C (A (l 53393938) (A (l 53393938) (l 53393938))) (A (l 53393838) (A (l 53393838) (l 53393838)))) (A (A (l 53393838) (l 53393838)) (l 52393838))) (A (C (A (l 53393838) (A (l 53393838) (l 52393838))) (A (l 52383838) (A (l 52383838) (l 52383737)))) (A (A (l 52383838) (l 52383838)) (l 51393838))))) (C (A (D (l 53393937) (l 52393935)) (A (l 52393936) (l 51393936))) (D (A (C (l 52393837) (A (l 52383837) (C (l 52393837) (D (l 52383837) (l 52383836))))) (A (A (l 52383837) (l 52383837)) (l 51393837))) (A (l 51383835) (A (l 51383835) (l 50383836)))))) (C (C (A (C (A (B (B (l 51383736) (l 51373736)) .N) (A (A (B (B (l 51383736) (l 51373736)) .N) (B (B (l 51383736) (l 51373736)) .N)) (A (A (B (B (l 51383736) (l 51373736)) .N) (B (B (l 51383736) (l 51373736)) .N)) (A (B (B (l 51383736) (l 51373736)) .N) (B (B (l 51383736) (l 51373736)) .N))))) (A (B (l 51383736) .N) (A (A (l 51383736) (l 51383736)) (A (A (l 51383736) (l 51383736)) (l 51383736))))) (A (C (A (A (A (B (B (l 51383736) (l 51373736)) .N) (B (l 51383736) .N)) (l 51383736)) (l 51383736)) (A (l 51383736) (l 51383736))) (C (l 50383736) (l 50383736)))) (A (C (A (l 51383736) (A (l 51383736) (A (l 51383736) (l 51383736)))) (A (l 50383636) (A (l 50383636) (l 50383636)))) (A (C (A (l 51383736) (l 50383736)) (A (l 50383636) (l 50383636))) (l 50383736)))) (C (A (C (A (l 50373636) (A (l 50373636) (l 50373636))) (A (l 50373636) (A (l 50373636) (l 50373636)))) (A (C (l 50373636) (l 50373636)) (l 49373636))) (C (A (l 50373535) (A (l 49373535) (l 49373535))) (A (l 49373535) (A (l 49373535) (l 48373535))))))) (D (C (l 51383834) (C (A (l 50373734) (A (l 49373734) (l 49383734))) (D (C (A (l 49373634) (A (l 49373634) (l 49373635))) (A (C (l 49373635) (l 49373535)) (A (l 49373635) (l 48373635)))) (A (l 48373633) (l 48373633))))) (C (l 49383831) (l 47373632)))) (C (B (B (C (B (l 48403532) (A (B (l 48393432) (l 48393532)) (A (l 48393532) (l 48393532)))) (l 48393332)) (C (B (A (B (C (B (l 48383532) (A (l 48383532) (C (l 48383532) (l 48383532)))) (l 48383432)) (C (B (A (l 48373532) (C (A (l 48373532) (l 48373532)) (l 48373532))) (A (C (D .N (l 48373532)) (l 47373532)) (C (A (D .N (D (l 48373534) (l 47373532))) (D .N (D (l 48373534) (l 47373532)))) (l 47373532)))) (l 47373432))) (A (B (C (A (l 48383532) (l 48383532)) (l 48383432)) (C (A (B (l 48373532) (C (l 48373532) (l 47373532))) (l 47373532)) (l 47373432))) (B (l 47383532) (C (l 47373532) (l 47373432))))) (A (B (C (B (A (C (D .N (D (l 48363534) (l 47373532))) (l 47373532)) (C (A (D .N (D (l 48363534) (l 47373532))) (D .N (D (l 48363534) (l 47373532)))) (l 47373532))) (A (C (D .N (D (l 48363534) (l 47363532))) (l 47363532)) (C (A (D .N (D (l 48363534) (l 47363532))) (D .N (D (l 48363534) (l 47363532)))) (l 47363532)))) (l 47363432)) (C (B (C (A (D .N (D (l 48363534) (l 47363532))) (A (D .N (D (l 48363534) (l 47363532))) (D .N (D (l 48363534) (l 47363532))))) (A (l 47363532) (l 47363532))) (C (A (D .N (D (l 48353534) (l 47363532))) (A (D .N (D (l 48353534) (l 47363532))) (D .N (D (l 48353534) (l 47363532))))) (A (l 47363532) (A (l 47363532) (l 47363532))))) (l 47363432))) (A (B (C (A (B (C (A (D .N (D (l 48363534) (l 47373532))) (l 47373532)) (l 47373532)) (C (A (D .N (D (l 48363534) (l 47363532))) (D .N (D (l 48363534) (l 47363532)))) (l 47363532))) (B (C (l 47373532) (l 47373532)) (C (A (l 47363532) (l 47363532)) (l 47363532)))) (l 47363432)) (C (A (B (C (A (D .N (D (l 48363534) (l 47363532))) (D .N (D (l 48363534) (l 47363532)))) (l 47363532)) (C (A (D .N (D (l 48353534) (l 47363532))) (D .N (D (l 48353534) (l 47363532)))) (l 47363532))) (B (C (A (D .N (D (l 48363534) (l 47363532))) (l 47363532)) (l 47363532)) (C (A (D .N (D (l 48353534) (l 47363532))) (l 47353532)) (l 47363532)))) (l 47363432))) (B (C (A (l 47363532) (l 47363532)) (l 47363432)) (C (A (B (l 47363532) (l 47363532)) (l 47363532)) (l 46363432)))))) (l 46363432))) (C (C (A (C (A (D .N (D (l 48353534) (l 47353532))) (A (D .N (D (l 48353534) (l 47353532))) (D .N (D (l 48353534) (l 47353532))))) (A (l 47353532) (D .N (D (l 48353534) (l 47353532))))) (A (C (A (A (D .N (D (l 48353534) (l 47353532))) (D .N (D (l 48353534) (l 47353532)))) (A (D .N (D (l 48353534) (l 47353532))) (D .N (l 47353532)))) (A (l 47353532) (l 47353532))) (C (A (l 47353532) (l 47353532)) (l 46353532)))) (A (C (l 47353532) (l 46353432)) (A (l 46353432) (l 46353432)))) (C (A (l 46343432) (l 46343432)) (l 46343332)))) (B (l 46363232) (B (l 45343232) (l 44323232))))) (D (B (C (l 45373728) (C (l 45363428) (l 44373228))) (B (D (l 44343330) (l 43343328)) (D (l 43323230) (l 42323228)))) (l 40333324)))) (D .N (D .N (D (D (B (l 44373030) (l 42323030)) (D (l 41333028) (l 40332927))) (C (l 39332925) (l 38322525))))))) (C .N (C .N (D .N (D .N (C (D (C (D (l 41303030) (l 41303028)) (l 39292828)) (D (l 38292927) (l 37292925))) (C (B (l 37292725) (l 36272725)) (B (l 36282525) (l 35262525)))))))))
def c10 : CT := (C (D (B (B (D (B (D (l 56585657) (A (l 57585554) .N)) (A (l 56565454) .N)) (C (B (l 56575449) (A (l 55555450) .N)) (D (l 55565151) (l 55554948)))) (C (A (D (l 54535353) (B (l 54545350) (l 53525250))) .N) (A (C (B (l 54545050) (l 53525050)) (l 52524848)) .N))) (B (A (A (A (l 55504949) (l 52504949)) (B (l 51514949) (l 50504747))) .N) (A (A (l 52484747) (B (l 49494747) (l 48484848))) .N))) (B (D (C (B (l 55555345) (A (l 52525245) .N)) (A (B (l 55554945) (C (l 52524945) (l 52524845))) .N)) (C (l 52525241) (A (l 52524842) .N))) (D (B (A (A (A (l 55504745) (l 52504745)) (D (l 50504746) (l 50504745))) .N) (D (A (A (l 52484746) (A (l 50474746) (l 48484846))) .N) (A (A (l 52474745) (A (l 50484845) (l 48484845))) .N))) (B (A (A (l 52504742) (l 50504842)) .N) (D (A (A (l 52474743) (l 48484843)) .N) (A (A (l 52484840) (l 48484841)) .N)))))) (C (B (A (B (C (B (l 56564542) (C (l 55554642) (l 55554542))) (l 55554442)) (C (B (C (B (A (l 54544642) .N) (A (A (l 55544642) (l 54544643)) .N)) (l 54544542)) (C (B (A (A (l 55534643) (l 53534643)) .N) (C (D .N (D (l 52524745) (l 52524741))) (A (A (l 55524642) (l 52524643)) .N))) (B (l 53534542) (C (A (A (l 55524542) (l 52524543)) .N) (l 52524542))))) (l 52524442))) .N) (C (B (A (A (A (A (B (C (l 56514643) (l 56514542)) (C (A (l 56504643) (l 56504643)) (l 56504542))) (B (C (l 55514643) (l 55514542)) (C (A (l 55504643) (l 55504643)) (l 55504542)))) (A (B (C (l 53514643) (l 53514542)) (C (A (l 54504643) (B (l 53504643) (l 54504643))) (l 53504543))) (B (C (A (l 53514643) (l 52514643)) (l 52514543)) (C (A (B (l 53514643) (l 53504643)) (B (l 52514643) (C (l 52504743) (l 52504643)))) (l 52504543))))) (B (C (B (l 52524643) (C (D .N (l 51514743)) (l 51514643))) (l 51514543)) (C (B (C (D .N (D (l 51514745) (l 51514742))) (l 50514643)) (C (D .N (D (l 50504745) (l 50504742))) (D .N (D (l 50504645) (l 50504642))))) (B (l 51514543) (C (D .N (D (l 50504645) (l 50504642))) (l 50504542)))))) .N) (A (A (A (A (B (C (A (B (l 56494642) (l 56494643)) (B (l 56494643) (l 56494643))) (l 55494542)) (C (A (B (C (l 56484743) (l 56484642)) (C (l 56474743) (l 56474642))) (B (C (l 55484743) (l 55484642)) (C (l 55474743) (l 55474642)))) (l 55474542))) (B (C (A (B (l 55494643) (l 55494643)) (B (l 55494643) (l 54494643))) (l 54494542)) (C (A (B (C (l 55484743) (l 55484643)) (C (l 55474743) (l 55474643))) (B (C (l 54484743) (l 54484643)) (C (l 54474743) (l 54474643)))) (l 54484542)))) (A (B (C (A (B (l 54494643) (l 54494643)) (B (l 53494643) (C (l 53494743) (l 53494643)))) (l 53494543)) (C (A (B (C (l 54484743) (l 54484643)) (C (l 54474743) (l 54474643))) (B (C (l 53484743) (l 53484643)) (C (D .N (l 53474742)) (l 53484643)))) (l 53484543))) (B (C (A (B (C (l 53494743) (l 53494643)) (C (l 53494743) (l 53494643))) (B (C (l 52494743) (l 52494643)) (C (D .N (l 52494743)) (l 52494643)))) (l 52494543)) (C (A (B (C (D .N (D (l 53484745) (l 53484742))) (l 53484643)) (C (D .N (D (l 53474745) (l 53484742))) (l 53484643))) (B (C (D .N (D (l 52484745) (l 52484742))) (l 52484643)) (C (D .N (D (l 52474745) (l 52484742))) (l 52484643)))) (A (l 53484543) (l 52484543)))))) (A (A (B (C (A (B (C (l 52494743) (l 52494643)) (C (D .N (D (l 52494745) (l 52494742))) (l 52494643))) (B (C (D .N (D (l 51494745) (l 51504742))) (l 51494643)) (C (D .N (D (l 51494745) (l 51494742))) (l 51494643)))) (l 51494543)) (C (A (B (C (D .N (D (l 52484745) (l 52484742))) (l 52484643)) (C (D .N (D (l 52474745) (l 52484742))) (l 52484643))) (B (C (D .N (D (l 51484745) (l 51484742))) (l 51484643)) (C (D .N (D (l 51474745) (l 51484742))) (l 51484643)))) (A (l 52484543) (l 51484543)))) (B (C (A (B (C (D .N (D (l 51494745) (l 51494742))) (l 51494643)) (C (D .N (D (l 51494745) (l 51494742))) (l 51494643))) (C (B (D .N (D (l 50494745) (l 50504742))) (D .N (D (l 50494745) (l 50494742)))) (B (l 50494643) (l 50494643)))) (A (l 51494543) (l 50494543))) (C (A (B (C (D .N (D (l 51484745) (l 51484742))) (l 51484643)) (C (D .N (D (l 51484745) (l 51484742))) (D .N (l 51484643)))) (B (C (D .N (D (l 50484745) (l 50484742))) (D .N (D (l 50484645) (l 50484742)))) (C (D .N (D (l 50484745) (l 50484742))) (D .N (D (l 50484645) (l 50484742)))))) (A (B (l 51484543) (l 51484543)) (B (l 50484543) (C (l 50484643) (l 50484542))))))) (A (C (B (A (C (B (D .N (D (l 49494745) (l 50504742))) (D .N (D (l 49494745) (l 50494742)))) (B (l 49494643) (D .N (D (l 49494645) (l 50494742))))) (C (D .N (D (l 49494745) (l 49494742))) (D .N (D (l 49494645) (l 49494742))))) (C (B (A (D .N (D (l 49484745) (l 50484742))) (D .N (D (l 49484745) (l 49484742)))) (A (D .N (D (l 49484745) (l 50484742))) (D .N (D (l 49484745) (l 49484742))))) (B (A (D .N (D (l 49484645) (l 50484742))) (D .N (D (l 49484645) (l 49484742)))) (A (D .N (D (l 49484645) (l 50484742))) (D .N (D (l 49484645) (l 49484742))))))) (B (A (B (l 49494543) (l 50494543)) (C (l 49494643) (l 49494542))) (B (A (C (l 49484643) (l 50484542)) (C (l 49484643) (l 49484542))) (C (A (l 49484643) (D .N (D (l 49484645) (l 49484642)))) (l 49484642))))) (C (A (C (D .N (D (l 48484745) (l 48484742))) (D .N (D (l 48484745) (l 48484742)))) (C (D .N (D (l 48484745) (l 48484742))) (D .N (D (l 48484745) (l 48484742))))) (A (C (B .N (B (D .N (D (l 48484645) (l 48484642))) (D .N (D (l 48484645) (l 48484642))))) (B .N (B (l 48484642) (l 48484642)))) (C (B .N (B .N (D .N (D (l 48484645) (l 48484642))))) (l 48484642))))))) .N)) (B (A (A (A (l 54504442) (l 52504442)) (B (l 51514442) (l 50504442))) .N) (A (A (A (l 54484442) (A (l 53484442) (l 52484442))) (A (A (l 51484442) (B (l 50494442) (l 50484442))) (A (B (l 49494442) (C (l 49484442) (l 49484442))) (A (C (l 48484542) (l 49484442)) (C (l 48484542) (l 48484442)))))) .N)))) (B (A (l 52524141) .N) (C (B (A (A (l 52504241) (l 50504341)) .N) (A (A (l 52484341) (A (l 50484341) (A (l 49484341) (l 48484341)))) .N)) (B (l 50504140) (A (A (l 52484140) (l 48484141)) .N))))))
def c11 : CT := (A (A (A (B (B (A (B (A (C .N (C (C (C (C (D .N (l 56474742)) (l 56474642)) (l 56474542)) (l 56474442)) (l 55474141))) (D (l 56474747) (D (l 56474545) (D (l 55474442) (l 55474241))))) (A (C .N (C (C (l 56464542) (l 55464442)) (l 55474141))) (D (l 56464746) (D (l 55464544) (D (l 55464442) (l 55474241)))))) (B (A (C .N (C (C (C (C (l 55474743) (l 55474643)) (l 55474542)) (l 55474442)) (l 54474141))) (D (l 55474747) (D (l 54474545) (D (l 54474442) (l 54474241))))) (A (C .N (C (C (l 55464542) (l 55474442)) (l 54474141))) (C .N (C (C (C (l 54464643) (l 54464542)) (l 54474442)) (l 54474141)))))) (A (B (A (C .N (C (C (l 56464542) (l 55464442)) (l 55464141))) (C .N (C (C (l 55464542) (l 55464442)) (l 54464141)))) (A (D (l 56454745) (D (l 56454544) (D (l 55454342) (l 55464241)))) (C .N (C (l 55454442) (l 54464141))))) (B (A (C .N (C (C (l 55464542) (l 54464442)) (l 54464141))) (C .N (C (C (l 54464542) (l 54464442)) (l 54464141)))) (A (C .N (C (l 54454442) (l 54464141))) (C .N (C (l 54454442) (l 54464141))))))) (A (B (B (A (C .N (C (l 55454442) (l 55454141))) (C .N (C (l 55454442) (l 54454141)))) (A (D (l 56454744) (D (l 55444444) (l 54454141))) (C .N (C (l 55444342) (l 54454141))))) (B (A (C .N (C (l 55444342) (l 54444141))) (D (l 56454644) (D (l 55444443) (l 54444141)))) (A (l 54444141) (l 54444141)))) (B (B (A (D (l 55454745) (D (l 55454444) (l 54454241))) (C .N (C (l 54454442) (l 53454141)))) (A (C .N (C (l 54444342) (l 54454141))) (C .N (C (l 54444342) (l 53454141))))) (B (A (C .N (C (l 54444342) (l 54444141))) (D (l 55444644) (D (l 54444443) (l 53444141)))) (A (l 54444141) (l 53444141)))))) (B (B (A (B (A (C .N (C (C (C (C (D .N (D (l 54474745) (l 54474742))) (l 54474643)) (l 54474542)) (l 54474442)) (l 53474141))) (C .N (C (C (C (C (D .N (D (l 54474745) (l 53474742))) (l 53474643)) (l 53474542)) (l 53474442)) (l 53474141)))) (A (C .N (C (C (C (l 54464643) (l 54464542)) (l 54474442)) (l 53474141))) (D (l 54474747) (D (l 53464544) (D (l 53474442) (l 53474241)))))) (B (A (D (l 53474747) (D (l 53474545) (D (l 53474443) (l 52474241)))) (C .N (C (C (C (C (D .N (D (l 52474745) (l 52474742))) (l 52474643)) (l 52474543)) (l 52474442)) (l 52484241)))) (A (C .N (C (C (C (l 53464643) (l 53474542)) (l 53474442)) (l 52474241))) (C .N (C (C (C (l 52464643) (l 52474543)) (l 52474442)) (l 52474241)))))) (A (B (A (C .N (C (C (l 54464542) (l 54464442)) (l 53464141))) (D (l 54464746) (D (l 53464544) (D (l 53464342) (l 53464241))))) (A (C .N (C (l 53454442) (l 53464141))) (C .N (C (l 53464442) (l 53464241))))) (B (A (C .N (C (C (l 53464542) (l 53464442)) (l 52464241))) (C .N (C (C (l 52464542) (l 52464442)) (l 52464241)))) (A (C .N (C (l 53464442) (l 52464241))) (C .N (C (l 52464442) (l 52464241))))))) (B (A (B (A (C .N (C (l 53454442) (l 53454141))) (D (l 54454745) (D (l 53454444) (D (l 53454342) (l 53454241))))) (A (C .N (C (l 53444342) (l 53454141))) (D (l 54454744) (D (l 53444444) (l 53454142))))) (B (A (D (l 53454745) (D (l 53454444) (D (l 53454343) (l 52454241)))) (C .N (C (l 52454442) (l 52454241)))) (A (D (l 53454645) (D (l 53444444) (D (l 52454342) (l 52454141)))) (C .N (C (l 52454342) (l 52454241)))))) (A (B (A (D (l 54444644) (D (l 54444443) (l 53444142))) (D (l 54444644) (D (l 53444443) (l 53444142)))) (A (l 53444141) (D (l 54444644) (l 53444142)))) (B (A (D (l 53444644) (D (l 53444444) (l 52444142))) (C .N (C (l 52444442) (l 52444241)))) (A (C .N (C (l 52444441) (l 52444241))) (C .N (C (l 52444441) (l 52444241))))))))) (B (A (B (A (B (A (D (l 52474747) (D (l 52474545) (D (l 52474443) (l 52474241)))) (C .N (C (C (C (C (D .N (D (l 51474745) (l 51474742))) (l 51474643)) (l 51474543)) (l 51474442)) (l 51484241)))) (A (C .N (C (C (C (l 52464643) (l 52474543)) (l 52474442)) (l 52474241))) (C .N (C (C (C (D .N (D (l 51464645) (l 51474742))) (l 51474543)) (l 51474442)) (l 51474241))))) (B (A (C .N (C (C (C (C (D .N (D (l 51474745) (l 51474742))) (D .N (D (l 51474645) (l 51474742)))) (C (l 51474643) (l 51474542))) (l 51474442)) (l 51474241))) (D (l 50474747) (D (l 50474545) (D (l 50474443) (l 50474241))))) (A (C .N (C (C (C (D .N (D (l 51464645) (l 51474742))) (C (l 51474643) (l 51474542))) (l 51474442)) (l 51474241))) (D (l 50474747) (D (l 50474544) (D (l 50474443) (l 50474241))))))) (A (B (A (C .N (C (C (l 52464543) (l 52464442)) (l 51464241))) (C .N (C (C (C .N (C (l 51464643) (l 51464542))) (l 51464442)) (l 51464241)))) (A (C .N (C (C (l 52464542) (l 52464442)) (l 51464241))) (C .N (C (C (l 51464642) (l 51464442)) (l 51464241))))) (B (A (D (l 51464746) (D (l 51464544) (D (l 51464343) (l 51464241)))) (C .N (C (C (C .N (C (D .N (D (l 50464644) (l 50464642))) (l 50464642))) (C (l 50464442) (l 50464342))) (l 50474241)))) (A (D (l 51464746) (D (l 51464544) (D (l 51464343) (l 51464241)))) (D (l 50464746) (D (l 50464544) (D (l 50464343) (l 50464241)))))))) (B (A (B (A (C .N (C (C (C (C (D .N (D (l 49474745) (l 50474742))) (D .N (D (l 50474745) (l 50474742)))) (C (D .N (D (l 50474645) (l 50474642))) (l 50474642))) (l 50474442)) (l 50484241))) (C .N (C (C (C (C (D .N (D (l 49474745) (l 49474742))) (D .N (D (l 49474745) (l 49474742)))) (C (D .N (D (l 49474645) (l 49474642))) (l 49474642))) (C (l 49474442) (l 49474342))) (l 49484241)))) (A (C .N (C (C (C (D .N (D (l 50474745) (l 50474742))) (C (D .N (D (l 50474645) (l 50474642))) (l 50474642))) (l 50474442)) (l 50474241))) (C .N (C (C (C (D .N (D (l 49474745) (l 49474742))) (C (D .N (D (l 49474644) (l 49474642))) (l 49474642))) (C (l 49474542) (l 49474442))) (l 49474241))))) (B (A (C .N (C (C (C (C (D .N (D (l 48474745) (l 48474742))) (D .N (D (l 48474745) (l 49474742)))) (C (D .N (D (l 48474645) (l 49474642))) (D .N (D (l 48474644) (l 49474642))))) (C (l 48474542) (l 49474442))) (l 49484241))) (C .N (C (C (C (C (D .N (D (l 48474745) (l 48474742))) (D .N (D (l 48474745) (l 48474742)))) (C (D .N (D (l 48474644) (l 48474642))) (D .N (D (l 48474644) (l 48474642))))) (C (C (l 48474542) (l 48474542)) (l 48484442))) (l 48484241)))) (A (D (l 48474747) (D (l 48474544) (D (l 49474443) (D (l 49474341) (l 49474241))))) (D (l 48474747) (D (D (l 48474645) (l 48474544)) (D (l 48474443) (D (l 48474342) (l 48474241)))))))) (A (B (A (D (l 49464746) (D (l 50464544) (D (l 50464343) (l 50464241)))) (D (l 49464646) (D (l 49464544) (D (l 49464343) (D (l 49464341) (l 49474241)))))) (A (C .N (C (C (l 50464642) (C (l 50464542) (l 50464442))) (l 50464241))) (C .N (C (C (D .N (D (l 49464644) (l 49464642))) (C (C (l 49464542) (l 49464542)) (l 49464442))) (l 49464241))))) (B (A (C .N (C (C (C .N (C (D .N (D (l 48464644) (l 49464642))) (D .N (D (l 48464644) (l 49464642))))) (C (C (D .N (l 49464542)) (l 49464542)) (l 49464442))) (l 49474241))) (C .N (C (C (C .N (C (D .N (D (l 48464644) (l 48464642))) (D .N (D (l 48464644) (l 48464642))))) (C (C (D .N (D (l 48464544) (l 48464542))) (l 48464542)) (l 48464442))) (C (l 48474241) (l 48474140))))) (A (C .N (C (C (D .N (D (l 48464644) (l 49464642))) (C (C (D .N (D (l 49464544) (l 49464542))) (l 49464542)) (l 49464442))) (C (l 49464241) (l 49464140)))) (C .N (C (C (D .N (D (l 48464644) (l 48464642))) (C (C (D .N (D (l 48464544) (l 48464542))) (l 48464542)) (l 48464442))) (C (l 48464241) (l 48464140))))))))) (A (B (A (B (A (C .N (C (l 52454442) (l 51454241))) (C .N (C (l 51454442) (l 51454241)))) (A (C .N (C (l 52454442) (l 51454241))) (D (l 51454645) (D (l 51444444) (D (l 51454343) (l 51454141)))))) (B (A (C .N (C (D .N (D (l 51454444) (l 51454442))) (l 51454241))) (D (l 50454645) (D (l 50454444) (D (l 50454343) (l 50464241))))) (A (D (l 51454645) (D (l 51454444) (D (l 51454343) (l 51454141)))) (C .N (C (l 50454442) (l 50454241)))))) (A (B (A (C .N (C (l 52444442) (l 51444241))) (D (l 51444644) (D (l 51444444) (D (l 51444343) (l 51444141))))) (A (C .N (C (l 51444441) (l 51444241))) (D (l 51444644) (D (l 51444444) (D (l 51444242) (l 51444141)))))) (B (A (D (l 51444644) (D (l 51444444) (D (l 51444343) (l 50454141)))) (D (l 50444644) (D (l 50444444) (D (l 50444343) (l 50454141))))) (A (D (l 51444544) (D (l 51444444) (D (l 51444243) (l 50444141)))) (C .N (C (l 50444441) (C (l 50444241) (l 50444140)))))))) (B (A (B (A (C .N (C (D .N (D (l 50454444) (l 50454442))) (l 50464241))) (D (l 49454645) (D (l 49454444) (D (l 49454343) (D (l 49454242) (l 49464241)))))) (A (C .N (C (D .N (l 50454442)) (C (l 50454241) (l 50454140)))) (C .N (C (D .N (D (l 49454444) (l 49454442))) (C (l 49454241) (l 49454140)))))) (B (A (C .N (C (D .N (D (l 49454444) (l 49454442))) (C (l 49464241) (l 49464140)))) (C .N (C (D .N (D (l 48454444) (l 48454442))) (C (l 48464241) (l 48464140))))) (A (C .N (C (D .N (D (l 49454444) (l 49454442))) (C (l 49454241) (l 49454140)))) (D (l 48454545) (D (l 48454444) (D (l 48454343) (D (l 48454242) (l 48454141)))))))) (A (B (A (C .N (C (l 50444442) (C (l 50444241) (l 50454140)))) (C .N (C (l 49444442) (C (l 49454241) (l 49454140))))) (A (C .N (C (l 50444441) (C (l 50444241) (l 50444140)))) (C .N (C (l 49444441) (C (l 49444241) (l 49444140)))))) (B (A (C .N (C (D .N (l 49444442)) (C (l 49454241) (l 49454140)))) (D (l 48454545) (D (l 48444444) (D (l 48444343) (D (l 48454242) (l 48454141)))))) (A (C .N (C (l 49444441) (C (l 49444241) (l 49444140)))) (D (l 48444544) (D (l 48444444) (D (l 48444243) (D (l 48444242) (l 48444141)))))))))))) (B (B (B (A (A (C .N (C (C (C (C (D .N (D (l 47474745) (l 47474742))) (A (D .N (D (l 47474745) (l 47474742))) .N)) (C (A (A (D .N (D (l 47474644) (l 47474642))) .N) .N) (A (D .N (D (l 47474644) (l 47474642))) .N))) (C (C (D .N (D (l 47474544) (l 47474542))) (l 47474542)) (l 48484442))) (l 48484241))) .N) .N) (A (A (D (l 48474747) (D (D (l 47474646) (l 47474544)) (D (D (l 47474443) (D (l 47474443) (l 47474342))) (D (D (C .N (C (l 47474442) (l 47474242))) (C .N (C (l 47474441) (l 47474241)))) (D (C .N (C (l 47474441) (l 47474241))) (C .N (C (l 47474440) (l 47474240)))))))) .N) .N)) (B (A (C .N (C (C (A (A (A (C .N (C (D .N (D (l 47464644) (l 47464642))) (D .N (D (l 47464644) (l 47464642))))) (C .N (C (D .N (D (l 47464644) (l 47464642))) (D .N (D (l 47464644) (l 47464642)))))) (D .N (D (l 46464644) (l 46464642)))) .N) (C (C (D .N (D (l 46464544) (l 46464542))) (D .N (D (l 46464544) (l 46464542)))) (C (D .N (D (l 46464444) (l 47474442))) (D .N (D (l 46464444) (l 47474442)))))) (C (C (D .N (C (l 47474342) (l 47474342))) (l 47474241)) (l 47474140)))) .N) (A (C .N (C (C (D .N (D (l 46464644) (l 46464642))) (C (C (D .N (D (l 46464544) (D (l 46464543) (l 46464641)))) (D .N (D (l 46464544) (D (l 46464543) (l 46464541))))) (C (D .N (D (l 46464444) (D (l 46464443) (l 46464441)))) (D .N (D (l 46464444) (D (l 46464443) (l 46464441))))))) (C (C (D .N (C (A (A (l 47464342) (l 46464342)) .N) (A (A (l 47464342) (l 46464342)) .N))) (D .N (l 46464242))) (D .N (l 46464141))))) .N))) (B (B (D (l 48464646) (D (A (A (A (l 47454444) (A (l 46454444) (l 46454444))) (D (l 46464646) (D (l 45454545) (l 45454444)))) .N) (D (D (D (A (A (A (l 47454443) (l 46454443)) (l 46464443)) .N) (A (A (A (l 47454443) (l 46464343)) (l 46464343)) .N)) (D (A (A (A (l 47464343) (A (l 47464343) (l 46464343))) (l 46464342)) .N) (A (A (A (l 47464342) (A (l 47464342) (l 46464342))) (C .N (C (l 46464442) (l 46464242)))) .N))) (D (D (A (A (A (l 47464242) (A (l 47464242) (C .N (l 46464342)))) (C .N (C (l 46464442) (l 46464242)))) .N) (C .N (C (A (A (l 46464441) (l 46464441)) .N) (C (C (l 46464341) (l 46464241)) (l 46464241))))) (D (C .N (C (l 46464441) (C (l 46464241) (l 46464141)))) (C .N (C (l 46464440) (C (l 46464241) (l 46464141))))))))) (D (l 48454545) (D (A (A (A (l 47454444) (l 46454444)) (D (l 46454545) (D (l 45454545) (l 45454444)))) .N) (D (D (D (A (A (A (l 47454443) (l 46454343)) (l 45454343)) .N) (A (A (A (l 47454343) (l 46454343)) (C .N (C (l 45454443) (l 45454343)))) .N)) (D (A (A (A (l 47454343) (l 46454343)) (C .N (C (l 45454443) (l 45454343)))) .N) (A (A (A (l 47454342) (A (l 47454342) (l 46454342))) (C .N (C (l 45454442) (l 45454242)))) .N))) (D (D (C .N (C (A (A (l 46454442) (l 45454442)) .N) (C (C (C (A (A (l 46454442) (l 45454442)) .N) (A (A (l 46454342) (l 45454342)) .N)) (C (A (A (l 46454342) (l 45454342)) .N) (A (A (l 46454242) (l 45454242)) .N))) (A (A (l 46454242) (l 45454242)) .N)))) (C .N (C (A (A (l 46454441) (l 45454441)) .N) (C (C (C (A (A (l 46454441) (l 45454441)) .N) (A (A (l 46454341) (l 45454342)) .N)) (C (A (A (l 46454341) (l 45454342)) .N) (A (A (l 46454242) (l 45454241)) .N))) (A (A (l 46454241) (l 45454241)) .N))))) (C .N (C (A (A (l 46454441) (l 45454441)) .N) (C (C (C (A (A (l 46454441) (l 45454441)) .N) (A (A (l 46454341) (l 45454341)) .N)) (C (A (A (l 46454341) (l 45454341)) .N) (A (A (l 46454241) (l 45454241)) .N))) (C (C (A (A (l 46454241) (l 45454241)) .N) (A (A (l 46454141) (l 45454141)) .N)) (D (l 45454141) (l 45454141))))))))))) (B (C .N (C (D .N (D (A (A (A (l 47444444) (l 46444444)) (A (l 45454444) (l 45454444))) .N) (D (D (D (A (A (l 46444443) (l 45454443)) .N) (A (A (l 46454443) (l 45454443)) .N)) (D (A (A (l 46454443) (l 45454443)) .N) (A (A (l 46454442) (l 45454442)) .N))) (D (D (A (A (l 46454442) (l 45454442)) .N) (A (A (l 46454441) (l 45454442)) .N)) (D (A (A (l 46454441) (l 45454441)) .N) (A (A (l 46454440) (l 45454441)) .N)))))) (C (C (C (D .N (A (A (A (l 47454342) (A (l 47454342) (l 46454442))) (A (A (D .N (D (l 46454442) (l 46454441))) (D .N (D (l 45454442) (l 45454441)))) (D .N (D (l 45454442) (l 45454441))))) .N)) (D .N (A (A (A (l 47454342) (l 46454342)) (A (A (l 46454342) (l 45454342)) (D .N (D (l 45454342) (l 45454341))))) .N))) (D .N (C (A (A (A (l 47454342) (l 46454342)) (A (l 45454341) (l 45454341))) .N) (A (A (A (l 47454241) (l 46454241)) (A (l 45454241) (l 45454241))) .N)))) (D .N (C (C (A (A (l 46454241) (l 45454241)) .N) (A (A (l 46454141) (l 45454141)) .N)) (C (A (A (l 46454141) (l 45454141)) .N) (A (A (l 46454141) (l 45454141)) .N))))))) (D (l 48444544) (C .N (C (D (A (A (l 46444444) (A (l 45444444) (l 44444444))) .N) (D (D (D (A (A (l 46444443) (A (l 45444444) (l 44444444))) .N) (A (A (l 46444443) (A (l 45444443) (l 44444443))) .N)) (D (A (A (l 46444443) (A (l 45444443) (l 44444443))) .N) (A (A (l 46444442) (l 44444442)) .N))) (D (D (A (A (l 46444442) (l 44444442)) .N) (A (A (l 46444441) (l 44444442)) .N)) (D (A (A (l 46444441) (l 44444441)) .N) (A (A (l 46444440) (l 44444441)) .N))))) (C (C (C (A (A (A (A (l 48444342) (l 47444442)) (A (l 47444442) (D .N (D (l 46444442) (l 46444441))))) (A (A (D .N (D (l 46444442) (l 46444441))) (D .N (D (l 45444442) (l 45444441)))) (A (D .N (D (l 45444442) (l 45444441))) (D .N (D (l 44444442) (l 44444441)))))) .N) (A (A (A (l 47444342) (A (l 47444342) (l 46444342))) (A (A (l 46444342) (D .N (D (l 45444342) (l 45444341)))) (A (D .N (D (l 45444342) (l 45444341))) (D .N (D (l 44444342) (l 44444341)))))) .N)) (C (A (A (A (l 47444342) (l 46444342)) (A (A (l 46444341) (l 45444341)) (A (l 45444341) (l 44444341)))) .N) (A (A (A (l 47444241) (l 46444241)) (A (l 45444241) (l 44454241))) .N))) (C (C (A (A (l 46444241) (A (l 45444241) (l 44444241))) .N) (A (A (l 46444141) (A (l 45444141) (l 44454141))) .N)) (C (D .N (A (A (l 46444141) (l 45454141)) .N)) (D .N (A (A (l 46444141) (l 45454141)) .N))))))))))))
def c12 : CT := (A (A (B (A (A (B (C .N (l 54434141)) (l 53424040)) (B (C .N (l 53434141)) (l 53424040))) (A (B (A (l 53434141) (l 52434141)) (l 52424040)) (B (A (C .N (l 52434241)) (C .N (l 52434241))) (C .N (l 51424140))))) (A (C .N (l 52414140)) (C .N (D .N (l 51414141))))) (A (B (A (B (A (C .N (D .N (l 51434242))) (C .N (D .N (l 51434242)))) (C .N (l 51424140))) (B (A (D (l 51434543) (C .N (B (l 50434242) (l 50434141)))) (C .N (D .N (B (C .N (C (l 50434242) (l 50444141))) (l 50434141))))) (C .N (D .N (l 50424141))))) (C .N (D .N (A (l 51414141) (l 50414141))))) (B (A (B (D (l 49444544) (A (C .N (B (C .N (C (l 50434242) (l 50444141))) (l 50434141))) (C .N (B (C .N (C (l 49434242) (l 49444141))) (l 49434141))))) (C .N (D .N (A (l 50424141) (l 49424141))))) (B (A (C .N (D .N (B (D (l 49444444) (D (l 49434342) (l 49444241))) (C .N (C (l 49434242) (l 49434141)))))) (C .N (D .N (B (C .N (C (l 48444242) (l 48444141))) (C .N (C (l 48434242) (l 48434141))))))) (C .N (D .N (A (l 49424141) (B (l 48434141) (l 48424141))))))) (C .N (D .N (A (l 49414141) (l 48414141))))))) (A (B (A (B (A (D (l 48444444) (C .N (A (B (D (l 48444444) (D (l 48444342) (l 48444241))) (C .N (C (l 48434242) (l 48434141)))) (B (D (l 47444444) (D (l 47444242) (D (l 47444242) (l 47444141)))) (C .N (C (l 47434242) (l 47434141))))))) (D (l 47444444) (C .N (A (B (C .N (C (C (C (l 47434442) (l 47444342)) (l 47444241)) (l 47444141))) (D (l 47434343) (D (l 47434242) (D (l 47434242) (l 47434141))))) (B (C .N (C (C (C (D .N (D (l 46444442) (l 46444441))) (l 46444342)) (l 46444241)) (l 46444141))) (C .N (C (C (l 46434342) (l 46434241)) (l 46434141)))))))) (A (D (C .N .N) (C .N (A (B (C .N (C (l 48434241) (l 48434141))) (l 48424141)) (B (C .N (C (l 47434241) (l 47434141))) (l 47424141))))) (C .N (D .N (A (B (C .N (C (l 47434241) (l 47434141))) (l 47424141)) (B (C .N (C (l 46434241) (l 46434141))) (D (l 46434343) (D (l 46424242) (l 46434141))))))))) (B (A (C .N (D .N (B (A (C .N (C (C (C (D .N (D (l 46444442) (l 46444441))) (l 46444342)) (l 46444241)) (l 46444141))) (C .N (C (C (C (D .N (D (l 45444442) (l 45444441))) (D .N (D (l 45444342) (l 45444341)))) (C (l 45444341) (l 45444241))) (l 45444141)))) (A (C .N (C (C (D .N (D (l 46434342) (l 46434341))) (l 46434241)) (l 46434141))) (C .N (C (C (D .N (D (l 45434342) (l 45434341))) (C (l 45434341) (l 45434241))) (l 45444141))))))) (C .N (D .N (B (A (C .N (C (C (C (D .N (D (l 45444442) (l 45444441))) (D .N (D (l 45444342) (l 45444341)))) (C (l 45444341) (l 45444241))) (l 45444141))) (C .N (C (C (C (D .N (D (l 44444442) (l 44444441))) (D .N (D (l 44444342) (l 44444341)))) (C (D .N (D (l 44444342) (l 44444341))) (l 44444241))) (l 45444141)))) (A (C .N (C (C (D .N (D (l 45434342) (l 45434341))) (C (l 45434341) (l 45434241))) (l 45444141))) (C .N (C (C (D .N (D (l 44434342) (l 44434341))) (C (D .N (D (l 44434342) (l 44434341))) (l 44434241))) (l 45444141)))))))) (D (l 46434343) (C .N (A (A (B (D (l 46434343) (D (l 46434242) (D (l 46434242) (l 46434141)))) (D (l 46434343) (D (l 46424242) (l 46434141)))) (B (C .N (C (D .N (D (l 45434242) (l 45434241))) (l 46434141))) (D (l 45434343) (D (l 45424242) (D (l 46434141) (l 46434141)))))) (B (A (C .N (C (D .N (D (l 45434242) (l 45434241))) (l 45434141))) (C .N (C (D .N (D (l 44434242) (l 45434241))) (C (l 45434241) (l 45434141))))) (A (C .N (C (l 45424241) (l 45434141))) (C .N (C (l 45434341) (C (l 45434241) (l 45434141))))))))))) (A (C .N (A (D .N (A (l 48414141) (l 47414141))) (D .N (A (B (l 47424141) (l 47414141)) (B (l 47424141) (l 47414141)))))) (C .N (D .N (A (A (B (B (l 46424141) (l 46424141)) (l 46414141)) (B (B (l 46424141) (l 46424141)) (l 46414141))) (B (A (B (D (l 45424242) (C .N (l 45424141))) (l 45424141)) (B (C .N (D .N (C .N (C (l 45424241) (l 45424141))))) (l 45424141))) (l 45414141))))))) (B (B (B (C .N (D .N (C .N (C (C (C (D .N (D (l 44444442) (l 44444441))) (D .N (D (l 44444342) (l 44444341)))) (C (D .N (D (l 44444342) (l 44444341))) (l 44444241))) (C (l 44444141) (l 44444141)))))) (C .N (D .N (C .N (C (C (D .N (D (D (l 43434343) (l 43434342)) (l 43434341))) (C (D .N (D (l 43434342) (l 44444341))) (D .N (D (l 43434242) (D (l 44444341) (l 44444341)))))) (C (C (D .N (A (A (A (l 44444241) (l 44444241)) .N) .N)) (l 44444241)) (l 44444141))))))) (D (l 44434343) (C .N (B (C .N (C (D .N (D (A (A (A (l 44434242) (l 43434242)) (l 43434343)) .N) (D (D (A (A (l 44434342) (l 43434342)) .N) (A (A (l 44434342) (l 43434342)) .N)) (D (A (A (l 44434341) (l 43434341)) .N) (l 43434341))))) (C (C (D .N (A (A (A (l 44434241) (l 44434241)) (l 43434241)) .N)) (D .N (A (A (l 44434241) (l 43434241)) .N))) (C (l 43434141) (l 43434141))))) (C .N (C (D .N (D (C .N (D .N (A (A (l 44434343) (l 43434343)) .N))) (D (D (C .N (A (A (l 44434342) (l 43434342)) .N)) (C .N (A (A (l 44434342) (l 43434342)) .N))) (D (C .N (A (A (l 44434341) (l 43434341)) .N)) (C .N (A (A (l 44434341) (l 43434341)) .N)))))) (C (C (D .N (D .N (D (D (A (A (l 44434242) (l 43434242)) .N) (A (A (l 44434242) (l 43434242)) .N)) (D (A (A (l 44434241) (l 43434241)) .N) (A (A (l 44434241) (l 43434241)) .N))))) (D .N (D .N (D (A (A (l 44434242) (l 43434242)) .N) (D (A (A (l 44434241) (l 43434241)) .N) (A (A (l 44434241) (l 43434241)) .N)))))) (C (D .N (D .N (D .N (D (A (A (l 44434141) (l 43434141)) .N) (A (A (l 44434141) (l 43434141)) .N))))) (D .N (D .N (D .N (D .N (A (A (l 44434141) (l 43434141)) .N))))))))))))) (A (C .N (D .N (A (B (A (B (D (l 45424242) (C .N (C .N (C (l 44424241) (l 44424141))))) (l 44424141)) (B (C .N (D .N (C .N (C (C (l 44424241) (l 44424241)) (l 44424141))))) (C .N (l 44424141)))) (A (l 44414141) (l 44414141))) (B (B (A (C .N (D .N (C .N (C (C (l 43424241) (l 43424241)) (l 43424141))))) (C .N (D .N (C .N (C (C (l 43424241) (l 43424241)) (l 43424141)))))) (A (D (l 44424242) (C .N (l 43424141))) (D (l 43424242) (C .N (C .N (C (l 43424241) (l 43424141))))))) (A (l 43414141) (l 43414141)))))) (B (D (C .N .N) (C .N (B (C .N (D .N (C .N (C (C (l 42424241) (l 42424241)) (l 42424141))))) (C .N (D .N (C .N (C (l 42424241) (l 42424141)))))))) (C .N (D .N (A (A (l 43414141) (l 42414141)) (B (l 42424141) (l 41414141))))))))))
def c13 : CT := (D (A (D (B (A (C (B (l 52524835) (l 52484836)) (D (C (l 52484439) (A (l 53484138) (l 52484139))) (l 51484235))) (D (C (l 48484839) (C (l 48484439) (A (l 50484139) (l 48484139)))) (l 48484236))) (D (B (A (B (A (l 53464239) (B (l 52474239) (l 52464139))) (A (l 53444139) (B (l 52454139) (l 51444139)))) (B (A (B (D (l 50474239) (l 50474238)) (D (l 50464240) (l 50464138))) (B (D (B (A (l 49484240) (l 48484240)) (A (l 49474240) (l 48474240))) (l 48474238)) (D (A (l 49464240) (B (l 48474240) (l 48464140))) (l 48464138)))) (A (B (D (l 50454140) (l 50454138)) (D (l 50444140) (l 50444138))) (B (D (A (l 49454140) (B (l 48464140) (l 48454140))) (l 48454138)) (D (A (l 49444140) (B (l 48454140) (l 48444140))) (l 48454138)))))) (A (B (A (D (l 53424140) (l 52424038)) (D (l 51424140) (l 51424038))) (A (C .N (l 52414139)) (C .N (l 51414139)))) (A (B (D (A (l 51424140) (B (l 50434140) (l 50424040))) (l 50434038)) (C .N (D (l 50414140) (l 50414139)))) (B (D (A (B (l 49434140) (l 49424040)) (B (C .N (l 48434140)) (C .N (l 48424140)))) (C .N (l 48434138))) (C .N (A (D (l 49414140) (l 49414139)) (D (l 48414140) (l 48414139)))))))) (B (A (l 51444136) (B (l 48464136) (l 48454136))) (A (l 51414136) (A (l 49414137) (B (l 48434137) (l 48414137))))))) (B (l 48484331) (D (l 48424134) (l 47424231)))) (D (D (A (A (A (D (A (D (C (l 48484839) (C (C (l 48464639) (l 48444440)) (C (C (l 48434340) (C (D (B .N (B (l 48444340) (l 48434340))) (l 48434340)) (B .N (B (l 48444240) (l 48424240))))) (B .N (B (l 48444140) (B (l 48424140) (l 48414140))))))) (C (l 48484838) (C (l 48444439) (C (C (l 48434339) (B .N (B (l 48444239) (l 48424239)))) (B .N (B (l 48444139) (l 48414140))))))) (D (B .N (B (B (B (l 47474240) (B (l 47474240) (l 47464140))) (B (B (l 47464140) (l 47454140)) (B (l 47454140) (l 47444140)))) (B (B (C .N (l 47434140)) (C .N (l 47424140))) (C .N (l 47414140))))) (B .N (B (B (B (l 47474239) (l 47464139)) (B (l 47454139) (l 47444139))) (B (B (l 47444039) (l 47434140)) (l 47414140)))))) (A (D (C (l 48484837) (C (l 48444438) (C (l 48434338) (B .N (B (l 48444138) (l 48414139)))))) (B .N (B (B (l 48464137) (l 48454137)) (B (l 48434138) (l 48414138))))) (C (l 48484837) (C (l 47444438) (C (C (l 47434338) (l 47434338)) (B .N (B (l 47454138) (l 47414139)))))))) (D (A (D (C (l 47474739) (C (l 47444440) (C (C (l 47434340) (C (D (B .N (B (l 47444340) (l 47434340))) (l 47434340)) (B .N (B (l 47444240) (l 47424240))))) (B .N (B (l 47444140) (B (l 47434140) (l 47414140))))))) (C (l 47474738) (C (l 47444439) (C (C (l 47434339) (C (l 47434339) (B .N (B (l 47444239) (l 47424339))))) (B .N (B (l 47444139) (B (l 47434140) (l 47414140)))))))) (C (l 47474739) (C (l 46444440) (C (C (C (l 46444440) (l 46434340)) (D (C (D (B .N (l 46434340)) (l 46434340)) (B .N (B (l 46444240) (l 46424240)))) (C (l 46434339) (B .N (B (l 46444239) (l 46434339)))))) (B .N (B (l 47444140) (B (l 47434140) (l 47414140)))))))) (A (B .N (B (B (l 47464138) (B (l 47464138) (l 47454038))) (B (B (l 47444139) (l 47434139)) (l 47414139)))) (B .N (B (C .N (C (l 46444438) (l 46454138))) (B (B (l 47444139) (l 47434139)) (l 47414139))))))) (D (A (A (B .N (B (C .N (C (l 46444440) (C (l 46444240) (l 46444140)))) (B (B (C .N (B (l 46444140) (l 46444140))) (C .N (B (l 46434140) (l 46434140)))) (C .N (B (l 46424140) (l 46414140)))))) (B .N (B (C .N (C (l 45444440) (C (l 45444240) (l 46454140)))) (B (B (C .N (B (D (l 45444140) (l 46444140)) (l 46444140))) (C .N (B (l 46434140) (l 46434140)))) (C .N (B (l 46424140) (l 46414140))))))) (B .N (B (C .N (C (l 44444440) (C (C (l 44444340) (l 45454240)) (l 45454140)))) (B (B (C .N (B (A (D (D (C .N (C (l 45444240) (l 45444140))) (l 45444140)) (l 45444140)) (D (D (C .N (C (l 45444240) (l 45444140))) (C .N (l 45444140))) (l 45444140))) (A (D (l 45444140) (l 45444140)) (D (D (C .N (l 45444141)) (l 45444140)) (l 45444140))))) (C .N (B (A (l 45434140) (D (l 45434140) (l 45434140))) (A (l 45434140) (l 45434140))))) (C .N (B (A (l 45424140) (B (l 45424140) (l 45424140))) (l 45414140))))))) (A (C (l 46464638) (C (l 45444438) (C (A (C (l 46444338) (l 46434339)) (C (l 46444438) (l 46434339))) (B .N (B (l 46454139) (B (l 46434139) (l 46414139))))))) (B .N (B (C .N (C (l 45454538) (l 45454139))) (B (B (C .N (B (l 45444139) (l 45444139))) (C .N (B (l 45434139) (l 45434139)))) (C .N (B (l 45424139) (l 45414139))))))))) (A (D (A (C (l 44444440) (B .N (A (D (D (C (l 44444440) (C (C (l 44444440) (C (l 44434340) (l 44434341))) (C (C (B .N (B (l 44434241) (l 44424240))) (B .N (B (l 44434241) (l 44424240)))) (C (B .N (B (l 44434140) (l 44414140))) (B .N (B (l 44434140) (l 44414140))))))) (B .N (B (B (B (C .N (C (l 44444340) (l 44444140))) (l 44444140)) (B (l 44434140) (l 44434140))) (B (l 44424140) (l 44414140))))) (D (B .N (B (B (B (l 44444140) (l 44444140)) (B (l 44434140) (l 44434140))) (B (l 44424140) (l 44414140)))) (C (l 45454539) (C (l 44434339) (C (C (l 44424239) (l 44424239)) (C (B .N (B (l 44434139) (l 44414139))) (B .N (B (l 44434139) (l 44414140))))))))) (D (D (B .N (B (B (C .N (C (l 44444341) (l 44444140))) (B (C .N (C (l 44434340) (l 44434140))) (l 44434140))) (B (l 44424140) (l 44414141)))) (C (l 44444440) (C (l 44434340) (C (C (l 44424240) (l 44424240)) (C (B .N (B (l 44434140) (l 44414140))) (B .N (B (l 44434140) (l 44414140)))))))) (D (C (l 44444439) (C (l 44434340) (C (C (l 44424240) (l 44424240)) (C (B .N (B (l 44434140) (l 44414140))) (B .N (B (l 44434140) (l 44414140))))))) (B .N (B (B (l 44444139) (l 44434139)) (B (l 44424140) (l 44414140))))))))) (B .N (C .N (A (D (D (C (l 44444440) (C (l 43434340) (C (C (l 43424240) (l 43424240)) (C (B .N (B (l 43434140) (l 43414140))) (B .N (B (l 43434140) (l 43414141))))))) (C (l 44444440) (C (l 43434340) (C (C (l 43424240) (l 43424240)) (C (B .N (B (l 43434140) (l 43414140))) (B .N (B (l 43434140) (l 43414140)))))))) (D (B .N (B (C .N (C (l 43434340) (l 43434140))) (B (l 43424140) (l 44414140)))) (B .N (B (C .N (C (l 43434339) (l 43434139))) (B (l 43424140) (l 44414140)))))) (D (D (C (l 43434341) (C (l 43434340) (C (l 43424240) (C (l 43414140) (B .N (B (l 43434140) (l 43414141))))))) (C (l 43434340) (C (l 43434340) (C (l 43424240) (C (l 43424240) (l 43414140)))))) (D (B .N (B (l 43434140) (B (l 43424140) (l 43414140)))) (C (l 43434339) (C (l 43434339) (C (l 43424240) (C (l 43424240) (l 43414140))))))))))) (A (C (l 45454538) (B .N (A (D (D (B .N (B (B (l 44444139) (l 44434139)) (l 44414139))) (B .N (B (B (l 44444138) (l 44434138)) (l 44414139)))) (D (B .N (B (B (l 44444138) (l 44434138)) (l 44414138))) (C (l 45454537) (C (l 44434337) (C (l 44424238) (l 44414138)))))) (D (D (B .N (B (B (l 44444139) (l 44434139)) (l 44414139))) (B .N (B (B (l 44444138) (l 44434139)) (l 44414139)))) (D (B .N (B (l 44434138) (l 44414138))) (C (l 44444437) (C (l 44434337) (C (l 44424238) (l 44414138))))))))) (B .N (C .N (A (D (D (B .N (B (l 43434139) (B (l 43424139) (l 44414139)))) (B .N (B (l 43434139) (l 44414139)))) (D (B .N (B (l 43434138) (l 44414138))) (B .N (B (l 44434138) (l 44414138))))) (D (D (B .N (B (l 43434139) (B (l 43424139) (l 43414139)))) (B .N (B (l 43434139) (l 43414139)))) (D (B .N (B (l 43434138) (l 43414138))) (B .N (B (l 43434138) (l 43414138)))))))))) (D (C (l 43434340) (B .N (A (A (D (D (B .N (C .N (B .N (B (B (l 42424140) (l 42424141)) (l 43414141))))) (B .N (C .N (B .N (B (l 43424140) (l 43414140)))))) (D (C (l 43434340) (B .N (B .N (B (l 43424140) (l 43414140))))) (B .N (C .N (C (l 43434339) (C (l 42424240) (l 43414140))))))) (D (D (B .N (C .N (C (l 42424240) (C (l 42424241) (l 42414141))))) (B .N (C .N (l 42414140)))) (D (l 42414140) (l 42414140)))) (A (l 42414140) (l 41414140))))) (A (B .N (C .N (A (D (D (B .N (C .N (B .N (B (l 43424139) (l 43414139))))) (C (l 43434338) (B .N (l 43414139)))) (l 43414138)) (l 42414139)))) (B .N (C .N (l 41414139))))))) (A (A (A (D (B .N (B (l 47454137) (B (l 47434137) (l 47414137)))) (B .N (B (l 47454135) (l 47414135)))) (D (B .N (B (l 47454137) (B (l 47434137) (l 47414137)))) (C (l 48484834) (C (l 47454535) (l 46414135))))) (A (D (B .N (B (l 46454137) (B (l 46434137) (l 46414137)))) (B .N (B (l 46454135) (l 46414136)))) (C (l 46464636) (B .N (B (l 45454137) (B (B (l 45444137) (l 45434137)) (l 45414137))))))) (A (A (B .N (C .N (D (A (D (D (B .N (B (l 44434137) (l 44414137))) (C (l 45454536) (C (l 44434337) (l 44414137)))) (D (l 44414137) (l 45414136))) (D (D (B .N (B (l 44434137) (l 44414137))) (C (l 44444436) (C (l 44434337) (l 44414137)))) (l 44414137))) (l 44414136)))) (B .N (C .N (A (D (D (D (C (l 44444437) (C (l 43434337) (l 44414137))) (l 44414137)) (l 44414137)) (l 44414136)) (D (D (l 43414137) (l 43414137)) (l 43414136)))))) (A (B .N (C .N (A (l 43414137) (l 42414137)))) (B .N (l 41414137)))))) (A (D (A (l 46414134) (l 45414134)) (l 45424231)) (D (A (l 43424234) (l 42424234)) (l 42424231))))) (D (l 42424227) (l 42434322)))
def c14 : CT := (C (D .N (D (D (A (D (A (B (l 52483939) (D (B (l 51444040) (A (l 52414040) (l 51414040))) (B (l 51443938) (A (l 52413938) (D (l 51413939) (l 50413938)))))) (B (l 48483939) (D (B (A (l 50444040) (B (l 48464040) (l 48444040))) (A (A (l 50414040) (l 50414040)) (A (l 49414040) (B (l 48434040) (l 48414040))))) (B (A (l 50443938) (l 48453938)) (A (D (A (l 50413939) (l 49413939)) (l 49413938)) (A (B (l 49433938) (l 49413939)) (B (l 48433939) (l 48413939)))))))) (B (A (l 51483636) (l 48483736)) (D (A (D (B (l 51453836) (A (l 51413837) (l 50413837))) (B (l 50453836) (l 50413836))) (B (A (l 49453837) (l 48453837)) (A (D (l 49413937) (l 49413836)) (D (A (l 49413937) (l 48413937)) (A (l 48413836) (l 48413836)))))) (D (A (B (l 50453735) (l 49413835)) (B (l 48453835) (A (l 49413836) (A (l 48413836) (l 48413836))))) (A (D (l 49413735) (l 49413734)) (B (l 48453734) (A (l 48413735) (B (l 47433735) (l 47413735))))))))) (A (D (A (D (A (B .N (B (B (l 47464040) (l 47444040)) (B (l 47434040) (l 47414040)))) (B .N (B (B (l 46464040) (l 46454040)) (B (l 47434040) (A (l 47414040) (l 47414040)))))) (A (B .N (B (l 47453939) (B (l 47433939) (D (l 47413939) (l 47413938))))) (B .N (B (l 46453939) (B (l 47433939) (D (l 47413939) (l 46413938))))))) (D (A (B .N (B (l 46454040) (B (B (l 46444040) (l 46434040)) (A (l 46414040) (l 46414040))))) (B .N (B (l 45454040) (B (B (l 45444040) (l 45434040)) (B (l 45424040) (D (l 45414040) (l 45414040))))))) (A (B .N (B (l 46453939) (B (B (l 46443939) (l 46433939)) (D (l 46413939) (l 46413938))))) (B .N (B (l 45453939) (B (B (l 45443939) (l 45433939)) (B (D (l 45423939) (l 45423938)) (D (l 45413939) (l 45413938))))))))) (A (D (A (D (B .N (B (l 47453937) (B (l 47433937) (l 47413937)))) (B .N (B (l 47453836) (B (l 47433836) (l 47413837))))) (D (B .N (B (l 46453937) (B (l 47433937) (l 46413937)))) (B .N (B (l 46453836) (B (l 46433836) (l 46413837)))))) (D (A (B .N (B (l 47453835) (B (l 47433836) (l 47413836)))) (B .N (B (l 46453835) (B (l 46433836) (l 46413836))))) (A (D (B .N (B (l 47453735) (l 47413735))) (B .N (B (l 47453734) (l 47423735)))) (D (B .N (B (l 46453735) (l 46413835))) (B .N (B (l 46453734) (l 46423735))))))) (D (A (D (B .N (B (l 46453937) (B (l 46433937) (l 46413937)))) (B .N (B (l 46453836) (B (l 46433837) (l 46413837))))) (D (B .N (B (l 45453937) (B (l 45433937) (B (l 45423937) (l 45413938))))) (B .N (B (l 45453836) (B (l 45433837) (B (l 45423837) (l 45413837))))))) (A (D (A (B .N (B (l 46453835) (B (l 46433836) (l 46413836)))) (B .N (B (l 46453836) (B (l 46433836) (l 46413836))))) (A (D (B .N (B (l 46453735) (l 46413835))) (B .N (B (l 46453734) (l 46423735)))) (D (B .N (B (l 46453735) (l 45423835))) (B .N (B (l 46453734) (l 45423735)))))) (D (A (B .N (B (l 45453836) (B (l 45433836) (l 45413836)))) (B .N (D (B (l 45453836) (B (l 45433836) (l 45423836))) (B (l 45453835) (B (l 45433835) (l 45423836)))))) (A (B .N (B (l 45453735) (B (l 45433735) (l 45423735)))) (B .N (D (B (l 45453735) (B (l 45433735) (l 45423735))) (B (l 45453734) (l 45423735)))))))))) (D (A (D (A (B .N (A (D (D (C (B .N (B (l 44434040) (l 44414141))) .N) (C (B .N (B (l 44434040) (l 44414040))) .N)) (D (C (B .N (B (l 44434040) (l 44414040))) .N) (B .N (B (l 44434039) (l 44414040))))) (D (D (C (B .N (B (l 44434040) (l 44414141))) .N) (C (B .N (B (l 44434040) (l 44414040))) .N)) (D (C (B .N (B (l 44434040) (l 44414040))) .N) (B .N (B (l 44434040) (l 44414040))))))) (B .N (A (D (D (C (B .N (B (l 43434040) (l 43414141))) .N) (C (B .N (B (l 43434040) (l 44414040))) .N)) (D (C (B .N (B (l 43434040) (l 44414040))) .N) (B .N (B (l 43434040) (l 44414039))))) (D (D (C (B .N (B (l 43434040) (l 43414141))) .N) (C (B .N (B (l 43434040) (l 43414040))) .N)) (D (B .N (B (l 43434040) (l 43414040))) (B .N (B (l 43434039) (l 43414039)))))))) (A (B .N (D (A (D (B .N (B (l 44434039) (l 44414039))) (B .N (B (l 44433939) (l 44413939)))) (D (B .N (B (l 44434039) (l 44414039))) (B .N (B (l 44433939) (l 44413939))))) (A (D (B .N (B (l 44433938) (l 44413938))) (B .N (B (l 44433938) (l 44413938)))) (D (B .N (B (l 44433938) (l 44413938))) (B .N (B (l 44433938) (l 44413938))))))) (B .N (D (A (D (B .N (B (l 44434039) (l 44414039))) (B .N (B (l 44433939) (l 44413939)))) (D (B .N (B (l 43434039) (l 43414039))) (B .N (B (l 43433939) (l 43413939))))) (A (D (B .N (B (l 44433938) (l 44413938))) (B .N (B (l 44433938) (l 44413938)))) (D (B .N (B (l 43433938) (l 43413939))) (B .N (B (l 43433938) (l 43413938))))))))) (D (A (B .N (D (A (D (l 43414141) (l 43414040)) (l 42414040)) (A (D (l 43414040) (B .N (l 43414039))) (l 42414040)))) (B .N (D (l 41414040) (l 41414040)))) (A (B .N (D (A (D (l 43414039) (B .N (l 43413939))) (l 42413939)) (A (D (B .N (l 43413939)) (B .N (l 43413938))) (l 42413938)))) (D (B .N (l 41413939)) (B .N (A (l 42423938) (l 42423938))))))) (A (D (A (D (B .N (A (D (B .N (B (l 44433937) (l 44413938))) (B .N (B (l 44433937) (l 45413937)))) (D (B .N (B (l 44433937) (l 44413938))) (B .N (B (l 44433937) (l 44413937)))))) (B .N (A (D (B .N (B (l 44433837) (l 45413837))) (B .N (B (l 44433836) (l 44423836)))) (D (B .N (B (l 44433837) (l 44413837))) (B .N (B (l 44433836) (l 44423836))))))) (D (B .N (A (D (B .N (B (l 44433938) (l 44413938))) (B .N (B (l 44433937) (l 44413937)))) (D (B .N (B (l 43433938) (l 43413938))) (B .N (B (l 43433937) (l 43413937)))))) (A (B .N (D (B .N (B (l 44433837) (l 44423837))) (B .N (B (l 44433836) (l 44423836))))) (B .N (D (B .N (B (l 43433837) (l 43423837))) (B .N (B (l 43433836) (l 43423837)))))))) (A (D (A (B .N (D (B .N (B (l 44433836) (l 44423836))) (B .N (B (l 44433835) (l 44423836))))) (B .N (D (B .N (B (l 44433836) (l 44423836))) (B .N (B (l 44433836) (l 44423836)))))) (A (B .N (D (B .N (B (l 44433735) (l 44423835))) (B .N (B (l 44433735) (l 44423735))))) (B .N (D (B .N (B (l 44433835) (l 44423835))) (B .N (l 44423735)))))) (D (A (B .N (D (B .N (B (l 44433836) (l 44423836))) (B .N (B (l 44433836) (l 44423836))))) (B .N (D (B .N (l 43423836)) (l 43423836)))) (A (B .N (D (B .N (l 44423835)) (l 44423735))) (B .N (D (l 43423835) (l 43423735))))))) (D (A (D (B .N (A (D (l 43413938) (l 43423937)) (l 42423938))) (B .N (A (D (l 43423837) (l 43423837)) (l 42423837)))) (D (B .N (A (l 42423938) (l 42423838))) (B .N (A (l 42423837) (l 42423837))))) (A (D (A (B .N (D (l 43423836) (l 43423836))) (B .N (l 42423836))) (A (B .N (D (l 43423835) (l 43423735))) (B .N (l 43423736)))) (D (B .N (A (l 42423836) (l 42423836))) (A (l 42423736) (l 42423736))))))))) (C (A (B (l 47473731) (C (D (l 47413934) (l 47423931)) (D (l 47423634) (l 47423631)))) (A (D (C (A (l 46423934) (l 45423934)) (A (l 46423734) (A (l 45423634) (l 45423734)))) (l 45423731)) (D (C (A (l 43423934) (l 42423835)) (A (l 43423734) (l 42423734))) (l 42423732)))) (A (D (B (l 48483333) (l 47423434)) (l 46423232)) (D (A (A (l 46423434) (l 45423434)) (A (l 43423434) (l 42423434))) (A (l 44423232) (l 42423332)))))) (D (C (A (l 45423727) (l 42423728)) (A (l 44423227) (l 42423328))) (l 41413423)))) (D .N (D .N (D (D (l 42423030) (l 41412827)) (C (l 40402824) (l 38382424))))))
def c15 : CT := (B (C .N (C (D .N (D (C (D (C (A (D (A (C (A (l 51393939) (D (l 51404040) (l 50393938))) (A (l 51393838) (l 50393838))) (C (A (D (l 49404040) (l 49404039)) (A (D (l 49404040) (l 49404039)) (D (l 48404040) (l 48404039)))) (A (A (l 49393838) (l 49393838)) (A (l 48393838) (l 48393838))))) (A (A (C (l 51393936) (l 50393836)) (C (l 50393936) (l 49393836))) (A (C (l 49393936) (A (l 49393836) (l 49393837))) (A (C (l 48393937) (l 48393837)) (C (l 48393937) (l 47393837)))))) (A (D (A (C (A (D (l 47404040) (l 47404039)) (D (l 47404040) (l 47404039))) (A (l 47393838) (C (l 46393939) (l 46393838)))) (C (A (D (C (l 46404040) (l 46404040)) (l 46404039)) (D (C (l 45404040) (l 45404040)) (l 45404039))) (A (C (l 46393939) (l 46393838)) (C (l 45393939) (l 45393838))))) (A (A (C (l 47393937) (D (l 47393837) (l 47393836))) (C (l 46393937) (D (l 46393837) (l 46393836)))) (A (C (l 46404037) (D (l 46393838) (l 46393836))) (C (l 45404037) (D (l 45393838) (l 45393836)))))) (D (C (A (A (D (C (l 44404040) (l 44404040)) (A (l 45404039) (l 44404039))) (D (C (l 43404040) (l 43404040)) (C (l 43404039) (l 43404039)))) (C (A (D (C (l 42414140) (l 42404040)) (l 42404039)) (D (C (l 41414140) (l 41404040)) (l 41414139))) (A (D (l 42404040) (l 42404039)) (D (l 42404040) (l 42404039))))) (A (A (C (l 44393939) (l 44393838)) (C (l 43393939) (l 43393838))) (A (C (l 43393939) (l 43393838)) (C (l 42393939) (l 42393838))))) (A (C (A (l 44404037) (C (l 43414137) (l 43404037))) (A (D (l 44393838) (l 44393836)) (D (l 43393838) (l 43393836)))) (C (A (C (l 42414137) (l 43404037)) (C (l 42414137) (l 42404037))) (A (D (C (l 43393938) (l 43393838)) (l 43393837)) (D (C (l 42393938) (l 42393838)) (l 42383837)))))))) (A (C (A (C (A (l 50383736) (A (l 49383736) (l 49383736))) (A (l 49383736) (l 49383736))) (A (C (A (l 49383736) (l 48383736)) (A (l 48383736) (l 48383736))) (C (A (l 48383737) (A (l 48383737) (l 47383737))) (A (l 48383736) (l 47383736))))) (A (C (A (l 49373636) (l 48373636)) (A (l 48373636) (l 48373636))) (A (C (l 48373636) (l 47373636)) (C (A (l 47373636) (l 47373636)) (A (l 47373636) (l 47373636)))))) (A (C (A (A (C (A (l 47383837) (l 47383837)) (l 47383736)) (C (A (l 46383837) (l 46383837)) (l 46383736))) (A (C (A (l 46383837) (l 46383837)) (l 45383736)) (C (A (l 45383837) (l 45383837)) (l 45383737)))) (A (A (C (l 46373636) (l 46373636)) (C (l 46373636) (l 46373636))) (A (C (l 45373736) (l 45373636)) (C (l 45373736) (l 45373636))))) (C (A (A (C (A (l 45383837) (l 44383837)) (l 44383737)) (C (A (l 44383837) (l 43383837)) (l 43383737))) (A (C (A (l 43383837) (l 43383837)) (A (l 43383737) (l 43383737))) (C (A (l 42383837) (l 42383837)) (l 42383737)))) (A (A (C (l 44373736) (l 44373636)) (C (l 43373736) (l 43373636))) (A (C (l 43373736) (l 43373636)) (C (l 42373736) (l 42373636)))))))) (A (D (C (A (l 49383834) (l 47393934)) (A (C (l 48383734) (A (l 48373634) (D (l 48373635) (l 47373633)))) (A (C (l 47383734) (D (l 47373635) (l 47373633))) (C (l 47383734) (A (l 47373634) (D (l 46373635) (l 46373633))))))) (C (l 46393931) (l 46373632))) (D (A (C (A (l 46383834) (l 45383835)) (A (C (l 46383734) (A (D (l 46373635) (l 46373633)) (D (l 46373635) (l 45373634)))) (C (A (l 45383734) (l 45383735)) (A (D (l 45373635) (l 45373634)) (D (l 44373635) (l 44373634)))))) (C (A (C (l 43404035) (l 43383935)) (C (l 42404035) (l 42393935))) (A (C (A (l 44383735) (l 43383735)) (A (D (l 44373635) (l 44373634)) (D (l 43373635) (l 43373634)))) (C (A (l 43373735) (l 42373735)) (A (D (l 43373635) (l 43373634)) (D (l 42373635) (l 42373634))))))) (A (C (l 45393932) (A (l 45373632) (l 44373632))) (C (l 42393932) (A (l 43373632) (l 42373632))))))) (C (B (A (A (B (C (A (l 47393532) (l 47393532)) (l 47393432)) (C (B (A (B (l 47383532) (l 47373532)) (A (l 47373532) (l 47373532))) (A (B (C (l 47363532) (l 47363432)) (C (A (l 47363532) (l 47363532)) (l 46363432))) (A (B (l 47363532) (C (l 46363532) (l 46363432))) (B (l 47363532) (C (l 46363532) (l 46363432)))))) (l 46363432))) (B (A (C (A (l 47393532) (l 47393532)) (l 46393432)) (C (A (l 46393532) (l 46393532)) (l 46393432))) (A (C (B (A (l 46373532) (A (l 46373532) (l 46373532))) (A (B (l 46363532) (C (l 46363532) (l 46363432))) (A (B (l 46363532) (l 46363533)) (B (l 46363532) (l 46363533))))) (l 46363432)) (C (A (B (l 46373532) (A (B (l 46363532) (l 46363533)) (B (l 46363533) (l 46363533)))) (B (l 46373533) (A (B (l 46363533) (l 45363533)) (l 45363533)))) (l 45363432))))) (A (A (B (A (C (l 46393532) (l 45393432)) (B (l 45403432) (l 45393432))) (C (A (B (l 45373533) (A (l 45363533) (l 45363533))) (B (l 45373533) (A (l 45363533) (l 45363533)))) (l 45363432))) (B (A (B (l 45403432) (l 45393433)) (B (l 44403432) (l 44393433))) (A (C (B (l 44373533) (l 44363533)) (l 44363433)) (B (l 44373433) (C (l 44363533) (l 44363433)))))) (B (A (B (l 43403433) (A (l 44393433) (l 43393433))) (B (l 42403433) (l 42393433))) (A (A (B (l 44373433) (l 43363433)) (B (l 43373433) (l 43363433))) (B (A (l 42383433) (l 42383433)) (A (l 42363433) (l 42363433))))))) (A (C (A (C (A (A (l 46353532) (l 46353532)) (A (l 46353532) (l 46353533))) (l 46353432)) (A (C (A (l 46353533) (l 46353533)) (l 45353432)) (A (C (l 45353533) (l 45353532)) (C (l 45353533) (l 45353533))))) (A (l 45343432) (A (l 45343432) (l 45343432)))) (A (A (C (A (C (l 45353533) (l 45353533)) (C (l 45353533) (l 44353533))) (l 44343432)) (C (A (l 44353533) (l 44353533)) (l 43343433))) (A (C (A (l 43353533) (l 43353533)) (l 43343433)) (C (l 42353533) (l 42343433)))))) (B (A (l 45363232) (A (l 44363232) (A (l 43363232) (l 42363232)))) (A (B (A (l 44343232) (l 44343232)) (C (l 44333332) (l 43323232))) (A (B (l 43343232) (l 42323232)) (B (l 41343232) (l 41323232))))))) (D (B (C (A (l 44373728) (D (l 42373730) (l 41373727))) (C (A (l 44363428) (A (l 43373428) (l 41373428))) (A (l 43373228) (A (l 42373228) (l 41373229))))) (B (A (D (l 43343330) (l 42343328)) (A (D (l 42343330) (l 42343328)) (D (l 41343330) (l 41343328)))) (A (D (l 42323230) (l 41323228)) (A (D (l 42323230) (l 41323228)) (D (l 41323230) (l 40323228)))))) (B (l 40373424) (l 39333325))))) (D .N (D .N (D (D (A (B (l 43373030) (l 42323030)) (A (B (l 42373030) (l 41323030)) (B (l 41373030) (l 40323030)))) (D (A (l 41333028) (A (l 40333029) (l 40333029))) (A (l 40332927) (A (l 40332927) (l 39332928))))) (C (C (l 39333025) (l 38332825)) (D (l 38322727) (l 37332525)))))))) (C .N (C .N (D .N (D .N (C (D (C (D (A (l 41303030) (A (l 41303030) (l 40303030))) (A (l 40303028) (l 39303029))) (C (A (l 39292928) (l 39292929)) (A (l 39292828) (l 38292828)))) (D (C (l 39303027) (A (l 38292827) (l 38292827))) (l 37292925))) (C (B (A (B (l 37302725) (l 37282725)) (A (l 37292725) (l 37292725))) (C (A (l 36272725) (l 36272725)) (l 36272625))) (B (l 36282525) (l 34262525)))))))))
def c16 : CT := (A (B .N (B (C .N (C (D .N (D (B (C (D (C (D (C (C (C (l 41414139) (l 41414139)) (D (C (l 40404040) (l 40404040)) (C (l 40404039) (l 40404039)))) (C (C (A (B (B (l 40404039) (l 40404039)) .N) .N) (A (B (B (l 40403938) (l 39393938)) .N) .N)) (C (A (A (A (l 40393938) (l 39393938)) (l 39393939)) .N) (A (D .N (D .N (D .N (B (B (l 40403838) (l 39393939)) .N)))) .N)))) (C (C (l 41414137) (D (l 40404038) (l 40404036))) (D (C (C (l 40404038) (D (D (A (A (l 39393938) (l 39393938)) .N) (l 39393938)) (l 39393937))) (D (C (D (A (A (A (l 40393938) (l 39393938)) (l 39393938)) .N) (A (A (A (l 40393938) (l 39393938)) (l 39393938)) .N)) (D (A (A (A (l 40393838) (l 39393938)) (l 39393938)) .N) (A (A (A (l 40393838) (l 39393938)) (l 39393938)) .N))) (C (D (A (B (B (l 40403937) (l 39393937)) .N) .N) (A (A (A (l 40393937) (l 39393937)) (l 39393937)) .N)) (D (A (A (A (l 40383838) (l 39393937)) (l 39393937)) .N) (A (A (A (l 40393937) (l 39393937)) (l 39393937)) .N))))) (C (C (l 40404037) (l 39393937)) (C (D (D (l 39393937) (l 39393936)) (l 39393936)) (D (D (A (A (A (l 40393937) (l 39393937)) (l 39393937)) .N) (A (B (B (l 40403836) (l 39393937)) .N) .N)) (D (A (A (A (l 40393936) (l 39393936)) (l 39393936)) .N) (l 39393936)))))))) (B (B (B (l 41413737) (l 40403737)) (C (B (l 39393737) (C (B (l 39393837) (l 39393837)) (l 39393737))) (l 39393636))) (C (C (C (l 38383837) (l 38383837)) (C (l 38383837) (B (B (l 38383737) (l 37373737)) .N))) (B (B (l 38383636) (l 37383636)) (C (l 37373736) (B (l 37373636) (l 37363636))))))) (B (B (C (D (l 40403935) (l 41413932)) (D (l 40403735) (l 41413632))) (D (B (C (l 40403935) (l 40403635)) (C (l 39393935) (l 39393635))) (l 39393633))) (D (B (B (B (l 39393635) (l 38383635)) (D (l 38383636) (l 38383634))) (B (D (l 37373636) (l 37373634)) (D (l 36363635) (l 36363635)))) (B (l 38383633) (B (l 37373633) (l 36363633)))))) (C (B (B (l 40403433) (B (l 40403433) (C (l 39393533) (l 39393433)))) (B (C (B (B (l 39393533) (C (C (D .N (D (l 38383635) (l 39393633))) (l 38383533)) (l 38393533))) (B (C (C (D .N (D (l 38383635) (l 38383633))) (l 38383533)) (l 38383533)) (C (C (D .N (D (l 38383635) (l 38383633))) (D .N (D (l 38383535) (l 38383533)))) (l 38383533)))) (l 38383433)) (C (B (C (B (C (D .N (D (l 37373635) (l 37383633))) (D .N (D (l 37373535) (l 37383633)))) (C (D .N (D (l 37373635) (l 37373633))) (D .N (D (l 37373535) (l 37373633))))) (B (C (D .N (D (l 37373535) (l 37383533))) (l 37373533)) (C (D .N (D (l 37373535) (l 37373533))) (l 37373533)))) (C (B (C (D .N (D (l 37373635) (l 37373633))) (D .N (D (l 37373635) (l 37373633)))) (C (D .N (D (l 36363635) (l 36363633))) (D .N (D (l 36363635) (l 36363633))))) (B (C (D .N (D (l 37373535) (l 37373533))) (D .N (D (l 37373534) (l 37373533)))) (C (D .N (D (l 36363535) (l 36373533))) (D .N (D (l 36363534) (l 36373533))))))) (B (l 37373433) (C (B (l 37373433) (C (D .N (D (l 36363534) (l 37373533))) (l 36373433))) (l 36373433)))))) (B (l 39393232) (B (l 38383333) (B (l 37373333) (l 37373333)))))) (A (A (B (A (A (B (A (l 41353333) (l 41353333)) (l 41343333)) (B (l 40353333) (l 40343333))) (A (l 40343333) (l 39343333))) (l 39323232)) (B (A (l 38343333) (l 37343333)) (l 37333333))) (B (l 34343333) (l 33323232)))) (D (B (B (C (l 39393728) (l 39393328)) (C (B (l 38383729) (l 37373729)) (C (D (l 37373431) (l 37373428)) (D (l 37373331) (l 37373228))))) (A (A (D (B (l 39343331) (l 39323231)) (l 39333328)) (D (l 37333331) (l 37333329))) (B (l 34343329) (l 32323230)))) (A (B (l 37373325) (l 37333325)) (l 32323226))))) (D .N (D .N (D (A (D (B (A (l 39373030) (l 37373031)) (A (l 39323031) (l 37323131))) (B (l 37372928) (A (l 38322929) (l 37322929)))) (D (l 32323131) (l 32322929))) (C (A (B (l 37372925) (A (l 38322925) (l 36322925))) (l 32322926)) (A (D (l 36322727) (l 36332525)) (l 32322626)))))))) (C .N (C .N (D .N (D .N (C (D (A (C (A (l 38303029) (l 37303029)) (A (l 38292929) (l 36292929))) (l 32292929)) (A (A (D (l 37292927) (l 36292925)) (l 36292926)) (l 32292926))) (C (A (B (A (l 36292726) (l 35292726)) (l 35272726)) (l 32272726)) (A (B (l 35282525) (l 34262525)) (l 32262525)))))))))) (B .N (B .N (C .N (C .N (D .N (D .N (C (l 29292926) (l 26262626)))))))))
end DD
def cert : CT := (.S 0 (.S 0 (.S 1 (.S 1 DD.c0 (.S 2 (.S 2 .N (.S 3 (.S 3 .N (.S 2 DD.c1 (.S 2 (.S 1 (.S 1 DD.c2 (.S 0 DD.c3 DD.c4)) DD.c5) DD.c6))) DD.c7)) DD.c8)) DD.c9) (.S 1 (.S 1 .N (.S 2 (.S 2 .N (.S 3 (.S 3 .N (.S 1 DD.c10 (.S 1 DD.c11 DD.c12))) DD.c13)) DD.c14)) DD.c15)) DD.c16)
end HeFour
end

section
namespace HeFour
theorem q1_ok : q1.ok gq 0 8192 := okq_ok _ _ _ (by decide +kernel)
end HeFour
end

section
namespace HeFour
set_option maxHeartbeats 0 in
theorem t5 : chk true DD.c5 0 83 q4 197 433 q11 197 294 q22 83 433 q5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t6 : chk true DD.c6 0 83 q4 83 433 q5 294 433 q23 83 433 q5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t10 : chk true DD.c10 83 433 q5 83 197 q10 83 433 q5 83 433 q5 = true := by decide +kernel
end HeFour
end

section
namespace HeFour
set_option maxHeartbeats 0 in
theorem t2 : chk true DD.c2 0 83 q4 83 130 q20 197 294 q22 83 433 q5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t11 : chk true DD.c11 83 433 q5 197 294 q22 83 433 q5 83 433 q5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t12 : chk true DD.c12 83 433 q5 294 433 q23 83 433 q5 83 433 q5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t15 : chk true DD.c15 83 433 q5 433 8192 q3 0 8192 q1 0 8192 q1 = true := by decide +kernel
end HeFour
end

section
namespace HeFour
set_option maxHeartbeats 0 in
theorem t3 : chk true DD.c3 0 27 q8 130 197 q21 197 294 q22 83 433 q5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t8 : chk true DD.c8 0 83 q4 83 433 q5 433 8192 q3 0 8192 q1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t9 : chk true DD.c9 0 83 q4 433 8192 q3 0 8192 q1 0 8192 q1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t13 : chk true DD.c13 83 433 q5 83 433 q5 83 433 q5 433 8192 q3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t16 : chk true DD.c16 433 8192 q3 0 8192 q1 0 8192 q1 0 8192 q1 = true := by decide +kernel
end HeFour
end

section
namespace HeFour
set_option maxHeartbeats 0 in
theorem t0 : chk true DD.c0 0 83 q4 0 83 q4 0 8192 q1 0 8192 q1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t1 : chk true DD.c1 0 83 q4 83 433 q5 83 197 q10 83 433 q5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t4 : chk true DD.c4 27 83 q9 130 197 q21 197 294 q22 83 433 q5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t7 : chk true DD.c7 0 83 q4 83 433 q5 83 433 q5 433 8192 q3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem t14 : chk true DD.c14 83 433 q5 83 433 q5 433 8192 q3 0 8192 q1 = true := by decide +kernel
end HeFour
end

section
namespace HeFour
lemma chk_S0 {md : Bool} {x y : CT} {l1 h1 l2 h2 l3 h3 l4 h4 m : Nat} {a b c : Int} {p2 p3 p4 u v : QT}
    (A : chk md x l1 m u l2 h2 p2 l3 h3 p3 l4 h4 p4 = true) (B : chk md y m h1 v l2 h2 p2 l3 h3 p3 l4 h4 p4 = true) :
    chk md (.S 0 x y) l1 h1 (.nd a b c m u v) l2 h2 p2 l3 h3 p3 l4 h4 p4 = true := by
  simp only [chk, A, B, Bool.and_true]
lemma chk_S1 {md : Bool} {x y : CT} {l1 h1 l2 h2 l3 h3 l4 h4 m : Nat} {a b c : Int} {p1 p3 p4 u v : QT}
    (A : chk md x l1 h1 p1 l2 m u l3 h3 p3 l4 h4 p4 = true) (B : chk md y l1 h1 p1 m h2 v l3 h3 p3 l4 h4 p4 = true) :
    chk md (.S 1 x y) l1 h1 p1 l2 h2 (.nd a b c m u v) l3 h3 p3 l4 h4 p4 = true := by
  simp only [chk, A, B, Bool.and_true]
lemma chk_S2 {md : Bool} {x y : CT} {l1 h1 l2 h2 l3 h3 l4 h4 m : Nat} {a b c : Int} {p1 p2 p4 u v : QT}
    (A : chk md x l1 h1 p1 l2 h2 p2 l3 m u l4 h4 p4 = true) (B : chk md y l1 h1 p1 l2 h2 p2 m h3 v l4 h4 p4 = true) :
    chk md (.S 2 x y) l1 h1 p1 l2 h2 p2 l3 h3 (.nd a b c m u v) l4 h4 p4 = true := by
  simp only [chk, A, B, Bool.and_true]
lemma chk_S3 {md : Bool} {x y : CT} {l1 h1 l2 h2 l3 h3 l4 h4 m : Nat} {a b c : Int} {p1 p2 p3 u v : QT}
    (A : chk md x l1 h1 p1 l2 h2 p2 l3 h3 p3 l4 m u = true) (B : chk md y l1 h1 p1 l2 h2 p2 l3 h3 p3 m h4 v = true) :
    chk md (.S 3 x y) l1 h1 p1 l2 h2 p2 l3 h3 p3 l4 h4 (.nd a b c m u v) = true := by
  simp only [chk, A, B, Bool.and_true]
theorem cert_ok : chk true cert 0 8192 q1 0 8192 q1 0 8192 q1 0 8192 q1 = true :=
  (chk_S0 (chk_S0 (chk_S1 (chk_S1 t0 (chk_S2 (chk_S2 (by decide +kernel) (chk_S3 (chk_S3 (by decide +kernel) (chk_S2 t1 (chk_S2 (chk_S1 (chk_S1 t2 (chk_S0 t3 t4)) t5) t6))) t7)) t8)) t9) (chk_S1 (chk_S1 (by decide +kernel) (chk_S2 (chk_S2 (by decide +kernel) (chk_S3 (chk_S3 (by decide +kernel) (chk_S1 t10 (chk_S1 t11 t12))) t13)) t14)) t15)) t16)
end HeFour
end

section
namespace HeFour
def hq1 : QT := (.lf 0 13743895347 0)
def hq2 : QT := (.nd 0 0 0 512 (.nd 0 0 0 256 (.lf 0 0 0) (.lf 0 0 0)) (.nd 0 0 0 768 (.nd 0 0 0 640 (.lf 0 0 0) (.lf 0 0 0)) (.lf 0 0 0)))
def hq3 : QT := (.nd 0 0 0 512 (.lf 0 0 0) (.nd 0 0 0 768 (.lf 0 0 0) (.lf 0 0 0)))
def hq4 : QT := (.lf 0 (-1717986919) 0)
def certH : CT := (.S 1 (.S 2 (.S 1 (.L 388 388 342 252) (.L 345 332 332 266)) (.S 1 (.L 383 383 274 261) (.S 2 (.L 365 341 303 266) (.L 364 342 279 269)))) (.S 1 (.S 1 (.L 352 315 293 272) (.L 341 302 290 275)) (.L 325 288 288 278)))
theorem certH_ok : chk false certH 0 1025 hq1 0 1025 hq2 0 1025 hq3 1024 1025 hq4 = true := by decide +kernel
end HeFour
end

section
namespace HeFour

lemma Cfg.scale {ρ1 ρ2 ρ3 ρ4 a b c d e f : ℝ} (H : Cfg ρ1 ρ2 ρ3 ρ4 a b c d e f) {t : ℝ} (ht : 0 < t) :
    Cfg (t*ρ1) (t*ρ2) (t*ρ3) (t*ρ4) (t*a) (t*b) (t*c) (t*d) (t*e) (t*f) where
  p1 := mul_pos ht H.p1
  h12 := by have := H.h12; gcongr
  h23 := by have := H.h23; gcongr
  h34 := by have := H.h34; gcongr
  a0 := mul_pos ht H.a0
  b0 := mul_pos ht H.b0
  c0 := mul_pos ht H.c0
  d0 := mul_pos ht H.d0
  e0 := mul_pos ht H.e0
  f0 := mul_pos ht H.f0
  ker := fun x y z w hx hy hz hw => by
    have := mul_le_mul_of_nonneg_left (H.ker x y z w hx hy hz hw) (sq_nonneg t)
    nlinarith


/-- the homogeneous inequality, for the region where an electron is far away -/
lemma homog {ρ1 ρ2 ρ3 ρ4 a b c d e f : ℝ} (H : Cfg ρ1 ρ2 ρ3 ρ4 a b c d e f) :
    2 * (ρ1+ρ2+ρ3+ρ4) + ρ4/5 - 8/5*ρ1 ≤ (ρ1^2+ρ2^2)/a + (ρ1^2+ρ3^2)/b + (ρ1^2+ρ4^2)/c + (ρ2^2+ρ3^2)/d
      + (ρ2^2+ρ4^2)/e + (ρ3^2+ρ4^2)/f := by
  have r2 : 0 < ρ2 := H.p1.trans_le H.h12
  have r3 : 0 < ρ3 := r2.trans_le H.h23
  have r4 : 0 < ρ4 := r3.trans_le H.h34
  set t := 1024 / ρ4 with ht
  have t0 : 0 < t := by positivity
  have H' := H.scale t0
  have e4 : t * ρ4 = 1024 := by rw [ht]; field_simp
  have u3 : t * ρ3 ≤ 1024 := e4 ▸ H'.h34
  have u2 : t * ρ2 ≤ 1024 := H'.h23.trans u3
  have u1 : t * ρ1 ≤ 1024 := H'.h12.trans u2
  have O1 : hq1.ok (fun ρ => 13743895347.2 * ρ) 0 1025 := by
    simp only [hq1, QT.ok]
    repeat' constructor
    all_goals (intro ρ h1 h2; push_cast at h1; norm_num; nlinarith)
  have O2 : hq2.ok (fun _ => 0) 0 1025 := by
    simp only [hq2, QT.ok]
    repeat' constructor
    all_goals (intro ρ h1 h2; norm_num)
  have O3 : hq3.ok (fun _ => 0) 0 1025 := by
    simp only [hq3, QT.ok]
    repeat' constructor
    all_goals (intro ρ h1 h2; norm_num)
  have O4 : hq4.ok (fun ρ => -1717986918.4 * ρ) 1024 1025 := by
    simp only [hq4, QT.ok]
    intro ρ h1 h2; push_cast at h1; norm_num; nlinarith
  have := chk_sound H' certH certH_ok O1 O2 O3 O4 (by simpa using H'.p1.le) (by push_cast; linarith)
    (by have := mul_pos t0 r2; push_cast; linarith) (by push_cast; linarith)
    (by have := mul_pos t0 r3; push_cast; linarith) (by push_cast; linarith)
    (by rw [e4]; norm_num) (by rw [e4]; norm_num)
  simp only [Val, cond_false] at this
  have sc : ∀ {x y δ : ℝ}, 0 < δ → ((t*x)^2 + (t*y)^2 + 0)/(t*δ) = t * ((x^2+y^2)/δ) := by
    intro x y δ hδ; field_simp; ring
  rw [sc H.a0, sc H.b0, sc H.c0, sc H.d0, sc H.e0, sc H.f0] at this
  have h2 : 0 ≤ t * (8589934592 * (((ρ1^2+ρ2^2)/a + (ρ1^2+ρ3^2)/b + (ρ1^2+ρ4^2)/c + (ρ2^2+ρ3^2)/d
      + (ρ2^2+ρ4^2)/e + (ρ3^2+ρ4^2)/f) - (2 * (ρ1+ρ2+ρ3+ρ4) + ρ4/5 - 8/5*ρ1))) := by
    refine this.trans (le_of_eq ?_); ring
  have h3 := nonneg_of_mul_nonneg_right h2 t0
  linarith

lemma qR_ge {r : ℝ} (hr : 0 ≤ r) : -4.2 ≤ qR r := by
  unfold qR Nq Dq
  rw [le_div_iff₀ (by positivity)]
  have : 0 ≤ r^3 ∧ 0 ≤ r^2 ∧ 0 ≤ r^4 ∧ 0 ≤ r^5 ∧ 0 ≤ r^6 ∧ 0 ≤ r^7 ∧ 0 ≤ r^8 := by refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> positivity
  obtain ⟨_,_,_,_,_,_,_⟩ := this
  nlinarith

/-- the four-electron potential, in atomic units -/
noncomputable def Pot (r1 r2 r3 r4 a b c d e f : ℝ) : ℝ :=
  ((r1^2+r2^2+2+Fi r1 r2 r3 r4/5)/a + (r1^2+r3^2+2+Fi r1 r2 r3 r4/5)/b + (r1^2+r4^2+2+Fi r1 r2 r3 r4/5)/c
    + (r2^2+r3^2+2+Fi r1 r2 r3 r4/5)/d + (r2^2+r4^2+2+Fi r1 r2 r3 r4/5)/e + (r3^2+r4^2+2+Fi r1 r2 r3 r4/5)/f)
  - 2 * (r1+r2+r3+r4) + (qR r1 + qR r2 + qR r3 + qR r4)
  + Fi r1 r2 r3 r4/5 * (2.745 - 2 * Bi r1 r2 r3 r4) + 2.39

theorem pot_ge {r1 r2 r3 r4 a b c d e f : ℝ} (H : Cfg r1 r2 r3 r4 a b c d e f) :
    0.01 ≤ Pot r1 r2 r3 r4 a b c d e f := by
  have p2 : 0 < r2 := H.p1.trans_le H.h12
  have p3 : 0 < r3 := p2.trans_le H.h23
  have p4 : 0 < r4 := p3.trans_le H.h34
  have p1 := H.p1
  have hF := Fi_pos p1 p2 p3 p4
  rcases lt_or_ge r4 128 with h | h
  · have H' := H.scale (t := 64) (by norm_num)
    have := H.h12
    have := H.h23
    have := H.h34
    have key := chk_sound H' cert cert_ok q1_ok q1_ok q1_ok q1_ok (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
    have eF : Fi (64*r1) (64*r2) (64*r3) (64*r4) = 4096 * Fi r1 r2 r3 r4 := by
      unfold Fi
      rw [show (4096:ℝ) = (1/4096)⁻¹ by norm_num, ← mul_inv]
      congr 1; field_simp; ring
    have eB : Bi (64*r1) (64*r2) (64*r3) (64*r4) = Bi r1 r2 r3 r4 / 64 := by unfold Bi; field_simp
    have eg : ∀ r, gq (64*r) = 549755813888 * qR r := fun r => by unfold gq; rw [mul_div_cancel_left₀ _ (by norm_num)]
    simp only [Val, cond_true, tR, bR, eF, eB, eg] at key
    have sc : ∀ {x y δ F : ℝ}, 0 < δ → ((64*x)^2 + (64*y)^2 + (8192 + 4096*F/5))/(64*δ) = 64 * ((x^2+y^2+2+F/5)/δ) := by
      intro x y δ F hδ; field_simp; ring
    rw [sc H.a0, sc H.b0, sc H.c0, sc H.d0, sc H.e0, sc H.f0] at key
    unfold Pot
    have ee : ∀ S R Q F B : ℝ, 1308418837053 + 134217728/5*(4096*F)*(2.745 - 128*(B/64)) + 8589934592*(64*S)
        + 549755813888*Q - 17179869184*(64*R) = 549755813888 * (S - 2*R + Q + F/5*(2.745-2*B) + 1308418837053/549755813888) := by
      intros; ring
    have k2 : 0 ≤ 549755813888 * (((r1^2+r2^2+2+Fi r1 r2 r3 r4/5)/a + (r1^2+r3^2+2+Fi r1 r2 r3 r4/5)/b + (r1^2+r4^2+2+Fi r1 r2 r3 r4/5)/c
        + (r2^2+r3^2+2+Fi r1 r2 r3 r4/5)/d + (r2^2+r4^2+2+Fi r1 r2 r3 r4/5)/e + (r3^2+r4^2+2+Fi r1 r2 r3 r4/5)/f)
        - 2*(r1+r2+r3+r4) + (qR r1 + qR r2 + qR r3 + qR r4) + Fi r1 r2 r3 r4/5*(2.745-2*Bi r1 r2 r3 r4) + 1308418837053/549755813888) := by
      rw [← ee]; refine key.trans (le_of_eq ?_); ring
    have k3 := nonneg_of_mul_nonneg_right k2 (by norm_num)
    have : (1308418837053/549755813888 : ℝ) ≤ 2.38 := by norm_num
    linarith
  · have h1 := homog H
    have m : ∀ {x y δ : ℝ}, 0 < δ → (x^2+y^2)/δ ≤ (x^2+y^2+2+Fi r1 r2 r3 r4/5)/δ := by
      intro x y δ hδ; exact div_le_div_of_nonneg_right (by linarith) hδ.le
    have := m (x := r1) (y := r2) H.a0
    have := m (x := r1) (y := r3) H.b0
    have := m (x := r1) (y := r4) H.c0
    have := m (x := r2) (y := r3) H.d0
    have := m (x := r2) (y := r4) H.e0
    have := m (x := r3) (y := r4) H.f0
    have := qR_ge p1.le
    have := qR_ge p2.le
    have := qR_ge p3.le
    have := qR_ge p4.le
    have fb := FiBi p1 p2 p3 p4
    have lo : r1^2/4 ≤ Fi r1 r2 r3 r4 := by
      unfold Fi
      rw [le_inv_comm₀ (by positivity) (by positivity), inv_div]
      have g : ∀ {x : ℝ}, r1 ≤ x → 1/x^2 ≤ 1/r1^2 := fun hx => by gcongr
      have := g H.h12
      have := g (H.h12.trans H.h23)
      have := g ((H.h12.trans H.h23).trans H.h34)
      have : 4/r1^2 = 1/r1^2+1/r1^2+1/r1^2+1/r1^2 := by ring
      linarith
    unfold Pot
    nlinarith [sq_nonneg (r1 - 8.7)]
end HeFour
end

section
open MeasureTheory Set Metric Real
open scoped RealInnerProductSpace ENNReal
namespace HeFour
abbrev E3 := IonLieb.E3
abbrev S2 := sphere (0 : E3) 1
noncomputable abbrev sg : Measure S2 := (volume : Measure E3).toSphere
noncomputable abbrev bv (α : Fin 3) : E3 := EuclideanSpace.single α 1
lemma fr : Module.finrank ℝ E3 = 3 := by simp

lemma polar_l {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ ω : S2, (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * F (t • (ω : E3))) ∂sg := by
  have mp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have h1 : ∫⁻ x, F x = ∫⁻ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂(Measure.comap (Subtype.val) (volume : Measure E3)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl]
    rw [← lintegral_add_compl F (measurableSet_singleton (0:E3)).compl]
    simp
  have hg : Measurable (fun p : S2 × Ioi (0:ℝ) => F ((p.2 : ℝ) • (p.1 : E3))) := by
    refine hF.comp ?_
    fun_prop
  have h2 : ∫⁻ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂(Measure.comap (Subtype.val) (volume : Measure E3)) =
      ∫⁻ p, F ((p.2 : ℝ) • (p.1 : E3)) ∂(sg.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp.lintegral_comp hg]
    refine lintegral_congr fun x => ?_
    congr 1
    have hx : (x : E3) ≠ 0 := x.2
    simp [smul_smul, norm_ne_zero_iff.2 hx]
  rw [h1, h2, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hm : Measurable (fun t : Ioi (0:ℝ) => ENNReal.ofReal ((t:ℝ) ^ 2)) := by fun_prop
  rw [fr, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hm (by exact hg.comp (by fun_prop : Measurable fun t : Ioi (0:ℝ) => (ω, t)))]
  simp only [Pi.mul_apply]
  exact lintegral_subtype_comap measurableSet_Ioi (fun t : ℝ => ENNReal.ofReal (t ^ 2) * F (t • (ω:E3)))

/-- unit vector in the direction of `x` -/
noncomputable def un (x : E3) : E3 := ‖x‖⁻¹ • x
lemma un_smul {t : ℝ} (ht : 0 < t) (ω : S2) : un (t • (ω:E3)) = ω := by
  have : ‖(ω:E3)‖ = 1 := by simpa using ω.2
  unfold un
  rw [norm_smul, this, mul_one, Real.norm_of_nonneg ht.le, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
lemma meas_un : Measurable un := by unfold un; fun_prop
noncomputable def Ga (x : E3) : ℝ := exp (-(1/2) * ‖x‖ ^ 2)
lemma Ga_pos (x : E3) : 0 < Ga x := exp_pos _
lemma cont_Ga : Continuous Ga := by unfold Ga; fun_prop
noncomputable def kk : ℝ := √(π / 2)
lemma kk_pos : 0 < kk := by unfold kk; positivity

/-- radial Gaussian moments -/
lemma mom (n : ℕ) (c : ℝ) (hc : (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) = c * kk) (h0 : 0 ≤ c) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ n * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (c * kk) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) (b := 1/2) (by norm_num)
    (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) (by norm_num)
  rw [hc] at h
  have e : ∀ t ∈ Ioi (0:ℝ), t ^ (n:ℝ) * exp (-(1/2) * t ^ (2:ℝ)) = t ^ n * exp (-(1/2) * t ^ 2) := by
    intro t _; rw [Real.rpow_natCast, Real.rpow_two]
  rw [setIntegral_congr_fun measurableSet_Ioi e] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · by_contra hn
    rw [integral_undef hn] at h
    rcases h0.eq_or_lt with h' | h'
    · have hG : 0 < Gamma (((n:ℝ)+1)/2) := Gamma_pos_of_pos (by positivity)
      rw [← h', zero_mul] at hc
      have : 0 < (1/2:ℝ) ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) := by positivity
      linarith
    · have := mul_pos h' kk_pos; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : (0:ℝ) < t := ht
    positivity

lemma half_rpow : (1/2:ℝ) ^ (-(1:ℝ)/2) = √2 := by
  rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  norm_num
lemma kk_eq : √2 * (1/2) * √π = kk := by
  unfold kk
  rw [Real.sqrt_div pi_pos.le]
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : 0 < √2 := by positivity
  field_simp
  nlinarith
lemma mom0 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 0 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := by
  have := mom 0 1 (by
    have : ((0:ℕ):ℝ) = 0 := by norm_num
    rw [this, zero_add, half_rpow, Gamma_one_half_eq, kk_eq, one_mul]) (by norm_num)
  rwa [one_mul] at this
lemma mom2 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal kk := by
  have := mom 2 1 (by
    have e1 : (-(((2:ℕ):ℝ)+1)/2) = -(1:ℝ)/2 + (-1) := by push_cast; norm_num
    have e2 : ((((2:ℕ):ℝ)+1)/2) = 1/2 + 1 := by push_cast; norm_num
    rw [e1, e2, Real.rpow_add (by norm_num), half_rpow, Gamma_add_one (by norm_num), Gamma_one_half_eq, ← kk_eq, Real.rpow_neg_one]
    ring) (by norm_num)
  rwa [one_mul] at this
lemma mom4 : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 4 * exp (-(1/2) * t ^ 2)) = ENNReal.ofReal (3 * kk) :=
  mom 4 3 (by
    have e1 : (-(((4:ℕ):ℝ)+1)/2) = -(1:ℝ)/2 + (-1) + (-1) := by push_cast; norm_num
    have e2 : ((((4:ℕ):ℝ)+1)/2) = 1/2 + 1 + 1 := by push_cast; norm_num
    rw [e1, e2, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), half_rpow, Gamma_add_one (by norm_num),
      Gamma_add_one (by norm_num), Gamma_one_half_eq, ← kk_eq, Real.rpow_neg_one]
    ring) (by norm_num)

lemma gpol_aux (n : ℕ) (c : ℝ≥0∞) {w : ℝ → ℝ} (hw : Measurable w)
    (hc : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) = c) {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, ENNReal.ofReal (w ‖x‖) * H (un x) = c * ∫⁻ ω : S2, H ω ∂sg := by
  have hm : Measurable (fun x : E3 => ENNReal.ofReal (w ‖x‖) * H (un x)) :=
    (hw.comp measurable_norm).ennreal_ofReal.mul (hH.comp meas_un)
  have hH' : Measurable (fun ω : S2 => H ω) := hH.comp measurable_subtype_coe
  rw [polar_l hm, ← lintegral_const_mul _ hH']
  refine lintegral_congr fun ω => ?_
  have hω : ‖(ω:E3)‖ = 1 := by simpa using ω.2
  have : ∀ t ∈ Ioi (0:ℝ), ENNReal.ofReal (t ^ 2) * (ENNReal.ofReal (w ‖t • (ω:E3)‖) * H (un (t • (ω:E3)))) =
      ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (w t) * H ω := by
    intro t ht
    have ht' : (0:ℝ) < t := ht
    rw [un_smul ht', norm_smul, hω, mul_one, Real.norm_of_nonneg ht'.le, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioi this, lintegral_mul_const _ (by fun_prop), hc]

lemma gpol {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, ENNReal.ofReal (Ga x) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : S2, H ω ∂sg := by
  refine gpol_aux 0 _ (w := fun t => exp (-(1/2) * t ^ 2)) (by fun_prop) ?_ hH
  rw [← mom2]
  refine lintegral_congr fun t => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
lemma gpol_inv {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, ENNReal.ofReal (Ga x * (‖x‖⁻¹) ^ 2) * H (un x) = ENNReal.ofReal kk * ∫⁻ ω : S2, H ω ∂sg := by
  refine gpol_aux 0 _ (w := fun t => exp (-(1/2) * t ^ 2) * (t⁻¹) ^ 2) (by fun_prop) ?_ hH
  rw [← mom0]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : (0:ℝ) < t := ht
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp
lemma g_mass : ∫⁻ x, ENNReal.ofReal (Ga x) = ENNReal.ofReal kk * sg univ := by
  have := gpol (H := fun _ => 1) measurable_const
  simpa using this
lemma g_sq : ∫⁻ x, ENNReal.ofReal (Ga x * ‖x‖ ^ 2) = ENNReal.ofReal (3 * kk) * sg univ := by
  have := gpol_aux 0 (ENNReal.ofReal (3 * kk)) (w := fun t => exp (-(1/2) * t ^ 2) * t ^ 2) (by fun_prop) (by
    rw [← mom4]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring) (H := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, one_mul] at this
  exact this
end HeFour
end

section
open MeasureTheory Set Metric Real
open scoped RealInnerProductSpace ENNReal
namespace HeFour

lemma mp_sh2 (b : ℝ) : MeasurePreserving (fun p : E3 × E3 => (p.1, p.2 + b • p.1)) (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id (volume : Measure E3)).skew_product (g := fun x y => y + b • x) (by fun_prop)
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_right (volume : Measure E3) (b • x)).map_eq)
lemma mp_sh1 (a : ℝ) : MeasurePreserving (fun p : E3 × E3 => (p.1 + a • p.2, p.2)) (volume.prod volume) (volume.prod volume) :=
  (Measure.measurePreserving_swap.comp (mp_sh2 a)).comp Measure.measurePreserving_swap

lemma mp_rot {θ : ℝ} (h : sin θ ≠ 0) : MeasurePreserving
    (fun p : E3 × E3 => (cos θ • p.1 + sin θ • p.2, (-sin θ) • p.1 + cos θ • p.2)) (volume.prod volume) (volume.prod volume) := by
  have := ((mp_sh1 ((1 - cos θ) / sin θ)).comp (mp_sh2 (-sin θ))).comp (mp_sh1 ((1 - cos θ) / sin θ))
  convert this using 1
  funext p
  have e1 : 1 + (1 - cos θ) / sin θ * (-sin θ) = cos θ := by field_simp; ring
  have e2 : (1 - cos θ) / sin θ * (1 + cos θ) = sin θ := by
    field_simp; have := sin_sq_add_cos_sq θ; nlinarith
  simp only [Function.comp]
  ext1
  · simp only
    have : p.1 + ((1 - cos θ) / sin θ) • p.2 + ((1 - cos θ) / sin θ) • (p.2 + (-sin θ) • (p.1 + ((1 - cos θ) / sin θ) • p.2))
        = (1 + (1 - cos θ) / sin θ * (-sin θ)) • p.1 + ((1 - cos θ) / sin θ * (1 + (1 + (1 - cos θ) / sin θ * (-sin θ)))) • p.2 := by module
    rw [this, e1, e2]
  · simp only
    have : p.2 + (-sin θ) • (p.1 + ((1 - cos θ) / sin θ) • p.2) = (-sin θ) • p.1 + (1 + (1 - cos θ) / sin θ * (-sin θ)) • p.2 := by module
    rw [this, e1]

lemma iso_mom (A : E3 →L[ℝ] ℝ) :
    ∫⁻ q, ENNReal.ofReal (Ga q * (A q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (∑ α, (A (bv α)) ^ 2) := by
  set M : E3 → ℝ≥0∞ := fun a => ∫⁻ q, ENNReal.ofReal (Ga q * ⟪a, q⟫ ^ 2) with hM
  have inv : ∀ a b : E3, ‖a‖ = ‖b‖ → M a = M b := by
    intro a b hab
    set R := Submodule.reflection (ℝ ∙ (a - b))ᗮ
    have hR : R a = b := Submodule.reflection_sub hab
    have mp := R.measurePreserving
    have hm : Measurable (fun q => ENNReal.ofReal (Ga q * ⟪b, q⟫ ^ 2)) := by have := cont_Ga; fun_prop
    simp only [hM]
    rw [← mp.lintegral_comp hm]
    refine lintegral_congr fun q => ?_
    simp only [Ga]
    rw [← hR, R.inner_map_map, R.norm_map]
  obtain ⟨a, ha⟩ : ∃ a : E3, ∀ q, A q = ⟪a, q⟫ :=
    ⟨(InnerProductSpace.toDual ℝ E3).symm A, fun q => by simp⟩
  have hna : ∑ α, (A (bv α)) ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ha, EuclideanSpace.inner_single_right]; simp
  have h3 : 3 * M a = ENNReal.ofReal (‖a‖ ^ 2) * (ENNReal.ofReal (3 * kk) * sg univ) := by
    have h1 : ∀ α : Fin 3, M a = M (‖a‖ • bv α) := fun α => inv _ _ (by simp [norm_smul])
    calc 3 * M a = ∑ _α : Fin 3, M a := by simp
      _ = ∑ α : Fin 3, M (‖a‖ • bv α) := Finset.sum_congr rfl fun α _ => h1 α
      _ = ∫⁻ q, ∑ α : Fin 3, ENNReal.ofReal (Ga q * ⟪‖a‖ • bv α, q⟫ ^ 2) := by
          rw [lintegral_finsetSum _ fun α _ => by have := cont_Ga; fun_prop]
      _ = ∫⁻ q, ENNReal.ofReal (‖a‖ ^ 2) * ENNReal.ofReal (Ga q * ‖q‖ ^ 2) := by
          refine lintegral_congr fun q => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun α _ => mul_nonneg (Ga_pos q).le (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          have hq : ‖q‖ ^ 2 = ∑ α, ‖q α‖ ^ 2 := EuclideanSpace.norm_sq_eq q
          rw [hq, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp; ring
      _ = _ := by rw [lintegral_const_mul _ (by have := cont_Ga; fun_prop), g_sq]
  have h4 : ∫⁻ q, ENNReal.ofReal (Ga q * (A q) ^ 2) = M a := by simp only [hM, ha]
  rw [h4, hna]
  have h5 : ENNReal.ofReal (3 * kk) = 3 * ENNReal.ofReal kk := by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [h5] at h3
  have h6 : 3 * M a = 3 * (ENNReal.ofReal kk * sg univ * ENNReal.ofReal (‖a‖ ^ 2)) := by rw [h3]; ring
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h6

/-- Cauchy–Schwarz along a path -/
lemma path_cs {h h' : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hd : ∀ θ ∈ Icc 0 L, HasDerivAt h (h' θ) θ)
    (hc : ContinuousOn h' (Icc 0 L)) :
    ENNReal.ofReal ((h L - h 0) ^ 2) ≤ ENNReal.ofReal L * ∫⁻ θ in Ioc 0 L, ENNReal.ofReal (h' θ ^ 2) := by
  have hu : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
  have i1 : IntervalIntegrable h' volume 0 L := (hu ▸ hc).intervalIntegrable
  have i2 : IntervalIntegrable (fun θ => h' θ ^ 2) volume 0 L := (hu ▸ (hc.pow 2)).intervalIntegrable
  have f : ∫ θ in (0:ℝ)..L, h' θ = h L - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => hd θ (hu ▸ hθ)) i1
  set m := (h L - h 0) / L with hm
  have key : 0 ≤ ∫ θ in (0:ℝ)..L, (h' θ - m) ^ 2 := intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
  have e : ∫ θ in (0:ℝ)..L, (h' θ - m) ^ 2 = (∫ θ in (0:ℝ)..L, h' θ ^ 2) - 2 * m * (h L - h 0) + m ^ 2 * L := by
    have : ∀ θ, (h' θ - m) ^ 2 = h' θ ^ 2 - 2 * m * h' θ + m ^ 2 := fun θ => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (by simp), intervalIntegral.integral_sub i2 (i1.const_mul _),
      intervalIntegral.integral_const_mul, f]
    simp; ring
  have k2 : (h L - h 0) ^ 2 ≤ L * ∫ θ in (0:ℝ)..L, h' θ ^ 2 := by
    rw [e, hm] at key
    have : 0 ≤ L * ((∫ θ in (0:ℝ)..L, h' θ ^ 2) - 2 * ((h L - h 0) / L) * (h L - h 0) + ((h L - h 0) / L) ^ 2 * L) := mul_nonneg hL.le key
    have e2 : L * ((∫ θ in (0:ℝ)..L, h' θ ^ 2) - 2 * ((h L - h 0) / L) * (h L - h 0) + ((h L - h 0) / L) ^ 2 * L) =
      L * (∫ θ in (0:ℝ)..L, h' θ ^ 2) - (h L - h 0) ^ 2 := by field_simp; ring
    linarith
  refine (ENNReal.ofReal_le_ofReal k2).trans ?_
  rw [ENNReal.ofReal_mul hL.le, intervalIntegral.integral_of_le hL.le,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).1 i2)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]

/-- derivative of the direction of a moving point -/
lemma hasDerivAt_un {p : ℝ → E3} {p' : E3} {θ : ℝ} (h : HasDerivAt p p' θ) (h0 : p θ ≠ 0) :
    HasDerivAt (fun θ => un (p θ)) (‖p θ‖⁻¹ • (p' - ⟪un (p θ), p'⟫ • un (p θ))) θ := by
  have hn : 0 < ‖p θ‖ := norm_pos_iff.2 h0
  have h1 : HasDerivAt (fun θ => ‖p θ‖ ^ 2) (2 * ⟪p θ, p'⟫) θ := h.norm_sq
  have h2 : HasDerivAt (fun θ => ‖p θ‖) (2 * ⟪p θ, p'⟫ / (2 * ‖p θ‖)) θ := by
    have := h1.sqrt (by positivity)
    simpa only [Real.sqrt_sq (norm_nonneg _)] using this
  have h3 := (h2.inv hn.ne').smul h
  have e : ‖p θ‖⁻¹ • (p' - ⟪un (p θ), p'⟫ • un (p θ)) =
      (‖p θ‖)⁻¹ • p' + (-(2 * ⟪p θ, p'⟫ / (2 * ‖p θ‖)) / ‖p θ‖ ^ 2) • p θ := by
    unfold un
    rw [inner_smul_left]
    simp only [conj_trivial, smul_sub, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  rw [e]
  exact h3
end HeFour
end

section
open MeasureTheory Set Metric Real
open scoped RealInnerProductSpace ENNReal
namespace HeFour

instance : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere (0:E3) 1)
lemma S2_norm (ω : S2) : ‖(ω:E3)‖ = 1 := by simpa using ω.2
lemma un_S2 (ω : S2) : un (ω:E3) = ω := by unfold un; rw [S2_norm]; simp

/-- tangential derivative -/
noncomputable def Tq (u : E3 → ℝ) (r : ℝ) (p q : E3) : ℝ := fderiv ℝ u (r • un p) (q - ⟪un p, q⟫ • un p)

section
variable {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ)
include hu

lemma cont_fd : Continuous (fun z : E3 × E3 => fderiv ℝ u z.1 z.2) :=
  ((hu.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd

lemma meas_Tq : Measurable (fun z : E3 × E3 => Tq u r z.1 z.2) := by
  have h1 : Measurable (fun z : E3 × E3 => ((r • un z.1, z.2 - ⟪un z.1, z.2⟫ • un z.1) : E3 × E3)) := by
    have := meas_un
    have h2 : Measurable (fun z : E3 × E3 => un z.1) := this.comp measurable_fst
    have h3 : Measurable (fun z : E3 × E3 => ⟪un z.1, z.2⟫) := h2.inner measurable_snd
    exact (h2.const_smul r).prodMk (measurable_snd.sub (h3.smul h2))
  exact (cont_fd hu).measurable.comp h1

noncomputable def Dp (u : E3 → ℝ) (r : ℝ) (p : E3) : ℝ := ∑ α, (Tq u r p (bv α)) ^ 2

lemma meas_Dp : Measurable (Dp u r) := by
  unfold Dp
  exact Finset.measurable_sum _ fun α _ => ((meas_Tq hu r).comp (measurable_id.prodMk measurable_const)).pow_const 2

omit hu in
lemma Tq_mom (p : E3) : ∫⁻ q, ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2) = ENNReal.ofReal kk * sg univ * ENNReal.ofReal (Dp u r p) := by
  have := iso_mom ((fderiv ℝ u (r • un p)).comp (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (un p)).smulRight (un p)))
  simpa [Tq, Dp] using this

lemma inner_int : ∫⁻ z : E3 × E3, ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2) ∂(volume.prod volume) =
    ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : S2, ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg) := by
  have hG1 : Measurable (fun z : E3 × E3 => Ga z.1) := cont_Ga.measurable.comp measurable_fst
  have hG2 : Measurable (fun z : E3 × E3 => Ga z.2) := cont_Ga.measurable.comp measurable_snd
  have hT := meas_Tq hu r
  have hm : Measurable (fun z : E3 × E3 => ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2)) :=
    ((hG1.mul hG2).mul (((measurable_const.mul measurable_fst.norm.inv).mul hT).pow_const 2)).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  have hD := meas_Dp hu r
  have h1 : ∀ p : E3, ∫⁻ q, ENNReal.ofReal (Ga p * Ga q * (r * ‖p‖⁻¹ * Tq u r p q) ^ 2) =
      ENNReal.ofReal kk * sg univ * (ENNReal.ofReal (Ga p * (‖p‖⁻¹) ^ 2) * ENNReal.ofReal (r ^ 2 * Dp u r (un p))) := by
    intro p
    have hc : 0 ≤ Ga p * (‖p‖⁻¹) ^ 2 * r ^ 2 := by have := Ga_pos p; positivity
    have : ∀ q, ENNReal.ofReal (Ga p * Ga q * (r * ‖p‖⁻¹ * Tq u r p q) ^ 2) =
        ENNReal.ofReal (Ga p * (‖p‖⁻¹) ^ 2 * r ^ 2) * ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2) := by
      intro q; rw [← ENNReal.ofReal_mul hc]; congr 1; ring
    simp_rw [this]
    have hq : Measurable (fun q => ENNReal.ofReal (Ga q * (Tq u r p q) ^ 2)) :=
      (cont_Ga.measurable.mul ((hT.comp (measurable_const.prodMk measurable_id)).pow_const 2)).ennreal_ofReal
    rw [lintegral_const_mul _ hq, Tq_mom, ENNReal.ofReal_mul (by have := Ga_pos p; positivity), ENNReal.ofReal_mul (sq_nonneg r)]
    have hun : Dp u r (un p) = Dp u r p := by
      have : un (un p) = un p := by
        by_cases h : p = 0
        · simp [h, un]
        · have : ‖un p‖ = 1 := by unfold un; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
          conv_lhs => unfold un
          rw [show ‖‖p‖⁻¹ • p‖ = 1 from this]; simp [un]
      simp only [Dp, Tq, this]
    rw [hun]; ring
  simp_rw [h1]
  have hH : Measurable (fun p : E3 => ENNReal.ofReal (r ^ 2 * Dp u r p)) := (hD.const_mul _).ennreal_ofReal
  rw [lintegral_const_mul _ (by
    exact ((cont_Ga.measurable.mul (measurable_norm.inv.pow_const 2)).ennreal_ofReal).mul (hH.comp meas_un)), gpol_inv hH]

omit hu in
lemma dir_deriv {p : ℝ → E3} {q : E3} {θ : ℝ} (h : HasDerivAt p q θ) (h0 : p θ ≠ 0) :
    HasDerivAt (fun θ => r • un (p θ)) (r • (‖p θ‖⁻¹ • (q - ⟪un (p θ), q⟫ • un (p θ)))) θ :=
  (hasDerivAt_un h h0).fun_const_smul r

lemma comp_deriv {g : ℝ → E3} {g' : E3} {θ : ℝ} (h : HasDerivAt g g' θ) :
    HasDerivAt (fun θ => u (g θ)) (fderiv ℝ u (g θ) g') θ := by
  have h1 : HasFDerivAt u (fderiv ℝ u (g θ)) (g θ) := ((hu.differentiable (by norm_num)) (g θ)).hasFDerivAt
  exact h1.comp_hasDerivAt θ h

omit hu in
lemma Tq_scale (y q : E3) (c : ℝ) : r * c * Tq u r y q = fderiv ℝ u (r • un y) (r • (c • (q - ⟪un y, q⟫ • un y))) := by
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc, Tq]

lemma Tq_cont {p p' : ℝ → E3} {K : Set ℝ} (h : ContinuousOn (fun θ => un (p θ)) K) (h' : Continuous p') :
    ContinuousOn (fun θ => Tq u r (p θ) (p' θ)) K := by
  have h2 : ContinuousOn (fun θ => ⟪un (p θ), p' θ⟫) K := ContinuousOn.inner (𝕜 := ℝ) h h'.continuousOn
  have h3 : ContinuousOn (fun θ => ⟪un (p θ), p' θ⟫ • un (p θ)) K := h2.smul h
  have h1 : ContinuousOn (fun θ => ((r • un (p θ), p' θ - ⟪un (p θ), p' θ⟫ • un (p θ)) : E3 × E3)) K :=
    (h.const_smul r).prodMk (h'.continuousOn.sub h3)
  exact (cont_fd hu).comp_continuousOn h1

lemma path_gen {p p' : ℝ → E3} {L : ℝ} (hL : 0 < L) (hp : ∀ θ, HasDerivAt p (p' θ) θ) (hcp' : Continuous p')
    (hne : ∀ θ ∈ Icc 0 L, p θ ≠ 0) :
    ENNReal.ofReal ((u (r • un (p L)) - u (r • un (p 0))) ^ 2) ≤ ENNReal.ofReal L * ∫⁻ θ in Ioc 0 L,
      ENNReal.ofReal ((r * ‖p θ‖⁻¹ * Tq u r (p θ) (p' θ)) ^ 2) := by
  have hcp : Continuous p := continuous_iff_continuousAt.2 fun θ => (hp θ).continuousAt
  have hd : ∀ θ ∈ Icc 0 L, HasDerivAt (fun θ => u (r • un (p θ))) (r * ‖p θ‖⁻¹ * Tq u r (p θ) (p' θ)) θ := by
    intro θ hθ
    rw [Tq_scale]
    exact comp_deriv hu (dir_deriv r (hp θ) (hne θ hθ))
  have hinv : ContinuousOn (fun θ => ‖p θ‖⁻¹) (Icc 0 L) := hcp.norm.continuousOn.inv₀ fun θ hθ => norm_ne_zero_iff.2 (hne θ hθ)
  have hcun : ContinuousOn (fun θ => un (p θ)) (Icc 0 L) := hinv.smul hcp.continuousOn
  exact path_cs hL hd ((continuousOn_const.mul hinv).mul (Tq_cont hu r hcun hcp'))

omit hu in
lemma circ_ne {x y : E3} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x}) (θ : ℝ) : cos θ • x + sin θ • y ≠ 0 := by
  intro h
  by_cases hs : sin θ = 0
  · have hc : cos θ ≠ 0 := by intro hc; have := sin_sq_add_cos_sq θ; rw [hs, hc] at this; norm_num at this
    rw [hs, zero_smul, add_zero, smul_eq_zero] at h
    exact h.elim hc hx
  · apply hy
    rw [Submodule.mem_span_singleton]
    refine ⟨-(sin θ)⁻¹ * cos θ, ?_⟩
    have h2 : sin θ • y = -(cos θ • x) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    have : y = (sin θ)⁻¹ • (sin θ • y) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [this, h2]; module

lemma path_pt {x y : E3} (hx : x ≠ 0) (hy : y ∉ Submodule.span ℝ {x}) :
    ENNReal.ofReal ((u (r • un x) - u (r • un y)) ^ 2) ≤ ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2),
      ENNReal.ofReal ((r * ‖cos θ • x + sin θ • y‖⁻¹ * Tq u r (cos θ • x + sin θ • y) ((-sin θ) • x + cos θ • y)) ^ 2) := by
  have hp : ∀ θ, HasDerivAt (fun θ => cos θ • x + sin θ • y) ((-sin θ) • x + cos θ • y) θ := fun θ =>
    ((hasDerivAt_cos θ).smul_const x).add ((hasDerivAt_sin θ).smul_const y)
  have := path_gen hu r (L := π/2) (by positivity) hp (by fun_prop) (fun θ _ => circ_ne hx hy θ)
  have e1 : cos (π/2) • x + sin (π/2) • y = y := by simp
  have e2 : cos (0:ℝ) • x + sin (0:ℝ) • y = x := by simp
  simp only [e1, e2] at this
  rwa [← neg_sub, neg_sq] at this

lemma gauss_sph : ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) ≤
    ENNReal.ofReal (π/2) * (ENNReal.ofReal (π/2) *
      (ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : S2, ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg))) := by
  set F : E3 × E3 → ℝ≥0∞ := fun z => ENNReal.ofReal (Ga z.1 * Ga z.2 * (r * ‖z.1‖⁻¹ * Tq u r z.1 z.2) ^ 2) with hF
  have hG1 : Measurable (fun z : E3 × E3 => Ga z.1) := cont_Ga.measurable.comp measurable_fst
  have hG2 : Measurable (fun z : E3 × E3 => Ga z.2) := cont_Ga.measurable.comp measurable_snd
  have hFm : Measurable F := ((hG1.mul hG2).mul (((measurable_const.mul measurable_fst.norm.inv).mul (meas_Tq hu r)).pow_const 2)).ennreal_ofReal
  set R : ℝ → E3 × E3 → E3 × E3 := fun θ p => (cos θ • p.1 + sin θ • p.2, (-sin θ) • p.1 + cos θ • p.2) with hR
  have hRm : Measurable (fun q : (E3 × E3) × ℝ => R q.2 q.1) := by
    simp only [hR]; exact Continuous.measurable (by fun_prop)
  have hGR : ∀ θ (z : E3 × E3), Ga (R θ z).1 * Ga (R θ z).2 = Ga z.1 * Ga z.2 := by
    intro θ z
    simp only [Ga, hR, ← Real.exp_add]
    congr 1
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, inner_smul_left, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial, neg_sq]
    have := sin_sq_add_cos_sq θ
    linear_combination (-(1/2) * (‖z.1‖^2 + ‖z.2‖^2)) * this
  have step : ∀ x : E3, x ≠ 0 → ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) ≤
      ∫⁻ y : E3, ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), F (R θ (x, y)) := by
    intro x hx
    refine lintegral_mono_ae ?_
    have hsp : (Submodule.span ℝ {x}) ≠ ⊤ := by
      intro h
      have := finrank_span_singleton (K := ℝ) hx
      rw [h, finrank_top, fr] at this; norm_num at this
    have h0 := Measure.addHaar_submodule (volume : Measure E3) _ hsp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy
    have := path_pt hu r hx hy
    have hg : 0 ≤ Ga x * Ga y := (mul_pos (Ga_pos x) (Ga_pos y)).le
    rw [ENNReal.ofReal_mul hg]
    refine (mul_le_mul_right this _).trans (le_of_eq ?_)
    rw [mul_left_comm]; congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun θ => ?_
    simp only [hF]
    rw [hGR, ← ENNReal.ofReal_mul hg]
  calc _ ≤ ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), F (R θ (x, y)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_ne volume (0:E3)] with x hx using step x hx
    _ = ENNReal.ofReal (π/2) * ∫⁻ z : E3 × E3, (∫⁻ θ in Ioc 0 (π/2), F (R θ z)) ∂(volume.prod volume) := by
        have hm2 : Measurable (fun z : E3 × E3 => ∫⁻ θ in Ioc 0 (π/2), F (R θ z)) :=
          (hFm.comp hRm).lintegral_prod_right'
        rw [lintegral_prod _ hm2.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (π/2) * ∫⁻ θ in Ioc 0 (π/2), ∫⁻ z : E3 × E3, F (R θ z) ∂(volume.prod volume) := by
        congr 1
        exact lintegral_lintegral_swap (hFm.comp hRm).aemeasurable
    _ = ENNReal.ofReal (π/2) * ∫⁻ _θ in Ioc 0 (π/2), (ENNReal.ofReal kk * sg univ * (ENNReal.ofReal kk * ∫⁻ ω : S2, ENNReal.ofReal (r ^ 2 * Dp u r ω) ∂sg)) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
        have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])).ne'
        rw [(mp_rot hs).lintegral_comp hFm, inner_int hu r]
    _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, volume_Ioc, sub_zero]; ring
end
end HeFour
end

section
open MeasureTheory Set Metric Real
open scoped RealInnerProductSpace ENNReal
namespace HeFour

lemma ci {f : S2 → ℝ} (h : Continuous f) : Integrable f sg :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
noncomputable def s4 : ℝ := sg.real univ
lemma s4_pos : 0 < s4 := by
  unfold s4
  rw [Measure.toSphere_real_apply_univ]
  have : 0 < (volume : Measure E3).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have h2 : (0:ℝ) < Module.finrank ℝ E3 := by rw [fr]; norm_num
  positivity

lemma quad_int {f : S2 → ℝ} (cf : Continuous f) (A B C : ℝ) :
    ∫ η, (A * f η ^ 2 + B * f η + C) ∂sg = A * (∫ η, f η ^ 2 ∂sg) + B * (∫ η, f η ∂sg) + C * s4 := by
  have i1 : Integrable (fun η => A * f η ^ 2) sg := ci (by fun_prop)
  have i2 : Integrable (fun η => B * f η) sg := ci (by fun_prop)
  have i3 : Integrable (fun η => A * f η ^ 2 + B * f η) sg := ci (by fun_prop)
  rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const]
  simp only [s4, smul_eq_mul]; ring

section
variable {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (r : ℝ)
include hu

lemma cont_Tq_S2 (α : Fin 3) : Continuous (fun ω : S2 => Tq u r ω (bv α)) := by
  have h1 : Continuous (fun ω : S2 => ((r • (ω:E3), bv α - ⟪(ω:E3), bv α⟫ • (ω:E3)) : E3 × E3)) := by fun_prop
  have := (cont_fd hu).comp h1
  refine this.congr fun ω => ?_
  simp only [Function.comp, Tq, un_S2]
lemma cont_Dp_S2 : Continuous (fun ω : S2 => Dp u r ω) := by
  unfold Dp; exact continuous_finsetSum _ fun α _ => (cont_Tq_S2 hu r α).pow 2

lemma cont_uS (r : ℝ) : Continuous (fun ω : S2 => u (r • (ω:E3))) := hu.continuous.comp (by fun_prop)

/-- **Poincaré inequality on the sphere of radius `r`**, with the constant `π²/8` -/
lemma sphere_poincare : ∫ ω : S2, (u (r • (ω:E3)) - (∫ η : S2, u (r • (η:E3)) ∂sg) / s4) ^ 2 ∂sg ≤
    π ^ 2 / 8 * ∫ ω : S2, r ^ 2 * Dp u r ω ∂sg := by
  set f : S2 → ℝ := fun ω => u (r • (ω:E3)) with hf
  have cf : Continuous f := cont_uS hu r
  set m := ∫ η : S2, f η ∂sg
  have hs := s4_pos
  have hk := kk_pos
  have g := gauss_sph hu r
  -- the left side in terms of the sphere
  have hum : Measurable u := hu.continuous.measurable
  have hfix : ∀ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) =
      ENNReal.ofReal (Ga x) * (ENNReal.ofReal kk * ∫⁻ η : S2, ENNReal.ofReal ((u (r • un x) - f η) ^ 2) ∂sg) := by
    intro x
    have hH : Measurable (fun y : E3 => ENNReal.ofReal ((u (r • un x) - u (r • y)) ^ 2)) := by fun_prop
    rw [← gpol hH, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [mul_assoc, ENNReal.ofReal_mul (Ga_pos x).le, ENNReal.ofReal_mul (Ga_pos y).le]
  have hin : ∀ a : ℝ, ∫⁻ η : S2, ENNReal.ofReal ((a - f η) ^ 2) ∂sg = ENNReal.ofReal (a ^ 2 * s4 - 2 * a * m + ∫ η, f η ^ 2 ∂sg) := by
    intro a
    rw [← ofReal_integral_eq_lintegral_ofReal (ci (by fun_prop)) (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    have : ∀ η, (a - f η) ^ 2 = 1 * f η ^ 2 + (-2 * a) * f η + a ^ 2 := fun η => by ring
    simp_rw [this]
    rw [quad_int cf]; ring
  set Q := ∫ η, f η ^ 2 ∂sg
  have hLHS : ∫⁻ x : E3, ∫⁻ y : E3, ENNReal.ofReal (Ga x * Ga y * (u (r • un x) - u (r • un y)) ^ 2) =
      ENNReal.ofReal kk * (ENNReal.ofReal kk * ENNReal.ofReal (2 * s4 * Q - 2 * m ^ 2)) := by
    simp_rw [hfix, hin]
    have hH : Measurable (fun y : E3 => ENNReal.ofReal kk * ENNReal.ofReal (u (r • y) ^ 2 * s4 - 2 * u (r • y) * m + Q)) := by fun_prop
    rw [gpol hH, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 2
    have hnn : ∀ ω : S2, 0 ≤ u (r • (ω:E3)) ^ 2 * s4 - 2 * u (r • (ω:E3)) * m + Q := by
      intro ω
      have h1 : 0 ≤ ∫ η, (f ω - f η) ^ 2 ∂sg := integral_nonneg fun _ => sq_nonneg _
      have h2 : ∫ η, (f ω - f η) ^ 2 ∂sg = f ω ^ 2 * s4 - 2 * f ω * m + Q := by
        have : ∀ η, (f ω - f η) ^ 2 = 1 * f η ^ 2 + (-2 * f ω) * f η + f ω ^ 2 := fun η => by ring
        simp_rw [this]
        rw [quad_int cf]; ring
      rw [h2] at h1; exact h1
    have cc : Continuous (fun ω : S2 => f ω ^ 2 * s4 - 2 * f ω * m + Q) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal (ci cc) (Filter.Eventually.of_forall hnn)]
    congr 1
    show ∫ ω, (f ω ^ 2 * s4 - 2 * f ω * m + Q) ∂sg = _
    have : ∀ ω, f ω ^ 2 * s4 - 2 * f ω * m + Q = s4 * f ω ^ 2 + (-2 * m) * f ω + Q := fun ω => by ring
    simp_rw [this]
    rw [quad_int cf]
    show s4 * Q + -2 * m * m + Q * s4 = _
    ring
  set D := ∫ ω : S2, r ^ 2 * Dp u r ω ∂sg
  have cD : Continuous (fun ω : S2 => r ^ 2 * Dp u r ω) := continuous_const.mul (cont_Dp_S2 hu r)
  have hDn : ∀ ω : S2, 0 ≤ r ^ 2 * Dp u r ω := fun ω =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD0 : 0 ≤ D := integral_nonneg hDn
  have hsg : sg univ = ENNReal.ofReal s4 := by
    unfold s4; rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hLHS, ← ofReal_integral_eq_lintegral_ofReal (ci cD) (Filter.Eventually.of_forall hDn), hsg,
    ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at g
  have g2 : 2 * s4 * Q - 2 * m ^ 2 ≤ π ^ 2 / 4 * s4 * D := by
    have : 0 ≤ (kk * kk) * (π ^ 2 / 4 * s4 * D - (2 * s4 * Q - 2 * m ^ 2)) := by linarith
    have := nonneg_of_mul_nonneg_right this (by positivity)
    linarith
  have e : ∫ ω : S2, (f ω - m / s4) ^ 2 ∂sg = Q - m ^ 2 / s4 := by
    have : ∀ η, (f η - m / s4) ^ 2 = 1 * f η ^ 2 + (-2 * (m / s4)) * f η + (m / s4) ^ 2 := fun η => by ring
    simp_rw [this]
    rw [quad_int cf]
    show 1 * Q + -2 * (m / s4) * m + (m / s4) ^ 2 * s4 = _
    field_simp; ring
  rw [e]
  have : Q - m ^ 2 / s4 = (2 * s4 * Q - 2 * m ^ 2) / (2 * s4) := by field_simp
  rw [this, div_le_iff₀ (by positivity)]
  linarith

omit hu in
/-- the tangential part of the gradient -/
lemma Dp_eq (ω : S2) : Dp u r ω = ∑ α, (fderiv ℝ u (r • (ω:E3)) (bv α)) ^ 2 - (fderiv ℝ u (r • (ω:E3)) ω) ^ 2 := by
  set B := fderiv ℝ u (r • (ω:E3))
  have hin : ∀ α, ⟪(ω:E3), bv α⟫ = (ω:E3) α := fun α => by rw [EuclideanSpace.inner_single_right]; simp
  have h1 : ∀ α, Tq u r ω (bv α) = B (bv α) - (ω:E3) α * B ω := by
    intro α; simp only [Tq, un_S2, hin, map_sub, map_smul, smul_eq_mul]; rfl
  have h2 : ∑ α, (ω:E3) α * B (bv α) = B ω := by
    have : (ω:E3) = ∑ α, (ω:E3) α • bv α := by
      ext β; simp [bv, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [this, map_sum]
    simp
  have h3 : ∑ α, ((ω:E3) α) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (ω:E3)
    rw [S2_norm] at this
    simpa using this.symm
  unfold Dp
  simp_rw [h1]
  have : ∀ α, (B (bv α) - (ω:E3) α * B ω) ^ 2 = B (bv α) ^ 2 - 2 * B ω * ((ω:E3) α * B (bv α)) + B ω ^ 2 * ((ω:E3) α) ^ 2 := fun α => by ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, h3]; ring
end
end HeFour
end

section
open MeasureTheory Set
namespace HeFour
/-! one-variable certificates -/
def angL : List Int := [7788445287802241442795744493830144000000000000, 1005196219956976786210825773734952960000000000, -30524772923375718342160313844813004800000000, -1124174478676369655902705415815692288000000, 19164865975317732338784389062155304960000, 1031182172086170367110026469583093760000, 11558464628503616549241877413494784000, -17954054674964464881087247548416000, -1273880972280532508986779998617600, -6065229005807649705031001702400, 68164946197173927512794726400, 918402787711877555620413440, 3322117952335371797790720, -7664938848140058951680, -72274724233616031744, -3040126241341440, 701926696050688, 1000869166080, 42075075]
def radL : List Int := [1289995231434235956880381702416740909056000000000000, -82226066259839646438060484744330608640000000000000, 16183633725085351065609276818249112554716528640000, 1204774916559675828610459574010868070120161280000, 36487584542359329021441169218581923228549120000, 663690817451939766011769533882362719371264000, 8647053456425576315715693050827208749219840, 93460193139989541017671153414325707735040, 926277335818937790914174349953990656000, 8252946165825758734557546948996366336, 59730516925978369698548824198348800, 319840413910619806680144016310272, 1195436518998589053455963258880, 3182919261905619692342476800, 7620411454303143788544000, 20362837303361226240000, 41542375508474400000, 37125678740062500]
noncomputable def angP (r : ℝ) : ℝ := (24000000000000) + (198240000000000)*r^1 + (-385276800000000)*r^2 + (-908100912000000)*r^3 + (990800348560000)*r^4 + (3411895603040000)*r^5 + (2447600090004000)*r^6 + (-243322813544000)*r^7 + (-1104915614107600)*r^8 + (-336687844593600)*r^9 + (242170536769400)*r^10 + (208820617379360)*r^11 + (48343178821020)*r^12 + (-7138530582320)*r^13 + (-4307909264184)*r^14 + (-11597161260)*r^15 + (171368822278)*r^16 + (15638580720)*r^17 + (42075075)*r^18
noncomputable def radP (r : ℝ) : ℝ := (254406701500000000000) + (-1037838865000000000000)*r^1 + (13073035212939392360000)*r^2 + (62285403341772216080000)*r^3 + (120727290129316694980000)*r^4 + (140541997292983092696500)*r^5 + (117189426788186249900560)*r^6 + (81063795554633198881040)*r^7 + (51418721270731648271500)*r^8 + (29320354733733320296656)*r^9 + (13581147169583884919700)*r^10 + (4654290589833105429427)*r^11 + (1113337016663131353870)*r^12 + (189716771954632979175)*r^13 + (29069562737667632250)*r^14 + (4971395826015924375)*r^15 + (649099617319912500)*r^16 + (37125678740062500)*r^17
lemma angP_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ angP r := by
  have h : 0 ≤ pev angL (64 * r) := by
    rcases le_total (64 * r) ((640 : Nat) : ℝ) with h | h
    · exact pnn_sound 16 0 640 angL (by decide +kernel) _ (by push_cast; positivity) h
    · exact pinf_sound 640 angL (by decide +kernel) (by push_cast at h ⊢; exact h)
  have e : pev angL (64 * r) = 64 ^ 18 * angP r := by simp only [angL, angP, pev_cons, pev_nil]; push_cast; ring
  rw [e] at h; exact nonneg_of_mul_nonneg_right h (by positivity)
lemma radP_nn {r : ℝ} (hr : 0 ≤ r) : 0 ≤ radP r := by
  have h : 0 ≤ pev radL (64 * r) := by
    rcases le_total (64 * r) ((640 : Nat) : ℝ) with h | h
    · exact pnn_sound 16 0 640 radL (by decide +kernel) _ (by push_cast; positivity) h
    · exact pinf_sound 640 radL (by decide +kernel) (by push_cast at h ⊢; exact h)
  have e : pev radL (64 * r) = 64 ^ 17 * radP r := by simp only [radL, radP, pev_cons, pev_nil]; push_cast; ring
  rw [e] at h; exact nonneg_of_mul_nonneg_right h (by positivity)

/-- a lower bound for an integral by a function with a smaller derivative, off one point -/
lemma mono_int {g b : ℝ → ℝ} {L t : ℝ} (h0 : 0 ≤ t) (hL : t ≤ L) (hg : Continuous g) (hb : ContinuousOn b (Icc 0 L))
    (h : ∀ r ∈ Ioo 0 L, r ≠ t → ∃ b', HasDerivAt b b' r ∧ b' ≤ g r) : b L - b 0 ≤ ∫ r in (0:ℝ)..L, g r := by
  set Ψ : ℝ → ℝ := fun r => (∫ s in (0:ℝ)..r, g s) - b r with hΨ
  have hG : ∀ r, HasDerivAt (fun r => ∫ s in (0:ℝ)..r, g s) (g r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : ContinuousOn Ψ (Icc 0 L) :=
    (continuous_iff_continuousAt.2 fun r => (hG r).continuousAt).continuousOn.sub hb
  have key : ∀ a c, 0 ≤ a → a ≤ c → c ≤ L → (∀ r ∈ Ioo a c, r ≠ t) → Ψ a ≤ Ψ c := by
    intro a c ha hac hcL hne
    have hm : MonotoneOn Ψ (Icc a c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a c) (hc.mono (Icc_subset_Icc ha hcL)) ?_ ?_
      · rw [interior_Icc]; intro r hr
        obtain ⟨b', h1, h2⟩ := h r ⟨ha.trans_lt hr.1, hr.2.trans_le hcL⟩ (hne r hr)
        exact ((hG r).sub h1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro r hr
        obtain ⟨b', h1, h2⟩ := h r ⟨ha.trans_lt hr.1, hr.2.trans_le hcL⟩ (hne r hr)
        have h3 : HasDerivAt Ψ (g r - b') r := (hG r).sub h1
        rw [h3.deriv]; linarith
    exact hm (left_mem_Icc.2 hac) (right_mem_Icc.2 hac) hac
  have k1 := key 0 t le_rfl h0 hL (fun r hr => hr.2.ne)
  have k2 := key t L h0 hL le_rfl (fun r hr => hr.1.ne')
  have := k1.trans k2
  simp only [hΨ, intervalIntegral.integral_same] at this
  linarith

/-- `r² Q₁(r)` -/
noncomputable def rq (r : ℝ) : ℝ := r ^ 2 * qR r + 4.02 * r
lemma cont_rq_aux : ContinuousOn rq (Ici 0) := by
  unfold rq qR Nq Dq
  refine (((continuous_pow 2).continuousOn).mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_)).add (by fun_prop)
  have hr : (0:ℝ) ≤ r := hr
  positivity
/-- a version of `rq` that is continuous on the whole line -/
noncomputable def rqa (r : ℝ) : ℝ := rq |r|
lemma rqa_eq {r : ℝ} (h : 0 ≤ r) : rqa r = rq r := by unfold rqa; rw [abs_of_nonneg h]
lemma cont_rqa : Continuous rqa := cont_rq_aux.comp_continuous continuous_abs fun r => abs_nonneg r
noncomputable def P1 (r : ℝ) : ℝ := 35*r^4 + 468*r^3 + 1090*r^2 + 2740*r + 2000
noncomputable def P1' (r : ℝ) : ℝ := 140*r^3 + 1404*r^2 + 2180*r + 2740
noncomputable def P1'' (r : ℝ) : ℝ := 420*r^2 + 2808*r + 2180
lemma P1_pos {r : ℝ} (h : 0 ≤ r) : 0 < P1 r := by unfold P1; positivity
lemma dP1 (r : ℝ) : HasDerivAt P1 (P1' r) r := by
  unfold P1 P1'
  have := ((((hasDerivAt_pow 4 r).const_mul 35).add ((hasDerivAt_pow 3 r).const_mul 468)).add ((hasDerivAt_pow 2 r).const_mul 1090)).add ((hasDerivAt_id r).const_mul 2740) |>.add_const 2000
  exact this.congr_deriv (by norm_num; try ring)
lemma dP1' (r : ℝ) : HasDerivAt P1' (P1'' r) r := by
  unfold P1' P1''
  have := (((hasDerivAt_pow 3 r).const_mul 140).add ((hasDerivAt_pow 2 r).const_mul 1404)).add ((hasDerivAt_id r).const_mul 2180) |>.add_const 2740
  exact this.congr_deriv (by norm_num; try ring)

set_option maxHeartbeats 1600000 in
lemma ang_id {r : ℝ} (h : 0 ≤ r) :
    (2*r)*(r*(r*P1' r/P1 r - 1/2)) + (r^2+2)*(r*P1' r/P1 r - 1/2) + (r^2+2)*(r*P1' r/P1 r + r^2*P1'' r/P1 r - r^2*(P1' r)^2/(P1 r)^2)
      - (r^2+2)*(r*P1' r/P1 r - 1/2)^2 + 0.81*(r^2+2) - 2*(rq r + 3/2*r^2) = 2 * (angP r / (100 * (P1 r)^2 * (Dq r)^2)) := by
  have h1 := P1_pos h
  have h2 := Dq_pos h
  unfold rq qR
  have e1 : P1 r ≠ 0 := h1.ne'
  have e2 : Dq r ≠ 0 := h2.ne'
  field_simp
  unfold P1 P1' P1'' Dq Nq angP
  ring

/-- the nonradial channel -/
lemma ang_channel {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0) :
    0 ≤ ∫ r in (0:ℝ)..L, ((r^2+2)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+2)/2 * f r ^ 2 - (rqa r + 3/2 * r^2) * f r ^ 2) := by
  have hrq := cont_rqa
  have cf : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  set b : ℝ → ℝ := fun r => -(1/2) * (((r^2+2) * (r * (r * P1' r / P1 r - 1/2))) * f r ^ 2) with hb
  have hd : ∀ r, 0 ≤ r → HasDerivAt b (-(1/2) * (((2*r) * (r * (r * P1' r / P1 r - 1/2)) + (r^2+2) * (1 * (r * P1' r / P1 r - 1/2) +
      r * (((1 * P1' r + r * P1'' r) * P1 r - r * P1' r * P1' r) / P1 r ^ 2))) * f r ^ 2 +
      ((r^2+2) * (r * (r * P1' r / P1 r - 1/2))) * (2 * f r * f' r))) r := by
    intro r hr
    have h1 := P1_pos hr
    have d1 : HasDerivAt (fun r : ℝ => r^2+2) (2*r) r := by simpa using (hasDerivAt_pow 2 r).add_const 2
    have d2 := ((((hasDerivAt_id r).mul (dP1' r)).div (dP1 r) h1.ne').sub_const (1/2))
    have d3 := (d1.mul ((hasDerivAt_id r).mul d2)).mul ((hf r).pow 2)
    have d4 := d3.const_mul (-(1/2))
    refine d4.congr_deriv ?_
    simp
  have := mono_int (g := fun r => (r^2+2)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+2)/2 * f r ^ 2 - (rqa r + 3/2 * r^2) * f r ^ 2)
    (b := b) (L := L) (t := 0) le_rfl hL (by fun_prop)
    (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt) (fun r hr _ => ⟨_, hd r hr.1.le, by
      have hr0 := hr.1
      rw [rqa_eq hr0.le]
      have h1 := P1_pos hr0.le
      have h2 := Dq_pos hr0.le
      have id := ang_id hr0.le
      have pos : 0 ≤ angP r / (100 * (P1 r)^2 * (Dq r)^2) * f r ^ 2 := by have := angP_nn hr0.le; positivity
      have sq : 0 ≤ (r^2+2)/2 * (r * f' r + (r * P1' r / P1 r - 1/2) * f r)^2 := by positivity
      have e : ((1 * P1' r + r * P1'' r) * P1 r - r * P1' r * P1' r) / P1 r ^ 2 = P1' r / P1 r + r * P1'' r / P1 r - r * (P1' r)^2 / (P1 r)^2 := by
        field_simp
      rw [e]
      have id2 := congrArg (fun z => z * (f r ^ 2 / 2)) id
      have : (r^2+2)/2 * r^2 * f' r ^ 2 + 0.81 * (r^2+2)/2 * f r ^ 2 - (rq r + 3/2 * r^2) * f r ^ 2 -
        (-(1/2) * (((2*r) * (r * (r * P1' r / P1 r - 1/2)) + (r^2+2) * (1 * (r * P1' r / P1 r - 1/2) +
          r * (P1' r / P1 r + r * P1'' r / P1 r - r * (P1' r)^2 / (P1 r)^2))) * f r ^ 2 +
          ((r^2+2) * (r * (r * P1' r / P1 r - 1/2))) * (2 * f r * f' r))) =
        (r^2+2)/2 * (r * f' r + (r * P1' r / P1 r - 1/2) * f r)^2 + angP r / (100 * (P1 r)^2 * (Dq r)^2) * f r ^ 2 := by
        linear_combination id2
      linarith⟩)
  have e0 : b 0 = 0 := by simp [hb]
  have eL : b L = 0 := by simp [hb, h0]
  rw [e0, eL, sub_zero] at this
  exact this

/-! the radial channel -/
noncomputable def D1 (r : ℝ) : ℝ := 428*r^3 + 2520*r^2 + 4020*r + 2010
noncomputable def D2' (r : ℝ) : ℝ := 1284*r^2 + 5040*r + 4020
lemma dDq (r : ℝ) : HasDerivAt Dq (D1 r) r := by
  unfold Dq D1
  have := ((((hasDerivAt_pow 4 r).const_mul 107).add ((hasDerivAt_pow 3 r).const_mul 840)).add ((hasDerivAt_pow 2 r).const_mul 2010)).add ((hasDerivAt_id r).const_mul 2010) |>.add_const 1000
  exact this.congr_deriv (by norm_num; try ring)
lemma dD1 (r : ℝ) : HasDerivAt D1 (D2' r) r := by
  unfold D1 D2'
  have := (((hasDerivAt_pow 3 r).const_mul 428).add ((hasDerivAt_pow 2 r).const_mul 2520)).add ((hasDerivAt_id r).const_mul 4020) |>.add_const 2010
  exact this.congr_deriv (by norm_num; try ring)
noncomputable def P2 (r : ℝ) : ℝ := 1800750*r^4 + 12991125*r^3 + 32970875*r^2 + 57037171*r + 42875000
noncomputable def P2' (r : ℝ) : ℝ := 7203000*r^3 + 38973375*r^2 + 65941750*r + 57037171
noncomputable def P2'' (r : ℝ) : ℝ := 21609000*r^2 + 77946750*r + 65941750
lemma P2_pos {r : ℝ} (h : 0 ≤ r) : 0 < P2 r := by unfold P2; positivity
lemma dP2 (r : ℝ) : HasDerivAt P2 (P2' r) r := by
  unfold P2 P2'
  have := ((((hasDerivAt_pow 4 r).const_mul 1800750).add ((hasDerivAt_pow 3 r).const_mul 12991125)).add ((hasDerivAt_pow 2 r).const_mul 32970875)).add ((hasDerivAt_id r).const_mul 57037171) |>.add_const 42875000
  exact this.congr_deriv (by norm_num; try ring)
lemma dP2' (r : ℝ) : HasDerivAt P2' (P2'' r) r := by
  unfold P2' P2''
  have := (((hasDerivAt_pow 3 r).const_mul 7203000).add ((hasDerivAt_pow 2 r).const_mul 38973375)).add ((hasDerivAt_id r).const_mul 65941750) |>.add_const 57037171
  exact this.congr_deriv (by norm_num; try ring)

set_option maxHeartbeats 1600000 in
/-- the equation of the trial function `1/Dq` -/
lemma gs_id {r : ℝ} (h : 0 ≤ r) :
    2 * rq r = (4*r^3 + 4*r) * (D1 r / Dq r) + (r^4+2*r^2) * (D2' r / Dq r - (D1 r)^2 / (Dq r)^2) - (r^4+2*r^2) * (D1 r / Dq r)^2 := by
  have h2 := Dq_pos h
  unfold rq qR
  have e2 : Dq r ≠ 0 := h2.ne'
  field_simp
  unfold D1 D2' Dq Nq
  ring

set_option maxHeartbeats 6400000 in
lemma rad_id {r : ℝ} (h : 0 ≤ r) (ht : r - 7/5 ≠ 0) :
    (r^4+2*r^2)/2/(Dq r)^2 * (1/(r-7/5) + D1 r/Dq r - P2' r/P2 r)^2
     + (((4*r^3+4*r)/2/(Dq r)^2 - (r^4+2*r^2) * D1 r/(Dq r)^3) * (1/(r-7/5) + D1 r/Dq r - P2' r/P2 r)
     + (r^4+2*r^2)/2/(Dq r)^2 * (-1/(r-7/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (P2'' r/P2 r - (P2' r)^2/(P2 r)^2)))
     + 3/2*r^2/(Dq r)^2 = -(r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) := by
  have h2 := Dq_pos h
  have h1 := P2_pos h
  have e2 : Dq r ≠ 0 := h2.ne'
  have e1 : P2 r ≠ 0 := h1.ne'
  set s := r - 7/5 with hs
  have key : ∀ (D E F P Q R a j : ℝ), D ≠ 0 → P ≠ 0 →
      2*D^4*P^2*s^2*(a/2/D^2*(1/s + E/D - Q/P)^2 + ((j/2/D^2 - a*E/D^3)*(1/s + E/D - Q/P)
        + a/2/D^2*(-1/s^2 + (F/D - E^2/D^2) - (R/P - Q^2/P^2))) + 3/2*r^2/D^2) =
      a*(s*E*P + D*P - s*D*Q)^2 + (j*D - 2*a*E)*(s*D*P^2 + s^2*E*P^2 - s^2*D*Q*P)
        + a*(-D^2*P^2 + s^2*(F*D-E^2)*P^2 - s^2*D^2*(R*P-Q^2)) + 3*r^2*s^2*D^2*P^2 := by
    intro D E F P Q R a j hD hP
    field_simp
    ring
  have k := key (Dq r) (D1 r) (D2' r) (P2 r) (P2' r) (P2'' r) (r^4+2*r^2) (4*r^3+4*r) e2 e1
  have k2 : (r^4+2*r^2)*(s*D1 r*P2 r + Dq r*P2 r - s*Dq r*P2' r)^2
      + ((4*r^3+4*r)*Dq r - 2*(r^4+2*r^2)*D1 r)*(s*Dq r*(P2 r)^2 + s^2*D1 r*(P2 r)^2 - s^2*Dq r*P2' r*P2 r)
      + (r^4+2*r^2)*(-(Dq r)^2*(P2 r)^2 + s^2*(D2' r*Dq r-(D1 r)^2)*(P2 r)^2 - s^2*(Dq r)^2*(P2'' r*P2 r-(P2' r)^2))
      + 3*r^2*s^2*(Dq r)^2*(P2 r)^2 = -(s^2 * (r * radP r)) := by
    rw [hs]; unfold P2 P2' P2'' D1 D2' Dq radP; ring
  rw [k2] at k
  have hp : 2*(Dq r)^4*(P2 r)^2*s^2 ≠ 0 := by positivity
  have e : -(r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) = -(s^2 * (r * radP r)) / (2*(Dq r)^4*(P2 r)^2*s^2) := by
    field_simp
  rw [e, eq_div_iff hp, mul_comm]
  exact k
end HeFour
end

section
open MeasureTheory Set
namespace HeFour

lemma k_pos {L : ℝ} (hL : 10 ≤ L) : 0 ≤ 1/(L-7/5) + D1 L/Dq L - P2' L/P2 L := by
  obtain ⟨s, rfl⟩ : ∃ s, L = 10 + s := ⟨L - 10, by ring⟩
  have hs : 0 ≤ s := by linarith
  have h1 := Dq_pos (r := 10 + s) (by linarith)
  have h2 := P2_pos (r := 10 + s) (by linarith)
  have h3 : 0 < 10 + s - 7/5 := by linarith
  have e : 1/(10+s-7/5) + D1 (10+s)/Dq (10+s) - P2' (10+s)/P2 (10+s) =
      (Dq (10+s) * P2 (10+s) + (10+s-7/5) * (D1 (10+s) * P2 (10+s) - P2' (10+s) * Dq (10+s))) /
        ((10+s-7/5) * Dq (10+s) * P2 (10+s)) := by
    have n1 := h1.ne'
    have n2 := h2.ne'
    have n3 := h3.ne'
    rw [eq_div_iff (by positivity), sub_mul, add_mul]
    have a1 : 1/(10+s-7/5) * ((10+s-7/5) * Dq (10+s) * P2 (10+s)) = Dq (10+s) * P2 (10+s) := by
      rw [one_div, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ n3, one_mul]
    have a2 : D1 (10+s)/Dq (10+s) * ((10+s-7/5) * Dq (10+s) * P2 (10+s)) = (10+s-7/5) * D1 (10+s) * P2 (10+s) := by
      field_simp
    have a3 : P2' (10+s)/P2 (10+s) * ((10+s-7/5) * Dq (10+s) * P2 (10+s)) = (10+s-7/5) * P2' (10+s) * Dq (10+s) := by
      field_simp
    rw [a1, a2, a3]; ring
  rw [e]
  refine div_nonneg ?_ (by positivity)
  have : Dq (10+s) * P2 (10+s) + (10+s-7/5) * (D1 (10+s) * P2 (10+s) - P2' (10+s) * Dq (10+s)) = (192680250)*s^8 + (18194520750)*s^7 + (752160052350)*s^6 + (17784024077038)*s^5 + (1315409790619613/5)*s^4 + (2493653155721632)*s^3 + (14790275077432166)*s^2 + (50185013011394120)*s^1 + (74575736783720000)*s^0 := by
    unfold Dq P2 D1 P2'; ring
  rw [this]; positivity

lemma dslope_cont {W : ℝ → ℝ} {W' : ℝ → ℝ} (h : ∀ r, HasDerivAt W (W' r) r) (t : ℝ) : Continuous (dslope W t) := by
  refine continuous_iff_continuousAt.2 fun r => ?_
  by_cases hr : r = t
  · rw [hr]; exact continuousAt_dslope_same.2 (h _).differentiableAt
  · exact (continuousAt_dslope_of_ne hr).2 (h r).continuousAt

noncomputable def kf (r : ℝ) : ℝ := 1/(r-7/5) + D1 r/Dq r - P2' r/P2 r
noncomputable def Jf (r : ℝ) : ℝ := (r^4+2*r^2)/2/(Dq r)^2
noncomputable def kf' (r : ℝ) : ℝ := -1/(r-7/5)^2 + (D2' r/Dq r - (D1 r)^2/(Dq r)^2) - (P2'' r/P2 r - (P2' r)^2/(P2 r)^2)
noncomputable def Jf' (r : ℝ) : ℝ := (4*r^3+4*r)/2/(Dq r)^2 - (r^4+2*r^2) * D1 r/(Dq r)^3

lemma dkf {r : ℝ} (h : 0 ≤ r) (ht : r - 7/5 ≠ 0) : HasDerivAt kf (kf' r) r := by
  have e1 := (P2_pos h).ne'
  have e2 := (Dq_pos h).ne'
  have dq : HasDerivAt (fun r => D1 r/Dq r) (D2' r/Dq r - (D1 r)^2/(Dq r)^2) r :=
    ((dD1 r).div (dDq r) e2).congr_deriv (by field_simp)
  have dp : HasDerivAt (fun r => P2' r/P2 r) (P2'' r/P2 r - (P2' r)^2/(P2 r)^2) r :=
    ((dP2' r).div (dP2 r) e1).congr_deriv (by field_simp)
  have di : HasDerivAt (fun r : ℝ => 1/(r-7/5)) (-1/(r-7/5)^2) r := by
    have h2 := ((hasDerivAt_id r).sub_const (7/5)).inv ht
    have e : (fun r : ℝ => 1/(r-7/5)) = (fun x : ℝ => id x - 7/5)⁻¹ := by funext x; simp
    rw [e]; exact h2
  exact (di.add dq).sub dp
lemma dA (r : ℝ) : HasDerivAt (fun r : ℝ => (r^4+2*r^2)/2) ((4*r^3+4*r)/2) r :=
  (((hasDerivAt_pow 4 r).add ((hasDerivAt_pow 2 r).const_mul 2)).div_const 2).congr_deriv (by norm_num; ring)
lemma dJf {r : ℝ} (h : 0 ≤ r) : HasDerivAt Jf (Jf' r) r := by
  have e2 := (Dq_pos h).ne'
  refine ((dA r).div ((dDq r).pow 2) (pow_ne_zero 2 e2)).congr_deriv ?_
  unfold Jf'; norm_num; field_simp

/-- pointwise algebra behind the radial channel -/
lemma rad_alg {f f' w J' k k' J A D E F r q R c : ℝ} (hD : D ≠ 0) (hw : w = f * D - c) (hJ : J = A / D^2)
    (g1 : 2 * q = (4*r^3+4*r) * (E/D) + 2 * A * (F/D - E^2/D^2) - 2 * A * (E/D)^2)
    (g2 : J * k^2 + (J' * k + J * k') + 3/2*r^2/D^2 = -R) :
    A * f'^2 - q * f^2 - 3/2 * r^2 * (f - c * D⁻¹)^2 -
      ((J' * k + J * k') * w^2 + J * k * (2 * w * (f' * D + f * E))
        - (((4*r^3+4*r)/2 * (E/D) + A * (F/D - E^2/D^2)) * f^2 + A * (E/D) * (2 * f * f'))) =
    J * (f' * D + f * E - k * w)^2 + R * w^2 := by
  have e3 : (f - c * D⁻¹)^2 = w^2 / D^2 := by rw [hw]; field_simp
  have e4 : J * (f' * D + f * E)^2 = A * (f' + f * (E/D))^2 := by rw [hJ]; field_simp
  rw [e3]
  linear_combination (-(f^2/2)) * g1 - w^2 * g2 - e4

/-- the radial channel -/
lemma rad_channel {f f' : ℝ → ℝ} {L : ℝ} (hL : 10 ≤ L) (hf : ∀ r, HasDerivAt f (f' r) r) (hf' : Continuous f') (h0 : f L = 0) :
    0 ≤ ∫ r in (0:ℝ)..L, ((r^4+2*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2
      - 3/2 * r^2 * (f r - f (7/5) * Dq (7/5) * (max (Dq r) 1)⁻¹) ^ 2) := by
  have hrq := cont_rqa
  have cf : Continuous f := continuous_iff_continuousAt.2 fun r => (hf r).continuousAt
  have cD : Continuous Dq := by unfold Dq; fun_prop
  have D1000 : ∀ r, 0 ≤ r → max (Dq r) 1 = Dq r := fun r hr => max_eq_left (by
    have : 0 ≤ 107*r^4 + 840*r^3 + 2010*r^2 + 2010*r := by positivity
    unfold Dq; linarith)
  have cM : Continuous (fun r => (max (Dq r) 1)⁻¹) :=
    (cD.max continuous_const).inv₀ fun r => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  set c := f (7/5) * Dq (7/5) with hc
  set W : ℝ → ℝ := fun r => f r * Dq r - c with hW
  have dW : ∀ r, HasDerivAt W (f' r * Dq r + f r * D1 r) r := fun r => ((hf r).mul (dDq r)).sub_const c
  have W0 : W (7/5) = 0 := by simp [hW, hc]
  set b : ℝ → ℝ := fun r => Jf r * kf r * W r ^ 2 - (r^4+2*r^2)/2 * (D1 r/Dq r) * f r ^ 2 with hb
  have hcon : ContinuousOn b (Icc 0 L) := by
    have cs := dslope_cont dW (7/5)
    have cW : Continuous W := continuous_iff_continuousAt.2 fun r => (dW r).continuousAt
    have eb : ∀ r, b r = Jf r * ((D1 r/Dq r - P2' r/P2 r) * W r ^ 2 + W r * dslope W (7/5) r)
        - (r^4+2*r^2)/2 * (D1 r/Dq r) * f r ^ 2 := by
      intro r
      by_cases h : r = 7/5
      · simp only [hb]; rw [h, W0]; simp
      · have e : dslope W (7/5) r = W r * (1/(r-7/5)) := by
          rw [dslope_of_ne _ h, slope_def_field, W0]; ring
        simp only [hb, kf]; rw [e]; ring
    rw [show b = _ from funext eb]
    have cP : Continuous P2 := by unfold P2; fun_prop
    have cP' : Continuous P2' := by unfold P2'; fun_prop
    have cD1 : Continuous D1 := by unfold D1; fun_prop
    have n1 : ∀ r ∈ Icc 0 L, Dq r ≠ 0 := fun r hr => (Dq_pos hr.1).ne'
    have n2 : ∀ r ∈ Icc 0 L, P2 r ≠ 0 := fun r hr => (P2_pos hr.1).ne'
    have q1 : ContinuousOn (fun r => D1 r/Dq r) (Icc 0 L) := cD1.continuousOn.div cD.continuousOn n1
    have q2 : ContinuousOn (fun r => P2' r/P2 r) (Icc 0 L) := cP'.continuousOn.div cP.continuousOn n2
    have q4 : Continuous (fun r : ℝ => (r^4+2*r^2)/2) := by fun_prop
    have q3 : ContinuousOn Jf (Icc 0 L) :=
      q4.continuousOn.div (cD.continuousOn.pow 2) fun r hr => pow_ne_zero 2 (n1 r hr)
    exact (q3.mul (((q1.sub q2).mul (cW.continuousOn.pow 2)).add (cW.continuousOn.mul cs.continuousOn))).sub
      ((q4.continuousOn.mul q1).mul (cf.continuousOn.pow 2))
  have := mono_int (g := fun r => (r^4+2*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2
      - 3/2 * r^2 * (f r - c * (max (Dq r) 1)⁻¹) ^ 2) (b := b) (L := L) (t := 7/5) (by norm_num) (by linarith)
    (by fun_prop) hcon (fun r hr hne => ?_)
  · have e0 : b 0 = 0 := by simp [hb, Jf]
    have eL : 0 ≤ b L := by
      have h1 : 0 ≤ kf L := k_pos hL
      have h2 := Dq_pos (r := L) (by linarith)
      have h3 : 0 ≤ Jf L := by unfold Jf; positivity
      have : 0 ≤ Jf L * kf L * W L ^ 2 := by positivity
      simp only [hb, h0]; simpa using this
    linarith
  · have hr0 := hr.1.le
    have ht : r - 7/5 ≠ 0 := sub_ne_zero.2 hne
    have h2 := Dq_pos hr0
    have e2 := h2.ne'
    have dq : HasDerivAt (fun r => D1 r/Dq r) (D2' r/Dq r - (D1 r)^2/(Dq r)^2) r :=
      ((dD1 r).div (dDq r) e2).congr_deriv (by field_simp)
    have db : HasDerivAt b ((Jf' r * kf r + Jf r * kf' r) * W r ^ 2 + Jf r * kf r * (2 * W r * (f' r * Dq r + f r * D1 r))
        - (((4*r^3+4*r)/2 * (D1 r/Dq r) + (r^4+2*r^2)/2 * (D2' r/Dq r - (D1 r)^2/(Dq r)^2)) * f r ^ 2
          + (r^4+2*r^2)/2 * (D1 r/Dq r) * (2 * f r * f' r))) r :=
      ((((dJf hr0).mul (dkf hr0 ht)).mul ((dW r).pow 2)).sub (((dA r).mul dq).mul ((hf r).pow 2))).congr_deriv (by simp)
    refine ⟨_, db, ?_⟩
    have g1 := gs_id hr0
    have g2 := rad_id hr0 ht
    rw [D1000 r hr0, rqa_eq hr0]
    have al := rad_alg (f := f r) (f' := f' r) (w := W r) (J' := Jf' r) (k := kf r) (k' := kf' r) (J := Jf r)
      (A := (r^4+2*r^2)/2) (D := Dq r) (E := D1 r) (F := D2' r) (r := r) (q := rq r)
      (R := r * radP r / (2 * (Dq r)^4 * (P2 r)^2)) (c := c) e2 rfl rfl (by rw [g1]; ring) (by unfold Jf kf Jf' kf'; exact g2)
    have hp := P2_pos hr0
    have p1 : 0 ≤ Jf r * (f' r * Dq r + f r * D1 r - kf r * W r)^2 := by unfold Jf; positivity
    have p2 : 0 ≤ r * radP r / (2 * (Dq r)^4 * (P2 r)^2) * W r ^ 2 := by have := radP_nn hr0; positivity
    linarith
end HeFour
end

section
open MeasureTheory Set Metric Real
open scoped RealInnerProductSpace ENNReal
namespace HeFour

lemma polar_i {F : E3 → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ ω : S2, (∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3))) ∂sg := by
  have mp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  set μ1 := Measure.comap (Subtype.val : ({(0:E3)}ᶜ : Set E3) → E3) volume
  have hms : MeasurableSet ({(0:E3)}ᶜ : Set E3) := (measurableSet_singleton _).compl
  have h0 : ∫ x, F x = ∫ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂μ1 := by
    rw [integral_subtype_comap hms]
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact Measure.ae_ne volume (0:E3)
  have i0 : Integrable (fun x : ({(0:E3)}ᶜ : Set E3) => F (x:E3)) μ1 :=
    (integrableOn_iff_comap_subtypeVal hms).1 hF.integrableOn
  set g : S2 × Ioi (0:ℝ) → ℝ := fun p => F ((p.2 : ℝ) • (p.1 : E3))
  have eg : (g ∘ homeomorphUnitSphereProd E3) = fun x : ({(0:E3)}ᶜ : Set E3) => F (x:E3) := by
    funext x
    have hx : (x : E3) ≠ 0 := x.2
    simp [g, smul_smul, norm_ne_zero_iff.2 hx]
  have me := (homeomorphUnitSphereProd E3).measurableEmbedding
  have i1 : Integrable g (sg.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp.integrable_comp_emb me, eg]; exact i0
  have h1 : ∫ x : ({(0:E3)}ᶜ : Set E3), F (x:E3) ∂μ1 = ∫ p, g p ∂(sg.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← mp.integral_comp me, ← eg]; rfl
  have hw : ∀ ω : S2, ∫ t, g (ω, t) ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)) = ∫ t in Ioi (0:ℝ), t ^ 2 * F (t • (ω : E3)) := by
    intro ω
    rw [fr, Measure.volumeIoiPow]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_subtype_comap measurableSet_Ioi (fun t : ℝ => t ^ 2 * F (t • (ω : E3)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have : (0:ℝ) ≤ (t:ℝ) ^ (3-1) := pow_nonneg (le_of_lt t.2) _
    simp only [g, smul_eq_mul, ENNReal.toReal_ofReal this]
  rw [h0, h1, integral_prod _ i1]
  exact integral_congr_ae (Filter.Eventually.of_forall hw)

lemma swap_c {H : S2 × ℝ → ℝ} (hH : Continuous H) {L : ℝ} (hL : 0 ≤ L) :
    ∫ ω : S2, (∫ t in (0:ℝ)..L, H (ω, t)) ∂sg = ∫ t in (0:ℝ)..L, (∫ ω : S2, H (ω, t) ∂sg) := by
  simp only [intervalIntegral.integral_of_le hL]
  refine integral_integral_swap (f := fun ω t => H (ω, t)) ?_
  have hK : IsCompact ((univ : Set S2) ×ˢ Icc (0:ℝ) L) := isCompact_univ.prod isCompact_Icc
  have h1 : IntegrableOn H (univ ×ˢ Icc (0:ℝ) L) (sg.prod volume) := hH.continuousOn.integrableOn_compact hK
  have h2 : IntegrableOn H (univ ×ˢ Ioc (0:ℝ) L) (sg.prod volume) := h1.mono_set (prod_mono le_rfl Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h2
  exact h2

noncomputable def M0 (r : ℝ) : ℝ := (max (Dq r) 1)⁻¹
lemma cont_M0 : Continuous M0 := by
  have : Continuous Dq := by unfold Dq; fun_prop
  exact (this.max continuous_const).inv₀ fun r => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

section
variable {v : E3 → ℝ} (hv : ContDiff ℝ 1 v)
include hv
lemma dV (ω : S2) (r : ℝ) : HasDerivAt (fun r : ℝ => v (r • (ω:E3))) (fderiv ℝ v (r • (ω:E3)) ω) r := by
  have h1 : HasDerivAt (fun r : ℝ => r • (ω:E3)) (ω:E3) r := by simpa using (hasDerivAt_id r).smul_const (ω:E3)
  exact comp_deriv hv h1
lemma cV : Continuous (fun p : S2 × ℝ => v (p.2 • (p.1:E3))) := hv.continuous.comp (by fun_prop)
lemma cV' : Continuous (fun p : S2 × ℝ => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) := by
  have h1 : Continuous (fun p : S2 × ℝ => ((p.2 • (p.1:E3), (p.1:E3)) : E3 × E3)) := by fun_prop
  exact (cont_fd hv).comp h1

/-- spherical average and its derivative -/
noncomputable def av (H : S2 × ℝ → ℝ) (r : ℝ) : ℝ := (∫ ω : S2, H (ω, r) ∂sg) / s4
omit hv in
lemma cont_av {H : S2 × ℝ → ℝ} (h : Continuous H) : Continuous (av H) := by
  unfold av
  refine Continuous.div_const ?_ _
  have := continuous_parametric_integral_of_continuous (μ := sg) (f := fun (r : ℝ) (ω : S2) => H (ω, r))
    (h.comp (by fun_prop : Continuous fun p : ℝ × S2 => (p.2, p.1))) (isCompact_univ)
  simpa using this
lemma d_av (r : ℝ) : HasDerivAt (av (fun p => v (p.2 • (p.1:E3)))) (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r) r := by
  unfold av
  refine HasDerivAt.div_const ?_ _
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_Icc (a := r - 1) (b := r + 1))).exists_bound_of_continuousOn (cV' hv).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) (s := Icc (r-1) (r+1))
    (F := fun r (ω : S2) => v (r • (ω:E3))) (F' := fun r (ω : S2) => fderiv ℝ v (r • (ω:E3)) (ω:E3))
    (Icc_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact Filter.Eventually.of_forall fun r => ((cV hv).comp (by fun_prop : Continuous fun ω : S2 => (ω, r))).aestronglyMeasurable
  · exact ci ((cV hv).comp (by fun_prop : Continuous fun ω : S2 => (ω, r)))
  · exact ((cV' hv).comp (by fun_prop : Continuous fun ω : S2 => (ω, r))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω t ht => hC (ω, t) ⟨mem_univ _, ht⟩
  · exact Filter.Eventually.of_forall fun ω t _ => dV hv ω t
end
end HeFour
end

section
open MeasureTheory Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal
namespace HeFour

lemma M0_nn (r : ℝ) : 0 ≤ M0 r := inv_nonneg.2 (le_trans zero_le_one (le_max_right _ _))
lemma M0_le {r : ℝ} (hr : 0 ≤ r) : M0 r ≤ ((1 + r)^2)⁻¹ := by
  unfold M0
  refine inv_anti₀ (by positivity) (le_trans ?_ (le_max_left _ _))
  have : 0 ≤ r^3 ∧ 0 ≤ r^4 := ⟨by positivity, by positivity⟩
  unfold Dq; nlinarith
lemma M0_pos (r : ℝ) : 0 < M0 r := inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
lemma int_M0 : Integrable (fun x : E3 => M0 ‖x‖ ^ 2) := by
  have h : Integrable (fun x : E3 => (1 + ‖x‖) ^ (-(4:ℝ))) := integrable_one_add_norm (by rw [fr]; norm_num)
  refine h.mono' ((cont_M0.comp continuous_norm).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 := M0_le (norm_nonneg x)
  have h0 := M0_nn ‖x‖
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity)]
  have : (1 + ‖x‖) ^ (4:ℝ) = ((1 + ‖x‖)^2)^2 := by rw [← pow_mul]; norm_cast
  rw [this, ← inv_pow]
  gcongr
noncomputable def NN : ℝ := ∫ x : E3, M0 ‖x‖ ^ 2
lemma int_M0r : IntegrableOn (fun t : ℝ => t^2 * M0 t ^ 2) (Ioi 0) := by
  refine (integrable_inv_one_add_sq.integrableOn (s := Ioi (0:ℝ))).mono' (((continuous_pow 2).mul (cont_M0.pow 2)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : (0:ℝ) < t := ht
  have h1 := M0_le ht.le
  have h0 := M0_nn t
  rw [Real.norm_of_nonneg (by positivity)]
  calc t^2 * M0 t ^ 2 ≤ t^2 * (((1+t)^2)⁻¹)^2 := by gcongr
    _ ≤ (1+t^2)⁻¹ := by
      rw [← one_div, ← one_div, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos ht 2, pow_pos ht 3, pow_pos ht 4]
lemma NN_eq : NN = s4 * ∫ t in Ioi (0:ℝ), t^2 * M0 t ^ 2 := by
  unfold NN
  rw [polar_i int_M0]
  have : ∀ ω : S2, ∫ t in Ioi (0:ℝ), t ^ 2 * M0 ‖t • (ω:E3)‖ ^ 2 = ∫ t in Ioi (0:ℝ), t^2 * M0 t ^ 2 := by
    intro ω
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0:ℝ) < t := ht
    simp only [norm_smul, S2_norm, mul_one, Real.norm_of_nonneg ht.le]
  simp_rw [this]
  rw [integral_const]; rfl
lemma NN_pos : 0 < NN := by
  unfold NN
  rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) int_M0]
  have : Function.support (fun x : E3 => M0 ‖x‖ ^ 2) = univ := by
    ext x; simp [(M0_pos ‖x‖).ne']
  rw [this]; simp

lemma int_inv {w : E3 → ℝ} (h : Continuous w) (hc : HasCompactSupport w) : Integrable (fun x => w x / ‖x‖) := by
  have h1 : LocallyIntegrable (fun x : E3 => ‖x‖⁻¹) volume :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by rw [fr]; norm_num) (by rw [fr]; norm_num)
      (Eventually.of_forall fun x => by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_one, one_mul, Real.norm_of_nonneg (by positivity)])
      (by fun_prop)
  have := h1.integrable_smul_left_of_hasCompactSupport h hc
  simpa [div_eq_mul_inv] using this

section
variable {v : E3 → ℝ} (hv : ContDiff ℝ 1 v)
include hv

/-- the radial integrand of the form -/
noncomputable def Gf (v : E3 → ℝ) (p : S2 × ℝ) : ℝ :=
  (p.2^4+2*p.2^2)/2 * (∑ α, (fderiv ℝ v (p.2 • (p.1:E3)) (bv α))^2) - (rqa p.2 + 3/2*p.2^2) * v (p.2 • (p.1:E3)) ^ 2
lemma cGf : Continuous (Gf v) := by
  have h1 := cV hv
  have h2 : ∀ α, Continuous (fun p : S2 × ℝ => fderiv ℝ v (p.2 • (p.1:E3)) (bv α)) := fun α =>
    (cont_fd hv).comp (by fun_prop : Continuous fun p : S2 × ℝ => ((p.2 • (p.1:E3), bv α) : E3 × E3))
  have h3 := cont_rqa
  unfold Gf; fun_prop

/-- splitting into the spherical average and the rest, at a fixed radius -/
lemma split_r (c r : ℝ) :
    s4 * ((r^4+2*r^2)/2 * (av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2 - rqa r * (av (fun p => v (p.2 • (p.1:E3))) r)^2
      - 3/2*r^2*(av (fun p => v (p.2 • (p.1:E3))) r - c * M0 r)^2)
    + ∫ ω : S2, ((r^2+2)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r)^2
        + 0.81*(r^2+2)/2*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2
        - (rqa r + 3/2*r^2)*(v (r • (ω:E3)) - av (fun p => v (p.2 • (p.1:E3))) r)^2) ∂sg ≤
    (∫ ω : S2, Gf v (ω, r) ∂sg) + s4 * (3/2 * (2*c*(r^2*M0 r*av (fun p => v (p.2 • (p.1:E3))) r) - c^2*(r^2*M0 r^2))) := by
  have hs := s4_pos
  set V : S2 → ℝ := fun ω => v (r • (ω:E3)) with hV
  set V' : S2 → ℝ := fun ω => fderiv ℝ v (r • (ω:E3)) (ω:E3) with hV'
  have cv : Continuous V := (cV hv).comp (by fun_prop : Continuous fun ω : S2 => (ω, r))
  have cv' : Continuous V' := (cV' hv).comp (by fun_prop : Continuous fun ω : S2 => (ω, r))
  set m := av (fun p => v (p.2 • (p.1:E3))) r with hm
  set m' := av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) r with hm'
  have em : ∫ ω, V ω ∂sg = s4 * m := by rw [hm]; unfold av; field_simp; rfl
  have em' : ∫ ω, V' ω ∂sg = s4 * m' := by rw [hm']; unfold av; field_simp; rfl
  have var : ∀ {f : S2 → ℝ} (_ : Continuous f) (n : ℝ), ∫ ω, f ω ∂sg = s4 * n →
      ∫ ω, (f ω - n)^2 ∂sg = (∫ ω, f ω ^2 ∂sg) - s4 * n^2 := by
    intro f cf n hn
    have : ∀ ω, (f ω - n)^2 = 1 * f ω ^2 + (-2*n) * f ω + n^2 := fun ω => by ring
    simp_rw [this]; rw [quad_int cf, hn]; ring
  have v1 := var cv m em
  have v2 := var cv' m' em'
  have sp := sphere_poincare hv r
  have cS : ∀ α, Continuous (fun ω : S2 => fderiv ℝ v (r • (ω:E3)) (bv α)) := fun α =>
    (cont_fd hv).comp (by fun_prop : Continuous fun ω : S2 => ((r • (ω:E3), bv α) : E3 × E3))
  set S : S2 → ℝ := fun ω => ∑ α, (fderiv ℝ v (r • (ω:E3)) (bv α))^2 with hS
  have cSS : Continuous S := continuous_finsetSum _ fun α _ => (cS α).pow 2
  have hD : ∫ ω : S2, r^2 * Dp v r ω ∂sg = r^2 * ((∫ ω, S ω ∂sg) - ∫ ω, V' ω ^2 ∂sg) := by
    rw [integral_const_mul, ← integral_sub (ci cSS) (ci (by fun_prop : Continuous fun ω => V' ω ^2))]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun ω => Dp_eq r ω)
  have hD0 : 0 ≤ ∫ ω : S2, r^2 * Dp v r ω ∂sg := integral_nonneg fun ω =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have em2 : (∫ η : S2, v (r • (η:E3)) ∂sg) / s4 = m := rfl
  rw [em2] at sp
  have hpi : 0.81 * (π^2/8) ≤ 1 := by
    have h1 := Real.pi_lt_d4
    have h2 := Real.pi_pos
    nlinarith
  have key : 0.81 * ∫ ω, (V ω - m)^2 ∂sg ≤ r^2 * ((∫ ω, S ω ∂sg) - ∫ ω, V' ω ^2 ∂sg) := by
    rw [← hD]
    calc 0.81 * ∫ ω, (V ω - m)^2 ∂sg ≤ 0.81 * (π^2/8 * ∫ ω : S2, r^2 * Dp v r ω ∂sg) := by gcongr
      _ = (0.81 * (π^2/8)) * ∫ ω : S2, r^2 * Dp v r ω ∂sg := by ring
      _ ≤ 1 * ∫ ω : S2, r^2 * Dp v r ω ∂sg := by gcongr
      _ = _ := one_mul _
  have i1 : ∫ ω : S2, ((r^2+2)/2*r^2*(V' ω - m')^2 + 0.81*(r^2+2)/2*(V ω - m)^2 - (rqa r + 3/2*r^2)*(V ω - m)^2) ∂sg =
      (r^2+2)/2*r^2 * ∫ ω, (V' ω - m')^2 ∂sg + (0.81*(r^2+2)/2 - (rqa r + 3/2*r^2)) * ∫ ω, (V ω - m)^2 ∂sg := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ci (by fun_prop)) (ci (by fun_prop))]
    congr 1; ext ω; ring
  have i2 : ∫ ω : S2, Gf v (ω, r) ∂sg = (r^4+2*r^2)/2 * (∫ ω, S ω ∂sg) - (rqa r + 3/2*r^2) * ∫ ω, V ω ^2 ∂sg := by
    unfold Gf
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (ci (by fun_prop)) (ci (by fun_prop))]
  have goal1 : ∫ ω : S2, ((r^2+2)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - m')^2
        + 0.81*(r^2+2)/2*(v (r • (ω:E3)) - m)^2 - (rqa r + 3/2*r^2)*(v (r • (ω:E3)) - m)^2) ∂sg = _ := i1
  rw [goal1, i2, v2]
  have k2 := mul_le_mul_of_nonneg_left key (show 0 ≤ (r^2+2)/2 by positivity)
  rw [v1] at k2 ⊢
  linarith

omit hv in
lemma cont_qn : Continuous (fun x : E3 => qR ‖x‖) := by
  unfold qR Nq Dq
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := norm_nonneg x
  positivity

/-- **the one-electron gap inequality** -/
theorem star (hc : HasCompactSupport v) :
    0 ≤ (∫ x : E3, ((‖x‖^2+2)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + 4.02/‖x‖ + 3/2) * v x ^2))
      + 3/2 * ((∫ x : E3, M0 ‖x‖ * v x)^2 / NN) := by
  have hs := s4_pos
  have hN := NN_pos
  obtain ⟨R1, hR1⟩ := hc.isCompact.isBounded.subset_closedBall (0:E3)
  set R0 := max (R1 + 1) 10 with hR0
  have far : ∀ x : E3, R0 ≤ ‖x‖ → x ∉ tsupport v := by
    intro x hx h
    have := hR1 h
    rw [mem_closedBall_zero_iff] at this
    have := le_max_left (R1+1) 10
    linarith
  have v0 : ∀ x : E3, R0 ≤ ‖x‖ → v x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (far x hx)
  have dv0 : ∀ x : E3, R0 ≤ ‖x‖ → fderiv ℝ v x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => far x hx (tsupport_fderiv_subset ℝ h)
  have nrm : ∀ (ω : S2) {t : ℝ}, 0 ≤ t → ‖t • (ω:E3)‖ = t := fun ω t ht => by
    rw [norm_smul, S2_norm, mul_one, Real.norm_of_nonneg ht]
  have cfd := hv.continuous_fderiv (by norm_num)
  have cv := hv.continuous
  have cS : Continuous (fun x : E3 => ∑ α, (fderiv ℝ v x (bv α))^2) :=
    continuous_finsetSum _ fun α _ => (cfd.clm_apply continuous_const).pow 2
  have hv2 : HasCompactSupport (fun x => v x ^2) := hc.comp_left (g := fun t : ℝ => t^2) (by simp)
  have cGa := cGf hv
  -- integrability
  have I1 : Integrable (fun x : E3 => (‖x‖^2+2)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0:E3) R0) fun x hx => ?_
    have : R0 ≤ ‖x‖ := by rw [mem_closedBall_zero_iff] at hx; linarith
    simp [dv0 x this]
  have I2 : Integrable (fun x : E3 => (qR ‖x‖ + 3/2) * v x^2) :=
    Continuous.integrable_of_hasCompactSupport ((cont_qn.add continuous_const).mul (cv.pow 2)) hv2.mul_left
  have I3 := (int_inv (cv.pow 2) hv2).const_mul 4.02
  have IF : Integrable (fun x : E3 => (‖x‖^2+2)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + 4.02/‖x‖ + 3/2) * v x ^2) := by
    refine (I1.sub (I2.add I3)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply]; ring
  have IM : Integrable (fun x : E3 => M0 ‖x‖ * v x) :=
    Continuous.integrable_of_hasCompactSupport ((cont_M0.comp continuous_norm).mul cv) hc.mul_left
  -- radial functions
  have cVp := cV hv
  have cVp' := cV' hv
  set f : ℝ → ℝ := av (fun p => v (p.2 • (p.1:E3))) with hf
  set f' : ℝ → ℝ := av (fun p => fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3)) with hf'
  have cf : Continuous f := cont_av cVp
  have cf' : Continuous f' := cont_av cVp'
  have df : ∀ r, HasDerivAt f (f' r) r := d_av hv
  have R10 : (10:ℝ) ≤ R0 := le_max_right _ _
  have f0 : ∀ r : ℝ, R0 ≤ r → f r = 0 := by
    intro r hr
    have : ∀ ω : S2, v (r • (ω:E3)) = 0 := fun ω => v0 _ (by rw [nrm ω (by linarith)]; exact hr)
    simp [hf, av, this]
  have tail : ∀ {g : ℝ → ℝ} {L : ℝ}, 0 ≤ L → (∀ t, L < t → g t = 0) → ∫ t in Ioi (0:ℝ), g t = ∫ t in (0:ℝ)..L, g t := by
    intro g L hL hg
    rw [intervalIntegral.integral_of_le hL]
    have hsub : Ioc (0:ℝ) L ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi hsub fun t ht => ?_
    refine hg t (not_le.1 fun h => ht.2 ⟨ht.1, h⟩)
  -- the two integrals in polar coordinates
  have E1 : ∀ L, R0 ≤ L → ∫ x : E3, ((‖x‖^2+2)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + 4.02/‖x‖ + 3/2) * v x ^2) =
      ∫ t in (0:ℝ)..L, (∫ ω : S2, Gf v (ω, t) ∂sg) := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    rw [polar_i IF, ← swap_c cGa hL0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← tail hL0 (g := fun t => Gf v (ω, t)) fun t ht => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht : (0:ℝ) < t := ht
      simp only [Gf, nrm ω ht.le, rqa_eq ht.le, rq]
      field_simp
      try ring
    · have h1 : R0 ≤ ‖t • (ω:E3)‖ := by rw [nrm ω (by linarith)]; linarith
      simp [Gf, v0 _ h1, dv0 _ h1]
  have E2 : ∀ L, R0 ≤ L → ∫ x : E3, M0 ‖x‖ * v x = s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t * f t := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    have cH : Continuous (fun p : S2 × ℝ => p.2^2 * (M0 p.2 * v (p.2 • (p.1:E3)))) := by have := cont_M0; fun_prop
    rw [polar_i IM, ← intervalIntegral.integral_const_mul]
    calc _ = ∫ ω : S2, (∫ t in (0:ℝ)..L, t^2 * (M0 t * v (t • (ω:E3)))) ∂sg := by
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only
          rw [← tail hL0 (g := fun t => t^2 * (M0 t * v (t • (ω:E3)))) fun t ht => by
            have h1 : R0 ≤ ‖t • (ω:E3)‖ := by rw [nrm ω (by linarith)]; linarith
            simp [v0 _ h1]]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht : (0:ℝ) < t := ht
          simp only [nrm ω ht.le]
      _ = ∫ t in (0:ℝ)..L, (∫ ω : S2, t^2 * (M0 t * v (t • (ω:E3))) ∂sg) := swap_c cH hL0
      _ = _ := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          show ∫ ω : S2, t^2 * (M0 t * v (t • (ω:E3))) ∂sg = s4 * (t^2 * M0 t * f t)
          rw [integral_const_mul, integral_const_mul, hf, av]
          field_simp
  set X := ∫ x : E3, ((‖x‖^2+2)/2 * (∑ α, (fderiv ℝ v x (bv α))^2) - (qR ‖x‖ + 4.02/‖x‖ + 3/2) * v x ^2)
  set Y := ∫ x : E3, M0 ‖x‖ * v x
  set c := f (7/5) * Dq (7/5) with hcd
  have main : ∀ L, R0 ≤ L → 0 ≤ X + 3/2 * (2*c*Y - c^2 * (s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t^2)) := by
    intro L hL
    have hL0 : 0 ≤ L := by linarith
    have cM := cont_M0
    have cq := cont_rqa
    have A1 := rad_channel (L := L) (by linarith) df cf' (f0 L hL)
    have A2 : ∀ ω : S2, 0 ≤ ∫ r in (0:ℝ)..L, ((r^2+2)/2*r^2*(fderiv ℝ v (r • (ω:E3)) (ω:E3) - f' r)^2
        + 0.81*(r^2+2)/2*(v (r • (ω:E3)) - f r)^2 - (rqa r + 3/2*r^2)*(v (r • (ω:E3)) - f r)^2) := by
      intro ω
      refine ang_channel (f := fun r => v (r • (ω:E3)) - f r) (f' := fun r => fderiv ℝ v (r • (ω:E3)) (ω:E3) - f' r) hL0
        (fun r => (dV hv ω r).sub (df r)) ?_ ?_
      · exact (cVp'.comp (by fun_prop : Continuous fun r : ℝ => (ω, r))).sub cf'
      · simp only [f0 L hL, v0 (L • (ω:E3)) (by rw [nrm ω hL0]; exact hL), sub_zero]
    set H : S2 × ℝ → ℝ := fun p => ((p.2^2+2)/2*p.2^2*(fderiv ℝ v (p.2 • (p.1:E3)) (p.1:E3) - f' p.2)^2
        + 0.81*(p.2^2+2)/2*(v (p.2 • (p.1:E3)) - f p.2)^2 - (rqa p.2 + 3/2*p.2^2)*(v (p.2 • (p.1:E3)) - f p.2)^2) with hH
    have cH : Continuous H := by simp only [hH]; fun_prop
    have A3 : 0 ≤ ∫ t in (0:ℝ)..L, (∫ ω : S2, H (ω, t) ∂sg) := by
      rw [← swap_c cH hL0]; exact integral_nonneg A2
    have cI : ∀ {K : S2 × ℝ → ℝ}, Continuous K → Continuous (fun t => ∫ ω : S2, K (ω, t) ∂sg) := by
      intro K hK
      have := (cont_av hK).mul (continuous_const (y := s4))
      refine this.congr fun t => ?_
      show (∫ ω : S2, K (ω, t) ∂sg) / s4 * s4 = _
      field_simp
    set I : ℝ → ℝ := fun r => (r^4+2*r^2)/2 * f' r ^ 2 - rqa r * f r ^ 2 - 3/2 * r^2 * (f r - c * M0 r) ^ 2 with hI
    have cII : Continuous I := by simp only [hI]; fun_prop
    set T : ℝ → ℝ := fun r => s4 * (3/2 * (2*c*(r^2*M0 r*f r) - c^2*(r^2*M0 r^2))) with hT
    have cT : Continuous T := by simp only [hT]; fun_prop
    have mono : ∫ r in (0:ℝ)..L, (s4 * I r + ∫ ω : S2, H (ω, r) ∂sg) ≤ ∫ r in (0:ℝ)..L, ((∫ ω : S2, Gf v (ω, r) ∂sg) + T r) := by
      refine intervalIntegral.integral_mono_on hL0 (((cII.const_mul s4).add (cI cH)).intervalIntegrable _ _)
        (((cI cGa).add cT).intervalIntegrable _ _) fun r _ => ?_
      exact split_r hv c r
    rw [intervalIntegral.integral_add ((cII.const_mul s4).intervalIntegrable _ _) ((cI cH).intervalIntegrable _ _),
      intervalIntegral.integral_add ((cI cGa).intervalIntegrable _ _) (cT.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, ← E1 L hL] at mono
    have A1' : 0 ≤ ∫ r in (0:ℝ)..L, I r := A1
    have eT : ∫ r in (0:ℝ)..L, T r = 3/2 * (2*c*Y - c^2 * (s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t^2)) := by
      have j1 : IntervalIntegrable (fun r => r^2*M0 r*f r) volume 0 L := (by fun_prop : Continuous fun r => r^2*M0 r*f r).intervalIntegrable _ _
      have j2 : IntervalIntegrable (fun r => r^2*M0 r^2) volume 0 L := (by fun_prop : Continuous fun r => r^2*M0 r^2).intervalIntegrable _ _
      simp only [hT]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (j1.const_mul _) (j2.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, E2 L hL]
      ring
    rw [eT] at mono
    have := mul_nonneg hs.le A1'
    linarith
  -- let the radius tend to infinity
  have lim : Tendsto (fun L : ℝ => X + 3/2 * (2*c*Y - c^2 * (s4 * ∫ t in (0:ℝ)..L, t^2 * M0 t^2))) atTop
      (nhds (X + 3/2 * (2*c*Y - c^2 * NN))) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 int_M0r tendsto_id
    rw [NN_eq]
    exact (((h1.const_mul s4).const_mul (c^2)).const_sub _ |>.const_mul (3/2)).const_add X
  have h2 := ge_of_tendsto lim (eventually_atTop.2 ⟨R0, main⟩)
  have h3 : 2*c*Y - c^2*NN ≤ Y^2/NN := by
    rw [le_div_iff₀ hN]
    nlinarith [sq_nonneg (c*NN - Y)]
  linarith
end
end HeFour
end

section
open MeasureTheory Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal
namespace HeFour

/-- Gaussian integrals; `r²` is the exponent -/
noncomputable def ga (p : ℝ) (x : E3) : ℝ := exp (-p * ‖x‖^2)
lemma cont_ga (p : ℝ) : Continuous (ga p) := by unfold ga; fun_prop
lemma ga_pos (p : ℝ) (x : E3) : 0 < ga p x := exp_pos _

lemma rad_int (f : ℝ → ℝ) : ∫ x : E3, f ‖x‖ = 4 * π * ∫ t in Ioi (0:ℝ), t^2 * f t := by
  rw [integral_fun_norm_addHaar, fr]
  have : (volume : Measure E3).real (ball 0 1) = 4/3 * π := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]; ring
  rw [this]
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num; ring
lemma mom_p {p : ℝ} (hp : 0 < p) (n : ℕ) : ∫ t in Ioi (0:ℝ), t^n * exp (-p * t^2) = p ^ (-((n:ℝ)+1)/2) * (1/2) * Gamma (((n:ℝ)+1)/2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := n) (b := p) (by norm_num)
    (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) hp
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Real.rpow_natCast, Real.rpow_two]
lemma rp1 {r : ℝ} (hr : 0 < r) (n : ℕ) : (r^2) ^ (-((n:ℝ)+1)/2) = (r^(n+1))⁻¹ := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r (n+1), ← Real.rpow_neg hr.le]
  congr 1; push_cast; ring
lemma G0 {r : ℝ} (hr : 0 < r) : ∫ x : E3, ga (r^2) x = π * √π / r^3 := by
  have := rad_int (fun t => exp (-(r^2) * t^2))
  unfold ga; rw [this, mom_p (by positivity), rp1 hr]
  have e : (((2:ℕ):ℝ)+1)/2 = 1/2+1 := by push_cast; norm_num
  rw [e, Gamma_add_one (by norm_num), Gamma_one_half_eq]; field_simp; ring
lemma G2 {r : ℝ} (hr : 0 < r) : ∫ x : E3, ‖x‖^2 * ga (r^2) x = 3/2 * (π * √π) / r^5 := by
  have := rad_int (fun t => t^2 * exp (-(r^2) * t^2))
  unfold ga; rw [this]
  have e0 : ∀ t : ℝ, t^2 * (t^2 * exp (-(r^2) * t^2)) = t^4 * exp (-(r^2) * t^2) := fun t => by ring
  simp_rw [e0]
  rw [mom_p (by positivity), rp1 hr]
  have e : (((4:ℕ):ℝ)+1)/2 = 1/2+1+1 := by push_cast; norm_num
  rw [e, Gamma_add_one (by norm_num), Gamma_add_one (by norm_num), Gamma_one_half_eq]; field_simp; ring
lemma Gm {p : ℝ} (hp : 0 < p) : ∫ x : E3, ga p x / ‖x‖ = 2 * π / p := by
  have := rad_int (fun t => exp (-p * t^2) / t)
  unfold ga; rw [this]
  have e0 : ∀ t ∈ Ioi (0:ℝ), t^2 * (exp (-p * t^2) / t) = t^1 * exp (-p * t^2) := by
    intro t ht
    have : t ≠ 0 := (show (0:ℝ) < t from ht).ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e0, mom_p hp]
  have e : (((1:ℕ):ℝ)+1)/2 = 1 := by push_cast; norm_num
  have e2 : (-((1:ℕ):ℝ)+(-1))/2 = -1 := by push_cast; norm_num
  have e3 : (-(((1:ℕ):ℝ)+1)/2) = -1 := by push_cast; norm_num
  rw [e, e3, Real.Gamma_one, Real.rpow_neg_one]; field_simp; ring

lemma int_ne {f : E3 → ℝ} (h : ∫ x, f x ≠ 0) : Integrable f := by
  by_contra hn; exact h (integral_undef hn)
lemma I0 {p : ℝ} (hp : 0 < p) : Integrable (ga p) := by
  have h := G0 (r := √p) (by positivity)
  rw [Real.sq_sqrt hp.le] at h
  exact int_ne (by rw [h]; positivity)
lemma I2 {p : ℝ} (hp : 0 < p) : Integrable (fun x : E3 => ‖x‖^2 * ga p x) := by
  have h := G2 (r := √p) (by positivity)
  rw [Real.sq_sqrt hp.le] at h
  exact int_ne (by rw [h]; positivity)
lemma Im {p : ℝ} (hp : 0 < p) : Integrable (fun x : E3 => ga p x / ‖x‖) :=
  int_ne (by rw [Gm hp]; positivity)

/-- the Coulomb repulsion of two Gaussians -/
lemma GJ {p q w : ℝ} (hp : 0 < p) (hq : 0 < q) (hw : 0 < w) (h : w^2 = p + q) :
    Integrable (fun z : E3 × E3 => ga p z.1 * ga q z.2 / ‖z.1 - z.2‖) (volume.prod volume) ∧
    ∫ z : E3 × E3, ga p z.1 * ga q z.2 / ‖z.1 - z.2‖ ∂(volume.prod volume) = 2 * π^2 * √π / (p * q * w) := by
  set Q := p*q/(p+q) with hQ
  have hs : 0 < p + q := by positivity
  have hQ0 : 0 < Q := by positivity
  set K : E3 × E3 → ℝ := fun z => (ga Q z.1 / ‖z.1‖) * ga (p+q) z.2 with hK
  have iK : Integrable K (volume.prod volume) := (Im hQ0).mul_prod (I0 hs)
  have m1 := mp_sh2 (p/(p+q))
  have m2 := mp_sh1 (-1)
  have mp := m1.comp m2
  have e : (fun z : E3 × E3 => ga p z.1 * ga q z.2 / ‖z.1 - z.2‖) =
      K ∘ ((fun p_1 : E3 × E3 => (p_1.1, p_1.2 + (p/(p+q)) • p_1.1)) ∘ (fun p : E3 × E3 => (p.1 + (-1:ℝ) • p.2, p.2))) := by
    funext z
    obtain ⟨x, y⟩ := z
    simp only [hK, Function.comp]
    have e1 : x + (-1:ℝ) • y = x - y := by rw [neg_one_smul, sub_eq_add_neg]
    rw [e1, div_mul_eq_mul_div]
    congr 1
    unfold ga
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have n1 : ‖x - y‖^2 = ‖x‖^2 - 2*⟪x,y⟫ + ‖y‖^2 := norm_sub_sq_real x y
    have n2 : ‖y + (p/(p+q)) • (x - y)‖^2 = ‖y‖^2 + 2*((p/(p+q))*(⟪x,y⟫ - ‖y‖^2)) + (p/(p+q))^2*(‖x‖^2 - 2*⟪x,y⟫ + ‖y‖^2) := by
      rw [norm_add_sq_real, inner_smul_right, inner_sub_right, real_inner_comm, real_inner_self_eq_norm_sq, norm_smul, mul_pow, n1, Real.norm_eq_abs, sq_abs]
    rw [n1, n2, hQ]; field_simp; ring
  constructor
  · rw [e]; exact mp.integrable_comp_of_integrable iK
  · rw [e]
    have : ∫ z, (K ∘ ((fun p_1 : E3 × E3 => (p_1.1, p_1.2 + (p/(p+q)) • p_1.1)) ∘ (fun p : E3 × E3 => (p.1 + (-1:ℝ) • p.2, p.2)))) z ∂(volume.prod volume)
        = ∫ z, K z ∂(volume.prod volume) := by
      have h1 := integral_map (μ := (volume : Measure E3).prod (volume : Measure E3)) mp.measurable.aemeasurable
        (f := K) (by rw [mp.map_eq]; exact iK.aestronglyMeasurable)
      rw [mp.map_eq] at h1
      exact h1.symm
    rw [this]
    simp only [hK]
    rw [integral_prod_mul (fun x : E3 => ga Q x / ‖x‖) (ga (p+q)), Gm hQ0, ← h, G0 hw, hQ, ← h]
    field_simp
end HeFour
end

section
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace ENNReal
namespace HeFour
open IonLieb (Pos Spin Good mass en ed pot gradSq)

def chi (s : Fin 2 → Fin 2) : ℤ := if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then -1 else 0
lemma chi_perm : ∀ (π : Equiv.Perm (Fin 2)) (s : Fin 2 → Fin 2), chi (s ∘ π) = (Equiv.Perm.sign π : ℤ) * chi s := by decide
lemma chi_sum : ∑ s : Fin 2 → Fin 2, (chi s)^2 = 2 := by decide

noncomputable def k1 (g : E3 → ℝ) (y : E3) : ℝ := ∑ α, (fderiv ℝ g y (bv α))^2

lemma int5 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f1 f2 f3 f4 f5 : X → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) (h5 : Integrable f5 μ) :
    ∫ z, (f1 z + f2 z + f3 z + f4 z + f5 z) ∂μ = ∫ z, f1 z ∂μ + ∫ z, f2 z ∂μ + ∫ z, f3 z ∂μ + ∫ z, f4 z ∂μ + ∫ z, f5 z ∂μ := by
  have a : Integrable (fun z => f1 z + f2 z) μ := h1.add h2
  have b : Integrable (fun z => f1 z + f2 z + f3 z) μ := a.add h3
  have c : Integrable (fun z => f1 z + f2 z + f3 z + f4 z) μ := b.add h4
  rw [integral_add c h5, integral_add b h4, integral_add a h3, integral_add h1 h2]

section
variable {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
noncomputable def F2 (g : E3 → ℝ) (x : Pos 2) : ℂ := ((g (x 0) * g (x 1) : ℝ) : ℂ)
include hg
lemma F2_sm : ContDiff ℝ 1 (F2 g) := by
  unfold F2
  exact Complex.ofRealCLM.contDiff.comp ((hg.comp (contDiff_apply ℝ E3 (0 : Fin 2))).mul (hg.comp (contDiff_apply ℝ E3 (1 : Fin 2))))
include hc in
omit hg in
lemma F2_cs : HasCompactSupport (F2 g) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 => tsupport g) := isCompact_univ_pi fun _ => hc
  refine HasCompactSupport.intro hK fun x hx => ?_
  rw [Set.mem_univ_pi, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  have := image_eq_zero_of_notMem_tsupport hi
  unfold F2
  fin_cases i <;> simp_all
lemma F2_kin (x : Pos 2) : gradSq (F2 g) x = k1 g (x 0) * g (x 1)^2 + g (x 0)^2 * k1 g (x 1) := by
  have d : ∀ y : E3, HasFDerivAt g (fderiv ℝ g y) y := fun y => (hg.differentiable (by norm_num) y).hasFDerivAt
  have p : ∀ i : Fin 2, HasFDerivAt (fun x : Pos 2 => x i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E3) i) x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E3) i).hasFDerivAt
  have h0 := (d (x 0)).comp x (p 0)
  have h1 := (d (x 1)).comp x (p 1)
  have h : HasFDerivAt (F2 g) _ x := Complex.ofRealCLM.hasFDerivAt.comp x (h0.mul h1)
  unfold gradSq
  rw [h.fderiv, Fin.sum_univ_two, k1, k1, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun α _ => ?_
    simp [Pi.single_apply, mul_pow]; ring
  · refine Finset.sum_congr rfl fun α _ => ?_
    simp [Pi.single_apply, mul_pow]
omit hg in
lemma F2_pot (x : Pos 2) : pot 2 x * ‖F2 g x‖^2 =
    -2 * (g (x 0)^2 / ‖x 0‖ * g (x 1)^2) - 2 * (g (x 0)^2 * (g (x 1)^2 / ‖x 1‖)) + g (x 0)^2 * g (x 1)^2 / ‖x 0 - x 1‖ := by
  have e : ‖F2 g x‖^2 = g (x 0)^2 * g (x 1)^2 := by
    unfold F2; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [e]
  unfold pot
  simp [Fin.sum_univ_two, dist_eq_norm]; ring

omit hg in
lemma mp2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := E3)) volume ((volume : Measure E3).prod volume) :=
  volume_preserving_finTwoArrow E3
omit hg in
lemma two_int (H : E3 × E3 → ℝ) : ∫ x : Pos 2, H (x 0, x 1) = ∫ z, H z ∂((volume : Measure E3).prod volume) :=
  mp2.integral_comp' H

include hc
lemma F2_en : ∫ x : Pos 2, ed 2 (F2 g) x = (∫ y, k1 g y) * (∫ y, g y^2) - 4 * (∫ y, g y^2 / ‖y‖) * (∫ y, g y^2) +
    ∫ z : E3 × E3, g z.1^2 * g z.2^2 / ‖z.1 - z.2‖ ∂(volume.prod volume) := by
  have hg2 : HasCompactSupport (fun y => g y^2) := hc.comp_left (g := fun t : ℝ => t^2) (by simp)
  have im : Integrable (fun y => g y^2) := (hg.continuous.pow 2).integrable_of_hasCompactSupport hg2
  have iv : Integrable (fun y => g y^2 / ‖y‖) := int_inv (hg.continuous.pow 2) hg2
  have ck : Continuous (k1 g) := by
    unfold k1
    exact continuous_finsetSum _ fun α _ => ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2
  have it : Integrable (k1 g) := by
    refine ck.integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun y hy => ?_)
    have : fderiv ℝ g y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (tsupport_fderiv_subset ℝ h)
    simp [k1, this]
  have ij : Integrable (fun z : E3 × E3 => g z.1^2 * g z.2^2 / ‖z.1 - z.2‖) (volume.prod volume) := by
    have h := IonLieb.int_rep (F2_sm hg) (F2_cs hc) (i := (0 : Fin 2)) (j := 1) (by decide)
    rw [← mp2.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine h.congr (Eventually.of_forall fun x => ?_)
    have e : ‖F2 g x‖^2 = g (x 0)^2 * g (x 1)^2 := by
      unfold F2; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    simp only [e, dist_eq_norm]; rfl
  set H : E3 × E3 → ℝ := fun z => (1/2) * (k1 g z.1 * g z.2^2) + (1/2) * (g z.1^2 * k1 g z.2)
      + (-2) * (g z.1^2 / ‖z.1‖ * g z.2^2) + (-2) * (g z.1^2 * (g z.2^2 / ‖z.2‖)) + g z.1^2 * g z.2^2 / ‖z.1 - z.2‖ with hH
  have e1 : ∫ x : Pos 2, ed 2 (F2 g) x = ∫ x : Pos 2, H (x 0, x 1) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ed, hH]
    rw [F2_kin hg, F2_pot]; ring
  rw [e1, two_int, hH]
  have a1 := (it.mul_prod im).const_mul (1/2)
  have a2 := (im.mul_prod it).const_mul (1/2)
  have a3 := (iv.mul_prod im).const_mul (-2)
  have a4 := (im.mul_prod iv).const_mul (-2)
  rw [int5 a1 a2 a3 a4 ij, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (k1 g) (fun y => g y^2), integral_prod_mul (fun y => g y^2) (k1 g), integral_prod_mul (fun y => g y^2 / ‖y‖) (fun y => g y^2),
    integral_prod_mul (fun y => g y^2) (fun y => g y^2 / ‖y‖)]
  ring

lemma E2_cs : IonLieb.E 2 2 * (∫ y, g y^2)^2 ≤ (∫ y, k1 g y) * (∫ y, g y^2) - 4 * (∫ y, g y^2 / ‖y‖) * (∫ y, g y^2) +
    ∫ z : E3 × E3, g z.1^2 * g z.2^2 / ‖z.1 - z.2‖ ∂(volume.prod volume) := by
  set ψ : Spin 2 → Pos 2 → ℂ := fun s x => (((chi s : ℝ)) : ℂ) * F2 g x with hψ
  have good : Good ψ := by
    refine ⟨fun s => contDiff_const.mul (F2_sm hg), fun s => (F2_cs hc).mul_left, fun π s x => ?_⟩
    have h1 : F2 g (x ∘ π) = F2 g x := by
      unfold F2
      have := Equiv.prod_comp π (fun i => g (x i))
      rw [Fin.prod_univ_two, Fin.prod_univ_two] at this
      simp only [Function.comp]; rw [this]
    simp only [hψ, h1, chi_perm]; push_cast; ring
  have v := IonLieb.variational (Z := 2) (by norm_num) good
  have cs : ∑ s : Spin 2, ((chi s : ℝ))^2 = 2 := by exact_mod_cast chi_sum
  have hm : mass ψ = 2 * (∫ y, g y^2)^2 := by
    unfold mass
    have : ∀ s : Spin 2, ∫ x, ‖ψ s x‖^2 = ((chi s : ℝ))^2 * (∫ y, g y^2)^2 := by
      intro s
      set H : E3 × E3 → ℝ := fun z => ((chi s : ℝ))^2 * (g z.1^2 * g z.2^2) with hH
      have e : ∫ x, ‖ψ s x‖^2 = ∫ x : Pos 2, H (x 0, x 1) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hψ, F2, hH]
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      rw [e, two_int, hH, integral_const_mul, integral_prod_mul (fun y => g y^2) (fun y => g y^2)]; ring
    simp_rw [this]
    rw [← Finset.sum_mul, cs]
  have he : en 2 ψ = 2 * ∫ x : Pos 2, ed 2 (F2 g) x := by
    unfold en
    have : ∀ s : Spin 2, ∫ x, ed 2 (ψ s) x = ((chi s : ℝ))^2 * ∫ x : Pos 2, ed 2 (F2 g) x := by
      intro s
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact IonLieb.ed_smul 2 (chi s : ℝ) (F2 g) x
    simp_rw [this]
    rw [← Finset.sum_mul, cs]
  rw [hm, he, F2_en hg hc] at v
  linarith
end
end HeFour
end

section
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace ENNReal
namespace HeFour

lemma cutoff : ∃ h : E3 → ℝ, ContDiff ℝ 1 h ∧ HasCompactSupport h ∧ (∀ y, 0 ≤ h y ∧ h y ≤ 1) ∧
    (∀ y, ‖y‖ ≤ 1 → h y = 1) ∧ (∀ y, 2 ≤ ‖y‖ → h y = 0) := by
  let h : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨h, h.contDiff, h.hasCompactSupport, fun y => ⟨h.nonneg, h.le_one⟩, fun y hy => h.one_of_mem_closedBall ?_, fun y hy => h.zero_of_le_dist ?_⟩
  · simpa using hy
  · rw [dist_zero_right]; exact hy

/-- the trial function -/
noncomputable def Gt (x : E3) : ℝ := ga (1681/3200) x + 8/5 * ga (12769/3200) x
lemma ga_sm (p : ℝ) : ContDiff ℝ 1 (ga p) := by
  unfold ga
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
lemma Gt_sm : ContDiff ℝ 1 Gt := (ga_sm _).add (contDiff_const.mul (ga_sm _))
lemma ga_fd (p : ℝ) (x v : E3) : fderiv ℝ (ga p) x v = -2 * p * ⟪x, v⟫ * ga p x := by
  have h : HasFDerivAt (ga p) _ x := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-p)).exp
  rw [h.fderiv]
  simp [ga]; ring
lemma Gt_fd (x v : E3) : fderiv ℝ Gt x v = -2 * ⟪x, v⟫ * (1681/3200 * ga (1681/3200) x + 8/5 * (12769/3200) * ga (12769/3200) x) := by
  have d1 := ((ga_sm (1681/3200)).differentiable (by norm_num) x).hasFDerivAt
  have d2 := ((ga_sm (12769/3200)).differentiable (by norm_num) x).hasFDerivAt
  have h : HasFDerivAt Gt _ x := d1.add (d2.const_mul (8/5))
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ga_fd, smul_eq_mul]; ring
lemma ga_mul (p q : ℝ) (x : E3) : ga p x * ga q x = ga (p+q) x := by
  unfold ga; rw [← Real.exp_add]; congr 1; ring
lemma sum_in (x : E3) : ∑ α, ⟪x, bv α⟫^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [EuclideanSpace.inner_single_right]; simp

lemma Gt_sq (x : E3) : Gt x^2 = ga ((41/40)^2) x + 16/5 * ga ((17/8)^2) x + 64/25 * ga ((113/40)^2) x := by
  have e1 : ga ((41/40)^2) x = ga (1681/3200) x * ga (1681/3200) x := by rw [ga_mul]; norm_num
  have e2 : ga ((17/8)^2) x = ga (1681/3200) x * ga (12769/3200) x := by rw [ga_mul]; norm_num
  have e3 : ga ((113/40)^2) x = ga (12769/3200) x * ga (12769/3200) x := by rw [ga_mul]; norm_num
  rw [e1, e2, e3]; unfold Gt; ring
lemma Gt_k1 (x : E3) : k1 Gt x = 4 * ((1681/3200)^2 * (‖x‖^2 * ga ((41/40)^2) x) + 16/5 * (1681/3200) * (12769/3200) * (‖x‖^2 * ga ((17/8)^2) x)
    + 64/25 * (12769/3200)^2 * (‖x‖^2 * ga ((113/40)^2) x)) := by
  have e1 : ga ((41/40)^2) x = ga (1681/3200) x * ga (1681/3200) x := by rw [ga_mul]; norm_num
  have e2 : ga ((17/8)^2) x = ga (1681/3200) x * ga (12769/3200) x := by rw [ga_mul]; norm_num
  have e3 : ga ((113/40)^2) x = ga (12769/3200) x * ga (12769/3200) x := by rw [ga_mul]; norm_num
  unfold k1
  simp_rw [Gt_fd, mul_pow]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_in, e1, e2, e3]; ring

lemma i_m : Integrable (fun x => Gt x^2) := by
  simp_rw [Gt_sq]
  exact ((I0 (by norm_num)).add ((I0 (by norm_num)).const_mul _)).add ((I0 (by norm_num)).const_mul _)
lemma i_t : Integrable (k1 Gt) := by
  have := ((((I2 (p := (41/40)^2) (by norm_num)).const_mul ((1681/3200)^2)).add ((I2 (p := (17/8)^2) (by norm_num)).const_mul (16/5 * (1681/3200) * (12769/3200)))).add
    ((I2 (p := (113/40)^2) (by norm_num)).const_mul (64/25 * (12769/3200)^2))).const_mul 4
  exact this.congr (Eventually.of_forall fun x => (Gt_k1 x).symm)
lemma i_v : Integrable (fun x => Gt x^2 / ‖x‖) := by
  have := ((Im (p := (41/40)^2) (by norm_num)).add ((Im (p := (17/8)^2) (by norm_num)).const_mul (16/5))).add ((Im (p := (113/40)^2) (by norm_num)).const_mul (64/25))
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Gt_sq]; ring

/-- the bound for functions of compact support passes to the Gaussian trial function -/
lemma E2_Gt (ij : Integrable (fun z : E3 × E3 => Gt z.1^2 * Gt z.2^2 / ‖z.1 - z.2‖) (volume.prod volume)) :
    IonLieb.E 2 2 * (∫ y, Gt y^2)^2 ≤ (∫ y, k1 Gt y) * (∫ y, Gt y^2) - 4 * (∫ y, Gt y^2 / ‖y‖) * (∫ y, Gt y^2) +
    ∫ z : E3 × E3, Gt z.1^2 * Gt z.2^2 / ‖z.1 - z.2‖ ∂(volume.prod volume) := by
  obtain ⟨h, hs, hc, h01, h1, h2⟩ := cutoff
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hs.continuous_fderiv (by norm_num))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set l : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹ with hl
  have l0 : ∀ n, 0 < l n := fun n => by simp only [hl]; positivity
  have l1 : ∀ n, l n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  set η : ℕ → E3 → ℝ := fun n y => h (l n • y) with hη
  have ηs : ∀ n, ContDiff ℝ 1 (η n) := fun n => hs.comp (contDiff_const_smul (l n))
  have ηc : ∀ n, HasCompactSupport (η n) := fun n => hc.comp_smul (l0 n).ne'
  set g : ℕ → E3 → ℝ := fun n y => η n y * Gt y with hg
  have gs : ∀ n, ContDiff ℝ 1 (g n) := fun n => (ηs n).mul Gt_sm
  have gc : ∀ n, HasCompactSupport (g n) := fun n => (ηc n).mul_right
  have ev : ∀ y : E3, ∀ᶠ n in atTop, ∀ᶠ x in nhds y, g n x = Gt x := by
    intro y
    obtain ⟨m, hm⟩ := exists_nat_gt ‖y‖
    filter_upwards [eventually_ge_atTop m] with n hn
    have hy : ‖y‖ < (n:ℝ) + 1 := by have : (m:ℝ) ≤ n := by exact_mod_cast hn
                                    linarith
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with x hx
    have hx : ‖x‖ < (n:ℝ)+1 := hx
    have : h (l n • x) = 1 := by
      apply h1
      rw [norm_smul, Real.norm_of_nonneg (l0 n).le]
      simp only [hl]
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    simp only [hg, hη, this, one_mul]
  have le1 : ∀ n y, g n y^2 ≤ Gt y^2 := by
    intro n y
    simp only [hg, mul_pow]
    have := h01 (l n • y)
    have : (η n y)^2 ≤ 1 := by simp only [hη]; nlinarith
    nlinarith [sq_nonneg (Gt y)]
  have k1le : ∀ n y, k1 (g n) y ≤ 2 * k1 Gt y + 6 * C^2 * Gt y^2 := by
    intro n y
    have d1 : HasFDerivAt (η n) (l n • fderiv ℝ h (l n • y)) y := by
      have a : HasFDerivAt (fun y : E3 => l n • y) (l n • ContinuousLinearMap.id ℝ E3) y := (hasFDerivAt_id y).const_smul (l n)
      have b := ((hs.differentiable (by norm_num)) (l n • y)).hasFDerivAt.comp y a
      refine b.congr_fderiv ?_
      ext v; simp
    have d2 := (Gt_sm.differentiable (by norm_num) y).hasFDerivAt
    have d : HasFDerivAt (g n) _ y := d1.mul d2
    have hη1 := h01 (l n • y)
    have : ∀ α, (fderiv ℝ (g n) y (bv α))^2 ≤ 2 * (fderiv ℝ Gt y (bv α))^2 + 2 * C^2 * Gt y^2 := by
      intro α
      rw [d.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      set A := fderiv ℝ Gt y (bv α)
      set B := l n * (fderiv ℝ h (l n • y)) (bv α)
      have hB : B^2 ≤ C^2 := by
        have h3 : |(fderiv ℝ h (l n • y)) (bv α)| ≤ C := by
          have := (fderiv ℝ h (l n • y)).le_opNorm (bv α)
          rw [Real.norm_eq_abs] at this
          refine this.trans ?_
          have e : ‖bv α‖ = 1 := by simp
          rw [e, mul_one]; exact hC _
        have h4 : |B| ≤ C := by
          simp only [B, abs_mul, abs_of_pos (l0 n)]
          calc l n * |(fderiv ℝ h (l n • y)) (bv α)| ≤ 1 * C := by gcongr; exact l1 n
            _ = C := one_mul _
        exact sq_le_sq' (by linarith [neg_abs_le B]) (le_of_abs_le h4)
      have hη2 : (η n y)^2 ≤ 1 := by simp only [hη]; nlinarith
      have k : (η n y * A + Gt y * B)^2 ≤ 2 * ((η n y)^2 * A^2) + 2 * (Gt y^2 * B^2) := by nlinarith [sq_nonneg (η n y * A - Gt y * B)]
      have k2 : (η n y)^2 * A^2 ≤ 1 * A^2 := by gcongr
      have k3 : Gt y^2 * B^2 ≤ Gt y^2 * C^2 := by gcongr
      linarith
    unfold k1
    calc _ ≤ ∑ α : Fin 3, (2 * (fderiv ℝ Gt y (bv α))^2 + 2 * C^2 * Gt y^2) := Finset.sum_le_sum fun α _ => this α
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  have k1n : ∀ f : E3 → ℝ, ∀ y, 0 ≤ k1 f y := fun f y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have L1 : Tendsto (fun n => ∫ y, g n y^2) atTop (nhds (∫ y, Gt y^2)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => Gt y^2) (fun n => ((gs n).continuous.pow 2).aestronglyMeasurable) i_m
      (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact le1 n y
    · exact tendsto_const_nhds.congr' ((ev y).mono fun n hn => by have h := hn.self_of_nhds; simp only [h])
  have L2 : Tendsto (fun n => ∫ y, g n y^2 / ‖y‖) atTop (nhds (∫ y, Gt y^2 / ‖y‖)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => Gt y^2 / ‖y‖)
      (fun n => (((gs n).continuous.pow 2).measurable.div measurable_norm).aestronglyMeasurable) i_v
      (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_of_nonneg (by positivity)]; have := le1 n y; gcongr
    · exact tendsto_const_nhds.congr' ((ev y).mono fun n hn => by have h := hn.self_of_nhds; simp only [h])
  have L3 : Tendsto (fun n => ∫ y, k1 (g n) y) atTop (nhds (∫ y, k1 Gt y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => 2 * k1 Gt y + 6 * C^2 * Gt y^2) (fun n => ?_)
      ((i_t.const_mul 2).add (i_m.const_mul _)) (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · unfold k1
      exact (continuous_finsetSum _ fun α _ => (((gs n).continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (k1n _ _)]; exact k1le n y
    · refine tendsto_const_nhds.congr' ((ev y).mono fun n hn => ?_)
      have : fderiv ℝ (g n) y = fderiv ℝ Gt y := Filter.EventuallyEq.fderiv_eq hn
      simp only [k1, this]
  have L4 : Tendsto (fun n => ∫ z : E3 × E3, g n z.1^2 * g n z.2^2 / ‖z.1 - z.2‖ ∂(volume.prod volume)) atTop
      (nhds (∫ z : E3 × E3, Gt z.1^2 * Gt z.2^2 / ‖z.1 - z.2‖ ∂(volume.prod volume))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => Gt z.1^2 * Gt z.2^2 / ‖z.1 - z.2‖) (fun n => ?_) ij
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · have := (gs n).continuous.measurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (by positivity)]
      have a := le1 n z.1
      have b := le1 n z.2
      gcongr
    · exact tendsto_const_nhds.congr' (((ev z.1).and (ev z.2)).mono fun n hn => by have h := hn.1.self_of_nhds; have h' := hn.2.self_of_nhds; simp only [h, h'])
  exact le_of_tendsto_of_tendsto' ((L1.pow 2).const_mul _) (((L3.mul L1).sub ((L2.const_mul 4).mul L1)).add L4)
    fun n => E2_cs (gs n) (gc n)
end HeFour
end

section
open MeasureTheory Metric Filter Real
open scoped RealInnerProductSpace ENNReal
namespace HeFour
noncomputable def wv : Fin 3 → ℝ := ![1, 16/5, 64/25]
noncomputable def rv : Fin 3 → ℝ := ![41/40, 17/8, 113/40]
lemma rv_pos (i : Fin 3) : 0 < rv i := by fin_cases i <;> norm_num [rv]
lemma wv_pos (i : Fin 3) : 0 < wv i := by fin_cases i <;> norm_num [wv]
lemma Gt_sum (x : E3) : Gt x^2 = ∑ i, wv i * ga (rv i^2) x := by
  rw [Gt_sq, Fin.sum_univ_three]; simp [wv, rv]
/-- rational lower bounds for `√(p_i + p_j)` -/
noncomputable def lw : Fin 3 → Fin 3 → ℝ := ![![1.4495, 2.3592, 3.0052], ![2.3592, 3.0052, 3.535], ![3.0052, 3.535, 3.9951]]
lemma lw_le (i j : Fin 3) : 0 < lw i j ∧ lw i j ^2 ≤ rv i^2 + rv j^2 := by
  fin_cases i <;> fin_cases j <;> norm_num [lw, rv]

lemma J_int : Integrable (fun z : E3 × E3 => Gt z.1^2 * Gt z.2^2 / ‖z.1 - z.2‖) (volume.prod volume) ∧
    ∫ z : E3 × E3, Gt z.1^2 * Gt z.2^2 / ‖z.1 - z.2‖ ∂(volume.prod volume) ≤
      2 * π^2 * √π * ∑ i, ∑ j, wv i * wv j / (rv i^2 * rv j^2 * lw i j) := by
  have g : ∀ i j, _ := fun i j => GJ (p := rv i^2) (q := rv j^2) (w := √(rv i^2 + rv j^2)) (by have := rv_pos i; positivity)
    (by have := rv_pos j; positivity) (by have := rv_pos i; positivity) (Real.sq_sqrt (by positivity))
  have e : (fun z : E3 × E3 => Gt z.1^2 * Gt z.2^2 / ‖z.1 - z.2‖) =
      fun z => ∑ i, ∑ j, wv i * wv j * (ga (rv i^2) z.1 * ga (rv j^2) z.2 / ‖z.1 - z.2‖) := by
    funext z
    rw [Gt_sum, Gt_sum, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have ii : ∀ i j, Integrable (fun z : E3 × E3 => wv i * wv j * (ga (rv i^2) z.1 * ga (rv j^2) z.2 / ‖z.1 - z.2‖)) (volume.prod volume) :=
    fun i j => (g i j).1.const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ii i j, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul, (g i j).2]
  obtain ⟨h1, h2⟩ := lw_le i j
  have h3 : lw i j ≤ √(rv i^2 + rv j^2) := Real.le_sqrt_of_sq_le h2
  have a := rv_pos i
  have b := rv_pos j
  have c := wv_pos i
  have d := wv_pos j
  calc wv i * wv j * (2 * π^2 * √π / (rv i^2 * rv j^2 * √(rv i^2 + rv j^2)))
      ≤ wv i * wv j * (2 * π^2 * √π / (rv i^2 * rv j^2 * lw i j)) := by gcongr
    _ = _ := by ring

theorem E2_le : IonLieb.E 2 2 ≤ -2.745 := by
  obtain ⟨ij, hJ⟩ := J_int
  have key := E2_Gt ij
  have hm : ∫ y, Gt y^2 = π * √π * ∑ i, wv i / rv i^3 := by
    simp_rw [Gt_sum]
    rw [integral_finsetSum _ fun i _ => (I0 (by have := rv_pos i; positivity)).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, G0 (rv_pos i)]; ring
  have hv : ∫ y, Gt y^2 / ‖y‖ = 2 * π * ∑ i, wv i / rv i^2 := by
    simp_rw [Gt_sum, Finset.sum_div]
    have : ∀ i, Integrable (fun y : E3 => wv i * ga (rv i^2) y / ‖y‖) := fun i => by
      have := (Im (p := rv i^2) (by have := rv_pos i; positivity)).const_mul (wv i)
      exact this.congr (Eventually.of_forall fun y => by ring)
    rw [integral_finsetSum _ fun i _ => this i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_div_assoc]
    rw [integral_const_mul, Gm (by have := rv_pos i; positivity)]; ring
  have ht : ∫ y, k1 Gt y = 6 * (π * √π) * ((1681/3200)^2 / rv 0^5 + 16/5 * (1681/3200) * (12769/3200) / rv 1^5 + 64/25 * (12769/3200)^2 / rv 2^5) := by
    simp_rw [Gt_k1]
    have a0 := (I2 (p := (41/40)^2) (by norm_num)).const_mul ((1681/3200)^2)
    have a1 := (I2 (p := (17/8)^2) (by norm_num)).const_mul (16/5 * (1681/3200) * (12769/3200))
    have a2 := (I2 (p := (113/40)^2) (by norm_num)).const_mul (64/25 * (12769/3200)^2)
    have a3 : Integrable (fun x : E3 => (1681/3200)^2 * (‖x‖^2 * ga ((41/40)^2) x) + 16/5 * (1681/3200) * (12769/3200) * (‖x‖^2 * ga ((17/8)^2) x)) := a0.add a1
    rw [integral_const_mul, integral_add a3 a2, integral_add a0 a1, integral_const_mul, integral_const_mul, integral_const_mul,
      G2 (by norm_num), G2 (by norm_num), G2 (by norm_num)]
    simp [rv]; ring
  set M := ∑ i, wv i / rv i^3 with hM
  set V := ∑ i, wv i / rv i^2 with hV
  set U := (1681/3200)^2 / rv 0^5 + 16/5 * (1681/3200) * (12769/3200) / rv 1^5 + 64/25 * (12769/3200)^2 / rv 2^5 with hU
  set J := ∑ i, ∑ j, wv i * wv j / (rv i^2 * rv j^2 * lw i j) with hJd
  rw [hm, hv, ht] at key
  have sp : 0 < √π := by positivity
  have sq : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  have hk : 0.5641 * √π ≤ 1 := by
    have : √π ≤ 1/0.5641 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have := Real.pi_lt_d4
      norm_num at this ⊢; linarith
    calc 0.5641 * √π ≤ 0.5641 * (1/0.5641) := by gcongr
      _ = 1 := by norm_num
  have num : 6 * U * M - 0.5641 * (8 * V * M - 2 * J) ≤ -2.745 * M^2 ∧ 0 ≤ 8 * V * M - 2 * J ∧ 0 < M := by
    simp only [hM, hV, hU, hJd, Fin.sum_univ_three]
    simp only [wv, rv, lw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  obtain ⟨n1, n2, n3⟩ := num
  have k2 : IonLieb.E 2 2 * (π * √π * M)^2 ≤ 6 * (π * √π) * U * (π * √π * M) - 4 * (2 * π * V) * (π * √π * M) + 2 * π^2 * √π * J :=
    key.trans (by linarith)
  have p3 : (π * √π)^2 = π^3 := by calc (π * √π)^2 = π^2 * (√π * √π) := by ring
      _ = π^3 := by rw [sq]; ring
  have k3 : IonLieb.E 2 2 * (π^3 * M^2) ≤ 6 * π^3 * (U * M) - π^2 * √π * (8 * V * M - 2 * J) := by
    calc _ = IonLieb.E 2 2 * (π * √π * M)^2 := by rw [mul_pow, p3]
      _ ≤ _ := k2
      _ = 6 * (π * √π)^2 * (U * M) - π^2 * √π * (8 * V * M - 2 * J) := by ring
      _ = _ := by rw [p3]
  have k4 : 0.5641 * π^3 ≤ π^2 * √π := by
    have e : π^3 = π^2 * (√π * √π) := by rw [sq]; ring
    calc 0.5641 * π^3 = π^2 * √π * (0.5641 * √π) := by rw [e]; ring
      _ ≤ π^2 * √π * 1 := by gcongr
      _ = _ := mul_one _
  have k5 := mul_le_mul_of_nonneg_right k4 n2
  have p0 : 0 < π^3 * M^2 := by positivity
  have k6 : IonLieb.E 2 2 * (π^3 * M^2) ≤ -2.745 * (π^3 * M^2) := by
    have := mul_le_mul_of_nonneg_left n1 (show 0 ≤ π^3 by positivity)
    nlinarith
  exact le_of_mul_le_mul_right k6 p0
end HeFour
end

section
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace
namespace HeFour
open IonLieb (Pos ins)

lemma cont_insy {n : ℕ} (i : Fin (n+1)) (x : Pos n) : Continuous (fun y : IonLieb.E3 => ins i y x) := by
  refine continuous_pi fun k => ?_
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · have : (fun y : IonLieb.E3 => ins i y x i) = id := by funext y; simp [ins]
    rw [this]; exact continuous_id
  · simpa [ins] using continuous_const

section
variable {n : ℕ} {f : Pos (n+1) → ℂ} {φ : E3 → ℝ} {R : ℝ}

lemma upd_ins (i : Fin (n+1)) (y z : E3) (x : Pos n) : Function.update (ins i y x) i z = ins i z x := by
  funext k
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [ins]
  · simp [ins, Function.update_of_ne (Fin.succAbove_ne i l)]

/-- integrate out the `j`-th electron against `φ` -/
noncomputable def Af (φ : E3 → ℝ) (f : Pos (n+1) → ℂ) (j : Fin (n+1)) (x : Pos (n+1)) : ℂ := ∫ z, φ z • f (Function.update x j z)

variable (hf : Continuous f) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
include hf hφ hφc
lemma cont_Af (j : Fin (n+1)) : Continuous (Af φ f j) := by
  have h : Continuous (fun p : Pos (n+1) × E3 => φ p.2 • f (Function.update p.1 j p.2)) := by
    refine (hφ.comp continuous_snd).smul (hf.comp ?_)
    exact continuous_fst.update j continuous_snd
  have := continuous_parametric_integral_of_continuous (μ := (volume : Measure E3)) (f := fun (x : Pos (n+1)) (z : E3) => φ z • f (Function.update x j z)) h hφc
  refine this.congr fun x => ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]

omit hφ hφc hf in
lemma Af_ins (i : Fin (n+1)) (y : E3) (x : Pos n) : Af φ f i (ins i y x) = ∫ z, φ z • f (ins i z x) := by
  unfold Af; simp_rw [upd_ins]

/-- the projection of `f` onto the orbital `φ` in the `j`-th electron (up to a constant) -/
noncomputable def vf (φ : E3 → ℝ) (f : Pos (n+1) → ℂ) (j : Fin (n+1)) (x : Pos (n+1)) : ℂ := φ (x j) • Af φ f j x
lemma cont_vf (j : Fin (n+1)) : Continuous (vf φ f j) :=
  (hφ.comp (continuous_apply j)).smul (cont_Af hf hφ hφc j)

variable (hR0 : 0 ≤ R) (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφR : ∀ z, R < ‖z‖ → φ z = 0)
include hR0 hfR hφR
omit hf hφ hφc in
lemma vf_zero (j : Fin (n+1)) (x : Pos (n+1)) (hx : R < ‖x‖) : vf φ f j x = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, R < ‖x k‖ := by
    by_contra h; push Not at h
    exact absurd ((pi_norm_le_iff_of_nonneg hR0).2 h) (not_le.2 hx)
  unfold vf
  by_cases hkj : k = j
  · subst hkj; rw [hφR _ hk, zero_smul]
  · have : ∀ z, f (Function.update x j z) = 0 := by
      intro z
      apply hfR
      refine hk.trans_le ?_
      have := norm_le_pi_norm (Function.update x j z) k
      rwa [Function.update_of_ne hkj] at this
    unfold Af; simp [this]

omit hf hφ hφc hφR in
lemma cs_ball {g : Pos (n+1) → ℂ} (h : ∀ x, R < ‖x‖ → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Pos (n+1)) R) fun x hx => h x (by simpa using hx)

omit hf hφ hφc hR0 hfR hφR in
lemma fub {F : Pos (n+1) → ℝ} (hF : Integrable F) (i : Fin (n+1)) :
    (∫ x, F x) = ∫ x : Pos n, ∫ y : E3, F (ins i y x) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) i).symm
  have hi : Integrable (fun p : E3 × Pos n => F (ins i p.1 p.2)) (volume.prod volume) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  have h1 := mp.integral_comp' F
  rw [← h1]
  exact integral_prod_symm (μ := (volume : Measure E3)) (ν := (volume : Measure (Pos n))) _ hi

noncomputable def Sf (φ : E3 → ℝ) (f : Pos (n+1) → ℂ) (i : Fin (n+1)) : ℝ := ∫ x : Pos n, ‖∫ z, φ z • f (ins i z x)‖^2

lemma int_vv (a b : Pos (n+1) → ℂ) (ca : Continuous a) (cb : Continuous b) (ha : ∀ x, R < ‖x‖ → a x = 0) :
    Integrable (fun x => ⟪a x, b x⟫) := by
  refine (ca.inner cb).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos (n+1)) R) fun x hx => ?_
  rw [ha x (by simpa using hx), inner_zero_left]

omit hR0 hfR hφR in
lemma int_slice (i : Fin (n+1)) (x : Pos n) : Integrable (fun z => φ z • f (ins i z x)) := by
  have hc := cont_insy i x
  exact (hφ.smul (hf.comp hc)).integrable_of_hasCompactSupport hφc.smul_right

lemma fv (i : Fin (n+1)) : ∫ x, ⟪f x, vf φ f i x⟫ = Sf φ f i := by
  rw [fub (int_vv hf hφ hφc hR0 hfR hφR _ _ hf (cont_vf hf hφ hφc i) hfR) i]
  unfold Sf
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [vf, Af_ins]
  set A := ∫ z, φ z • f (ins i z x)
  have e : ∀ y : E3, ⟪f (ins i y x), φ (ins i y x i) • A⟫ = ⟪A, φ y • f (ins i y x)⟫ := by
    intro y
    have : ins i y x i = y := by simp [ins]
    rw [this, inner_smul_right, inner_smul_right, real_inner_comm]
  simp_rw [e]
  rw [integral_inner (int_slice hf hφ hφc i x) A, real_inner_self_eq_norm_sq]

lemma vv (i : Fin (n+1)) : ∫ x, ⟪vf φ f i x, vf φ f i x⟫ = (∫ z, φ z^2) * Sf φ f i := by
  have cv := cont_vf hf hφ hφc i
  rw [fub (int_vv hf hφ hφc hR0 hfR hφR _ _ cv cv (vf_zero hR0 hfR hφR i)) i]
  unfold Sf
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [vf, Af_ins]
  set A := ∫ z, φ z • f (ins i z x)
  have e : ∀ y : E3, ⟪φ (ins i y x i) • A, φ (ins i y x i) • A⟫ = φ y^2 * ‖A‖^2 := by
    intro y
    have : ins i y x i = y := by simp [ins]
    rw [this, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; simp; ring
  simp_rw [e]
  rw [integral_mul_const]

lemma vw {i j : Fin (n+1)} (hij : i ≠ j) (anti : ∀ x, f (x ∘ Equiv.swap i j) = -f x) :
    ∫ x, ⟪vf φ f i x, vf φ f j x⟫ = 0 := by
  have cv := cont_vf hf hφ hφc
  rw [fub (int_vv hf hφ hφc hR0 hfR hφR _ _ (cv i) (cv j) (vf_zero hR0 hfR hφR i)) i]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  set A := ∫ z, φ z • f (ins i z x)
  have hB : Continuous (fun p : E3 × E3 => Function.update (ins i p.1 x) j p.2) := by
    have h1 := cont_insy i x
    exact (h1.comp continuous_fst).update j continuous_snd
  set H : E3 × E3 → ℂ := fun p => φ p.1 • (φ p.2 • f (Function.update (ins i p.1 x) j p.2)) with hH
  have cH : Continuous H := (hφ.comp continuous_fst).smul ((hφ.comp continuous_snd).smul (hf.comp hB))
  have sH : HasCompactSupport H := by
    refine HasCompactSupport.intro (hφc.isCompact.prod hφc.isCompact) fun p hp => ?_
    simp only [hH]
    rw [Set.mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hp, zero_smul, smul_zero]
  have iH : Integrable H (volume.prod volume) := cH.integrable_of_hasCompactSupport sH
  have sw : ∀ p : E3 × E3, H p.swap = - H p := by
    rintro ⟨y, z⟩
    simp only [hH, Prod.swap]
    have : Function.update (ins i z x) j y = (Function.update (ins i y x) j z) ∘ Equiv.swap i j := by
      funext l
      by_cases h1 : l = i
      · subst h1; simp [Function.update_of_ne hij, ins]
      · by_cases h2 : l = j
        · subst h2; simp [Function.update_of_ne hij, ins]
        · rw [Function.comp, Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne h2, Function.update_of_ne h2]
          obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq h1
          rw [← hm]; simp [ins]
    rw [this, anti, smul_neg, smul_neg, smul_comm]
  have h0 : ∫ p, H p ∂((volume : Measure E3).prod volume) = 0 := by
    have h1 := integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) H
    simp_rw [sw] at h1
    rw [integral_neg] at h1
    exact self_eq_neg.1 h1.symm
  have h2 : ∫ y, φ y • Af φ f j (ins i y x) = 0 := by
    rw [integral_prod _ iH] at h0
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hH, Af]
    rw [integral_smul]
  have i2 : Integrable (fun y => φ y • Af φ f j (ins i y x)) :=
    int_slice (cont_Af hf hφ hφc j) hφ hφc i x
  have e : ∀ y : E3, ⟪vf φ f i (ins i y x), vf φ f j (ins i y x)⟫ = φ (x k) * ⟪A, φ y • Af φ f j (ins i y x)⟫ := by
    intro y
    have a1 : ins i y x i = y := by simp [ins]
    have a2 : ins i y x j = x k := by rw [← hk]; simp [ins]
    simp only [vf, Af_ins, a1, a2]
    rw [inner_smul_left, inner_smul_right, inner_smul_right]; simp only [conj_trivial]; ring
  simp only [e, Pi.zero_apply]
  rw [integral_const_mul, integral_inner i2 A, h2, inner_zero_right, mul_zero]

/-- **Pauli principle**: electrons that are antisymmetric under exchange occupy an orbital at most once -/
theorem pauli (I : Finset (Fin (n+1))) (anti : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, f (x ∘ Equiv.swap i j) = -f x)
    {N : ℝ} (hN : 0 < N) (hle : ∫ z, φ z^2 ≤ N) : ∑ i ∈ I, Sf φ f i ≤ N * ∫ x, ‖f x‖^2 := by
  have cv := cont_vf hf hφ hφc
  have z := vf_zero hR0 hfR hφR
  set S := ∑ i ∈ I, Sf φ f i
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => by positivity
  set w : Pos (n+1) → ℂ := fun x => ∑ i ∈ I, vf φ f i x with hw
  have cw : Continuous w := continuous_finsetSum _ fun i _ => cv i
  have zw : ∀ x, R < ‖x‖ → w x = 0 := fun x hx => Finset.sum_eq_zero fun i _ => z i x hx
  have iv := fun a b ca cb ha => int_vv hf hφ hφc hR0 hfR hφR a b ca cb ha
  have e1 : ∫ x, ⟪f x, w x⟫ = S := by
    simp only [hw, inner_sum]
    rw [integral_finsetSum _ fun i _ => iv _ _ hf (cv i) hfR]
    exact Finset.sum_congr rfl fun i _ => fv hf hφ hφc hR0 hfR hφR i
  have e2 : ∫ x, ⟪w x, w x⟫ = (∫ z, φ z^2) * S := by
    have h0 : ∀ x, ⟪w x, w x⟫ = ∑ i ∈ I, ∑ j ∈ I, ⟪vf φ f i x, vf φ f j x⟫ := by
      intro x; simp only [hw]; rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_sum]
    simp_rw [h0]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iv _ _ (cv i) (cv j) (z i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j _ => iv _ _ (cv i) (cv j) (z i), Finset.sum_eq_single i]
    · exact vv hf hφ hφc hR0 hfR hφR i
    · intro j hj hji
      exact vw hf hφ hφc hR0 hfR hφR hji.symm (anti i hi j hj hji.symm)
    · intro h; exact absurd hi h
  have key : 0 ≤ ∫ x, ‖f x - (N⁻¹ : ℝ) • w x‖^2 := integral_nonneg fun _ => by positivity
  have e3 : ∫ x, ‖f x - (N⁻¹ : ℝ) • w x‖^2 = (∫ x, ‖f x‖^2) - 2 * N⁻¹ * S + (N⁻¹)^2 * ((∫ z, φ z^2) * S) := by
    have : ∀ x, ‖f x - (N⁻¹ : ℝ) • w x‖^2 = ⟪f x, f x⟫ - 2 * N⁻¹ * ⟪f x, w x⟫ + (N⁻¹)^2 * ⟪w x, w x⟫ := by
      intro x
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [this]
    have i12 : Integrable (fun x => ⟪f x, f x⟫ - 2 * N⁻¹ * ⟪f x, w x⟫) := (iv _ _ hf hf hfR).sub ((iv _ _ hf cw hfR).const_mul _)
    rw [integral_add i12 ((iv _ _ cw cw zw).const_mul _),
      integral_sub (iv _ _ hf hf hfR) ((iv _ _ hf cw hfR).const_mul _), integral_const_mul, integral_const_mul, e1, e2]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [e3] at key
  have h1 : (N⁻¹)^2 * ((∫ z, φ z^2) * S) ≤ (N⁻¹)^2 * (N * S) := by gcongr
  have h2 : (N⁻¹)^2 * (N * S) = N⁻¹ * S := by field_simp
  have h3 : N⁻¹ * S ≤ ∫ x, ‖f x‖^2 := by linarith
  rwa [inv_mul_le_iff₀ hN] at h3
end
end HeFour
end

section
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace
namespace HeFour
open IonLieb (Pos ins kin e)

lemma cs_of {X Y Z : Type*} [TopologicalSpace X] [T2Space X] [Zero Y] [Zero Z] {f : X → Y} (hc : HasCompactSupport f) {g : X → Z}
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.intro hc fun x hx => h x (image_eq_zero_of_notMem_tsupport hx)
lemma int_Mh (h : E3 → ℝ) (c1 : Continuous h) (c2 : HasCompactSupport h) : Integrable (fun y : E3 => (M0 ‖y‖ * h y)^2) := by
  have cM : Continuous (fun y : E3 => M0 ‖y‖) := cont_M0.comp continuous_norm
  have c : Continuous (fun y : E3 => (M0 ‖y‖ * h y)^2) := (cM.mul c1).pow 2
  have s : HasCompactSupport (fun y : E3 => (M0 ‖y‖ * h y)^2) := cs_of c2 fun x hx => by simp [hx]
  exact c.integrable_of_hasCompactSupport s
lemma int_Mu (u : E3 → ℂ) (c1 : Continuous u) (c2 : HasCompactSupport u) : Integrable (fun x : E3 => M0 ‖x‖ • u x) := by
  have cM : Continuous (fun y : E3 => M0 ‖y‖) := cont_M0.comp continuous_norm
  have c : Continuous (fun x : E3 => M0 ‖x‖ • u x) := cM.smul c1
  have s : HasCompactSupport (fun x : E3 => M0 ‖x‖ • u x) := cs_of c2 fun x hx => by simp [hx]
  exact c.integrable_of_hasCompactSupport s

lemma star_ints {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    Integrable (fun x : E3 => (‖x‖^2+2)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) ∧
    Integrable (fun x : E3 => (qR ‖x‖ + 4.02/‖x‖ + 3/2) * v x^2) ∧ Integrable (fun x : E3 => M0 ‖x‖ * v x) := by
  have cfd := hv.continuous_fderiv (by norm_num)
  have cv := hv.continuous
  have hv2 : HasCompactSupport (fun x => v x ^2) := hvc.comp_left (g := fun t : ℝ => t^2) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have cS : Continuous (fun x : E3 => ∑ α, (fderiv ℝ v x (bv α))^2) :=
      continuous_finsetSum _ fun α _ => (cfd.clm_apply continuous_const).pow 2
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro hvc fun x hx => ?_
    have : fderiv ℝ v x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
    simp [this]
  · have I2 : Integrable (fun x : E3 => (qR ‖x‖ + 3/2) * v x^2) :=
      Continuous.integrable_of_hasCompactSupport ((cont_qn.add continuous_const).mul (cv.pow 2)) hv2.mul_left
    have I3 := (int_inv (cv.pow 2) hv2).const_mul 4.02
    refine (I2.add I3).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.pow_apply]; ring
  · exact Continuous.integrable_of_hasCompactSupport ((cont_M0.comp continuous_norm).mul cv) hvc.mul_left

lemma comb {A1 B1 A2 B2 P Q : ℝ} (h1 : 0 ≤ A1 - B1 + 3/2 * P) (h2 : 0 ≤ A2 - B2 + 3/2 * Q) :
    B1 + B2 ≤ A1 + A2 + 3/2 * (P + Q) := by linarith

section
variable {u : E3 → ℂ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
include hu hc
/-- the gap inequality for complex functions -/
lemma starC : ∫ x : E3, (qR ‖x‖ + 4.02/‖x‖ + 3/2) * ‖u x‖^2 ≤
    (∫ x : E3, (‖x‖^2+2)/2 * (∑ α, ‖fderiv ℝ u x (bv α)‖^2)) + 3/2 * (‖∫ x : E3, M0 ‖x‖ • u x‖^2 / NN) := by
  set v : E3 → ℝ := fun x => (u x).re with hv
  set w : E3 → ℝ := fun x => (u x).im with hw
  have sv : ContDiff ℝ 1 v := Complex.reCLM.contDiff.comp hu
  have sw : ContDiff ℝ 1 w := Complex.imCLM.contDiff.comp hu
  have cv : HasCompactSupport v := hc.comp_left (g := Complex.re) rfl
  have cw : HasCompactSupport w := hc.comp_left (g := Complex.im) rfl
  have dv : ∀ x y, fderiv ℝ v x y = (fderiv ℝ u x y).re := by
    intro x y
    have h : HasFDerivAt v _ x := Complex.reCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
    rw [h.fderiv]; rfl
  have dw : ∀ x y, fderiv ℝ w x y = (fderiv ℝ u x y).im := by
    intro x y
    have h : HasFDerivAt w _ x := Complex.imCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
    rw [h.fderiv]; rfl
  have nsq : ∀ z : ℂ, ‖z‖^2 = z.re^2 + z.im^2 := fun z => by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨a1, a2, a3⟩ := star_ints sv cv
  obtain ⟨b1, b2, b3⟩ := star_ints sw cw
  have s1 := star sv cv
  have s2 := star sw cw
  rw [integral_sub a1 a2] at s1
  rw [integral_sub b1 b2] at s2
  have e1 : ∫ x : E3, (‖x‖^2+2)/2 * (∑ α, ‖fderiv ℝ u x (bv α)‖^2) =
      (∫ x : E3, (‖x‖^2+2)/2 * (∑ α, (fderiv ℝ v x (bv α))^2)) + ∫ x : E3, (‖x‖^2+2)/2 * (∑ α, (fderiv ℝ w x (bv α))^2) := by
    rw [← integral_add a1 b1]; congr 1; ext x
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun α _ => by rw [nsq, dv, dw]
  have e2 : ∫ x : E3, (qR ‖x‖ + 4.02/‖x‖ + 3/2) * ‖u x‖^2 =
      (∫ x : E3, (qR ‖x‖ + 4.02/‖x‖ + 3/2) * v x^2) + ∫ x : E3, (qR ‖x‖ + 4.02/‖x‖ + 3/2) * w x^2 := by
    rw [← integral_add a2 b2]; congr 1; ext x; rw [nsq]; ring
  have iu := int_Mu u hu.continuous hc
  have e3 : ‖∫ x : E3, M0 ‖x‖ • u x‖^2 = (∫ x : E3, M0 ‖x‖ * v x)^2 + (∫ x : E3, M0 ‖x‖ * w x)^2 := by
    rw [nsq]
    have r1 : (∫ x : E3, M0 ‖x‖ • u x).re = ∫ x : E3, M0 ‖x‖ * v x := by
      have := Complex.reCLM.integral_comp_comm iu
      simp only [Complex.reCLM_apply, Complex.smul_re, smul_eq_mul] at this
      exact this.symm
    have r2 : (∫ x : E3, M0 ‖x‖ • u x).im = ∫ x : E3, M0 ‖x‖ * w x := by
      have := Complex.imCLM.integral_comp_comm iu
      simp only [Complex.imCLM_apply, Complex.smul_im, smul_eq_mul] at this
      exact this.symm
    rw [r1, r2]
  rw [e1, e2, e3, add_div]
  exact comb s1 s2
end

section
variable {n : ℕ} {f : Pos (n+1) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)

lemma insy_eq (i : Fin (n+1)) (x : Pos n) (y : E3) : ins i y x = ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => IonLieb.E3) i y + ins i 0 x := by
  funext k
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [ins]
  · simp [ins, Fin.succAbove_ne i l]
lemma sm_insy (i : Fin (n+1)) (x : Pos n) : ContDiff ℝ 1 (fun y : E3 => ins i y x) := by
  rw [funext (insy_eq i x)]; exact (ContinuousLinearMap.contDiff _).add contDiff_const
include hf in
lemma fd_insy (i : Fin (n+1)) (x : Pos n) (y : E3) (α : Fin 3) :
    fderiv ℝ (fun y : E3 => f (ins i y x)) y (bv α) = fderiv ℝ f (ins i y x) (e i α) := by
  have h1 : HasFDerivAt (fun y : E3 => ins i y x) (ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => IonLieb.E3) i) y := by
    rw [funext (insy_eq i x)]; exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  have h2 : HasFDerivAt (fun y : E3 => f (ins i y x)) _ y := (hf.differentiable (by norm_num) (ins i y x)).hasFDerivAt.comp y h1
  rw [h2.fderiv]; rfl
include hc in
lemma cs_insy (i : Fin (n+1)) (x : Pos n) : HasCompactSupport (fun y : E3 => f (ins i y x)) := by
  refine hc.comp_isClosedEmbedding (g := fun y : E3 => ins i y x) ?_
  exact Function.LeftInverse.isClosedEmbedding (f := fun z : Pos (n+1) => z i) (fun y => by simp [ins]) (by fun_prop) (cont_insy i x)

lemma fub_int {F : Pos (n+1) → ℝ} (hF : Integrable F) (i : Fin (n+1)) : Integrable (fun x : Pos n => ∫ y : E3, F (ins i y x)) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E3) i).symm
  have hi : Integrable (fun p : E3 × Pos n => F (ins i p.1 p.2)) (volume.prod volume) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  exact hi.integral_prod_right

lemma bump_ex (R : ℝ) (hR : 0 ≤ R) : ∃ h : E3 → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ y, 0 ≤ h y ∧ h y ≤ 1) ∧
    (∀ y, ‖y‖ ≤ R → h y = 1) ∧ (∀ y, R + 2 < ‖y‖ → h y = 0) := by
  let h : ContDiffBump (0 : E3) := ⟨R+1, R+2, by linarith, by linarith⟩
  refine ⟨h, h.continuous, h.hasCompactSupport, fun y => ⟨h.nonneg, h.le_one⟩, fun y hy => h.one_of_mem_closedBall ?_, fun y hy => h.zero_of_le_dist ?_⟩
  · rw [mem_closedBall_zero_iff]; exact hy.trans (by show R ≤ R + 1; linarith)
  · rw [dist_zero_right]; exact hy.le

lemma ph_exists (R : ℝ) (hR : 0 ≤ R) : ∃ (φ : E3 → ℝ), Continuous φ ∧ HasCompactSupport φ ∧
    (∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖) ∧ (∀ y, R + 2 < ‖y‖ → φ y = 0) ∧ ∫ y, φ y^2 ≤ NN := by
  obtain ⟨h, c1, c2, c3, c4, c5⟩ := bump_ex R hR
  have cM : Continuous (fun y : E3 => M0 ‖y‖) := cont_M0.comp continuous_norm
  have cp : Continuous (fun y : E3 => M0 ‖y‖ * h y) := cM.mul c1
  have sp : HasCompactSupport (fun y : E3 => M0 ‖y‖ * h y) := cs_of c2 fun x hx => by simp [hx]
  refine ⟨fun y => M0 ‖y‖ * h y, cp, sp, fun y hy => by simp only [c4 y hy, mul_one], fun y hy => by simp only [c5 y hy, mul_zero], ?_⟩
  unfold NN
  have i1 := int_Mh h c1 c2
  refine integral_mono i1 int_M0 fun y => ?_
  obtain ⟨h0, h1⟩ := c3 y
  have : h y^2 ≤ 1 := by nlinarith
  have := mul_le_mul_of_nonneg_left this (sq_nonneg (M0 ‖y‖))
  calc (M0 ‖y‖ * h y)^2 = M0 ‖y‖^2 * h y^2 := by ring
    _ ≤ M0 ‖y‖^2 := by linarith

include hf hc in
/-- the gap inequality in the `i`-th electron -/
lemma kin_slice (i : Fin (n+1)) {φ : E3 → ℝ} {R : ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hfR : ∀ x, R < ‖x‖ → f x = 0) (hφM : ∀ y, ‖y‖ ≤ R → φ y = M0 ‖y‖) :
    ∫ x : Pos (n+1), (qR ‖x i‖ + 4.02/‖x i‖ + 3/2) * ‖f x‖^2 ≤
      (∫ x : Pos (n+1), (‖x i‖^2+2)/2 * kin i f x) + 3/2 * (Sf φ f i / NN) := by
  have cn : Continuous (fun x : Pos (n+1) => ‖x i‖) := (continuous_apply i).norm
  have J1 : Integrable (fun x : Pos (n+1) => (‖x i‖^2+2)/2 * kin i f x) := by
    refine IonLieb.int_cc (((cn.pow 2).add continuous_const |>.div_const 2).mul (IonLieb.continuous_kin i hf)) (IonLieb.cs_kin i hc).mul_left
  have J2 : Integrable (fun x : Pos (n+1) => (qR ‖x i‖ + 4.02/‖x i‖ + 3/2) * ‖f x‖^2) := by
    have cq : Continuous (fun x : Pos (n+1) => qR ‖x i‖) := cont_qn.comp (continuous_apply i)
    have a : Integrable (fun x : Pos (n+1) => (qR ‖x i‖ + 3/2) * ‖f x‖^2) :=
      IonLieb.int_cc ((cq.add continuous_const).mul (hf.continuous.norm.pow 2)) (IonLieb.cs_normsq hc).mul_left
    refine (a.add ((IonLieb.int_nuc hf hc i).const_mul 4.02)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have cA := cont_Af hf.continuous hφ hφc i
  have J3 : Integrable (fun x : Pos n => ‖∫ z, φ z • f (ins i z x)‖^2) := by
    have c1 : Continuous (fun x : Pos n => ∫ z, φ z • f (ins i z x)) := by
      have : (fun x : Pos n => ∫ z, φ z • f (ins i z x)) = fun x => Af φ f i (ins i 0 x) := by funext x; rw [Af_ins]
      rw [this]; exact cA.comp (IonLieb.continuous_ins i 0)
    refine IonLieb.int_cc (c1.norm.pow 2) (HasCompactSupport.intro (isCompact_closedBall (0 : Pos n) (max R 0)) fun x hx => ?_)
    have hx : max R 0 < ‖x‖ := by simpa using hx
    have : ∀ z, f (ins i z x) = 0 := by
      intro z; apply hfR
      refine (le_max_left R 0).trans_lt (hx.trans_le ?_)
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
      have := norm_le_pi_norm (ins i z x) (i.succAbove k)
      simpa [ins] using this
    simp [this]
  have key : ∀ x : Pos n, ∫ y : E3, (qR ‖y‖ + 4.02/‖y‖ + 3/2) * ‖f (ins i y x)‖^2 ≤
      (∫ y : E3, (‖y‖^2+2)/2 * kin i f (ins i y x)) + 3/2 * (‖∫ z, φ z • f (ins i z x)‖^2 / NN) := by
    intro x
    have h := starC (hf.comp (sm_insy i x)) (cs_insy hc i x)
    simp only [Function.comp] at h
    have e1 : ∫ y : E3, M0 ‖y‖ • f (ins i y x) = ∫ z, φ z • f (ins i z x) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      by_cases hy : ‖y‖ ≤ R
      · rw [hφM y hy]
      · have : f (ins i y x) = 0 := by
          apply hfR
          refine (not_le.1 hy).trans_le ?_
          have := norm_le_pi_norm (ins i y x) i
          simpa [ins] using this
        rw [this, smul_zero, smul_zero]
    rw [e1] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [kin]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    have := fd_insy hf i x y α
    exact congrArg (fun z : ℂ => ‖z‖^2) this
  have ii : ∀ y x, ins i y x i = y := fun y x => by simp [ins]
  rw [fub J2 i, fub J1 i]
  unfold Sf
  have k1 := fub_int J2 i
  have k2 := fub_int J1 i
  simp only [ii] at k1 k2 ⊢
  rw [← integral_div, ← integral_const_mul, ← integral_add k2 ((J3.div_const _).const_mul _)]
  exact integral_mono k1 (k2.add ((J3.div_const _).const_mul _)) key
end
end HeFour
end

section
open scoped RealInnerProductSpace
namespace HeFour
open IonLieb (Pos pot ri)

/-- the smooth symmetric multiplier `1 / ∑ 1/(r_i² + 1/20)` -/
noncomputable def Ph {N : ℕ} (x : Pos N) : ℝ := (∑ i, (‖x i‖^2 + 1/20)⁻¹)⁻¹
noncomputable def Phz (x : Pos 4) : ℝ := (∑ i, (‖x i‖^2)⁻¹)⁻¹

lemma geom (x : Pos 4) (h0 : ∀ i, x i ≠ 0) (hd : ∀ i j, i ≠ j → x i ≠ x j) (h1 : ‖x 0‖ ≤ ‖x 1‖) (h2 : ‖x 1‖ ≤ ‖x 2‖) (h3 : ‖x 2‖ ≤ ‖x 3‖) :
    Cfg ‖x 0‖ ‖x 1‖ ‖x 2‖ ‖x 3‖ (dist (x 0) (x 1)) (dist (x 0) (x 2)) (dist (x 0) (x 3)) (dist (x 1) (x 2)) (dist (x 1) (x 3)) (dist (x 2) (x 3)) where
  p1 := norm_pos_iff.2 (h0 0)
  h12 := h1
  h23 := h2
  h34 := h3
  a0 := dist_pos.2 (hd _ _ (by decide))
  b0 := dist_pos.2 (hd _ _ (by decide))
  c0 := dist_pos.2 (hd _ _ (by decide))
  d0 := dist_pos.2 (hd _ _ (by decide))
  e0 := dist_pos.2 (hd _ _ (by decide))
  f0 := dist_pos.2 (hd _ _ (by decide))
  ker := fun a b c d ha hb hc hd => by
    have k : 0 ≤ ‖a • x 0 + b • x 1 + c • x 2 + d • x 3‖^2 := sq_nonneg _
    have e : ‖a • x 0 + b • x 1 + c • x 2 + d • x 3‖^2 = a^2*‖x 0‖^2 + b^2*‖x 1‖^2 + c^2*‖x 2‖^2 + d^2*‖x 3‖^2
        + 2*(a*b*⟪x 0, x 1⟫ + a*c*⟪x 0, x 2⟫ + a*d*⟪x 0, x 3⟫ + b*c*⟪x 1, x 2⟫ + b*d*⟪x 1, x 3⟫ + c*d*⟪x 2, x 3⟫) := by
      simp only [norm_add_sq_real, inner_add_left, inner_smul_left, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, conj_trivial]
      ring
    rw [e] at k
    simp only [dist_eq_norm, norm_sub_sq_real]
    nlinarith

lemma Ph_ge {x : Pos 4} (h0 : ∀ i, x i ≠ 0) : Phz x ≤ Ph x ∧ Ph x ≤ Phz x + 1/20 := by
  have p : ∀ i, 0 < ‖x i‖^2 := fun i => by have := norm_pos_iff.2 (h0 i); positivity
  have s1 : 0 < ∑ i, (‖x i‖^2 + 1/20)⁻¹ := Finset.sum_pos (fun i _ => by have := p i; positivity) ⟨0, Finset.mem_univ _⟩
  have s2 : 0 < ∑ i, (‖x i‖^2)⁻¹ := Finset.sum_pos (fun i _ => by have := p i; positivity) ⟨0, Finset.mem_univ _⟩
  constructor
  · unfold Ph Phz
    refine inv_anti₀ s1 (Finset.sum_le_sum fun i _ => ?_)
    have := p i
    exact inv_anti₀ this (by linarith)
  · set t := Ph x with ht
    have tp : 0 < t := inv_pos.2 s1
    have hz : 0 < Phz x := inv_pos.2 s2
    by_cases h : t ≤ 1/20
    · linarith
    · push Not at h
      have hlt : ∀ i, t ≤ ‖x i‖^2 + 1/20 := by
        intro i
        have : (‖x i‖^2 + 1/20)⁻¹ ≤ ∑ j, (‖x j‖^2 + 1/20)⁻¹ :=
          Finset.single_le_sum (f := fun j => (‖x j‖^2 + 1/20)⁻¹) (fun j _ => by have := p j; positivity) (Finset.mem_univ i)
        have h2 := p i
        have h3 := inv_anti₀ (by positivity) this
        rwa [inv_inv] at h3
      have : ∑ i, (‖x i‖^2)⁻¹ ≤ (t - 1/20)⁻¹ := by
        have h1 : ∀ i, (‖x i‖^2)⁻¹ ≤ (‖x i‖^2 + 1/20)⁻¹ * (t / (t - 1/20)) := by
          intro i
          have h2 := p i
          have h3 := hlt i
          have h4 : 0 < t - 1/20 := by linarith
          rw [← one_div, ← one_div, div_mul_div_comm, one_mul, div_le_div_iff₀ h2 (by positivity)]
          nlinarith
        calc _ ≤ ∑ i, (‖x i‖^2 + 1/20)⁻¹ * (t / (t - 1/20)) := Finset.sum_le_sum fun i _ => h1 i
          _ = t⁻¹ * (t / (t - 1/20)) := by rw [← Finset.sum_mul, ht, Ph, inv_inv]
          _ = _ := by field_simp
      have h5 := inv_anti₀ s2 this
      rw [inv_inv] at h5
      have h6 : t - 1/20 ≤ Phz x := h5
      linarith

/-- the total potential, a symmetric function of the positions -/
noncomputable def Tot (x : Pos 4) : ℝ :=
  (2 + Phz x/5) * (∑ i, ∑ j, 1/dist (x i) (x j)) / 2 + (∑ i, ∑ j, ‖x i‖^2 * (1/dist (x i) (x j))) - 2 * ∑ i, ‖x i‖
    + ∑ i, qR ‖x i‖ + Phz x/5 * (2.745 - 2 * ∑ i, 1/‖x i‖) + 2.39

lemma Tot_perm (σ : Equiv.Perm (Fin 4)) (x : Pos 4) : Tot (x ∘ σ) = Tot x := by
  have h1 : ∀ g : IonLieb.E3 → ℝ, ∑ i, g ((x ∘ σ) i) = ∑ i, g (x i) := fun g => Equiv.sum_comp σ (fun i => g (x i))
  have h2 : ∀ g : IonLieb.E3 → IonLieb.E3 → ℝ, ∑ i, ∑ j, g ((x ∘ σ) i) ((x ∘ σ) j) = ∑ i, ∑ j, g (x i) (x j) := by
    intro g
    rw [← Equiv.sum_comp σ (fun i => ∑ j, g (x i) (x j))]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => g (x (σ i)) (x j))
  have hP : Phz (x ∘ σ) = Phz x := by unfold Phz; rw [h1 (fun y => (‖y‖^2)⁻¹)]
  unfold Tot
  rw [hP, h2 (fun a b => 1/dist a b), h2 (fun a b => ‖a‖^2 * (1/dist a b)), h1 (fun a => ‖a‖), h1 (fun a => qR ‖a‖), h1 (fun a => 1/‖a‖)]

lemma Tot_sorted (x : Pos 4) (h0 : ∀ i, x i ≠ 0) (hd : ∀ i j, i ≠ j → x i ≠ x j) (h1 : ‖x 0‖ ≤ ‖x 1‖) (h2 : ‖x 1‖ ≤ ‖x 2‖) (h3 : ‖x 2‖ ≤ ‖x 3‖) :
    0.01 ≤ Tot x := by
  refine (pot_ge (geom x h0 hd h1 h2 h3)).trans (le_of_eq ?_)
  have eF : Fi ‖x 0‖ ‖x 1‖ ‖x 2‖ ‖x 3‖ = Phz x := by
    unfold Fi Phz; simp only [Fin.sum_univ_four, one_div]
  unfold Pot Tot Bi
  rw [eF]
  simp only [Fin.sum_univ_four, dist_self, div_zero, mul_zero]
  rw [dist_comm (x 1) (x 0), dist_comm (x 2) (x 0), dist_comm (x 3) (x 0), dist_comm (x 2) (x 1), dist_comm (x 3) (x 1), dist_comm (x 3) (x 2)]
  ring

lemma Tot_ge (x : Pos 4) (h0 : ∀ i, x i ≠ 0) (hd : ∀ i j, i ≠ j → x i ≠ x j) : 0.01 ≤ Tot x := by
  set σ := Tuple.sort (fun i => ‖x i‖)
  have hm : Monotone ((fun i => ‖x i‖) ∘ σ) := Tuple.monotone_sort _
  rw [← Tot_perm σ x]
  exact Tot_sorted (x ∘ σ) (fun i => h0 _) (fun i j hij => hd _ _ (fun h => hij (σ.injective h)))
    (hm (by decide : (0:Fin 4) ≤ 1)) (hm (by decide : (1:Fin 4) ≤ 2)) (hm (by decide : (2:Fin 4) ≤ 3))

/-- the pointwise inequality in the form used below -/
theorem pt_ineq (x : Pos 4) (h0 : ∀ i, x i ≠ 0) (hd : ∀ i j, i ≠ j → x i ≠ x j) :
    0.01 ≤ 2 * pot 2 x + ∑ i, ‖x i‖^2 * ri (n := 3) 2 i x + Ph x/5 * pot 2 x + ∑ i, (qR ‖x i‖ + 4.02/‖x i‖) - 3.1 + 2.745 * (2 + Ph x/5) := by
  have key := Tot_ge x h0 hd
  obtain ⟨p1, p2⟩ := Ph_ge h0
  have two : 2 * (∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) = ∑ i, ∑ j, 1 / dist (x i) (x j) := by
    simp only [Fin.sum_univ_four, dist_self, div_zero]
    rw [dist_comm (x 1) (x 0), dist_comm (x 2) (x 0), dist_comm (x 3) (x 0), dist_comm (x 2) (x 1), dist_comm (x 3) (x 1), dist_comm (x 3) (x 2)]
    simp [show ¬((3:Fin 4) < 2) by decide, show ¬((3:Fin 4) < 1) by decide, show ¬((2:Fin 4) < 1) by decide, show ((2:Fin 4) < 3) by decide,
      show ((1:Fin 4) < 3) by decide, show ((1:Fin 4) < 2) by decide]
    ring
  have ep : pot 2 x = -2 * ∑ i, 1/‖x i‖ + (∑ i, ∑ j, 1 / dist (x i) (x j))/2 := by
    unfold pot; rw [← two, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have er : ∑ i, ‖x i‖^2 * ri (n := 3) 2 i x = -2 * ∑ i, ‖x i‖ + ∑ i, ∑ j, ‖x i‖^2 * (1/dist (x i) (x j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ri
    have : 0 < ‖x i‖ := norm_pos_iff.2 (h0 i)
    rw [mul_add, Finset.mul_sum]; congr 1
    field_simp
  have eq2 : ∑ i, (qR ‖x i‖ + 4.02/‖x i‖) = ∑ i, qR ‖x i‖ + 4.02 * ∑ i, 1/‖x i‖ := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [ep, er, eq2]
  unfold Tot at key
  set B := ∑ i, 1/‖x i‖
  set D := ∑ i, ∑ j, 1 / dist (x i) (x j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have k1 := mul_nonneg (sub_nonneg.2 p1) hD
  have k2 := mul_nonneg (sub_nonneg.2 p2) hB
  norm_num at key ⊢
  nlinarith
end HeFour
end

section
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace
namespace HeFour
open IonLieb (Pos Spin Good ins kin e ed pot ri edr mass en gradSq)

noncomputable def sP {N : ℕ} (x : Pos N) (i : Fin N) : ℝ := ‖x i‖^2 + 1/20
lemma sP_pos {N : ℕ} (x : Pos N) (i : Fin N) : 0 < sP x i := by unfold sP; positivity
/-- the multiplier -/
noncomputable def Wt {N : ℕ} (x : Pos N) : ℝ := 2 + ∑ i, ‖x i‖^2 + Ph x/5

section
variable {n : ℕ}
lemma Ph_pos (x : Pos (n+1)) : 0 < Ph x :=
  inv_pos.2 (Finset.sum_pos (fun i _ => inv_pos.2 (sP_pos x i)) ⟨0, Finset.mem_univ _⟩)
lemma dn2 (i : Fin (n+1)) (x : Pos (n+1)) : HasFDerivAt (fun x : Pos (n+1) => ‖x i‖^2)
    ((2 • (innerSL ℝ (x i))).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => IonLieb.E3) i)) x := by
  have h1 : HasFDerivAt (fun y : IonLieb.E3 => ‖y‖^2) (2 • (innerSL ℝ (x i))) (x i) := (hasStrictFDerivAt_norm_sq (x i)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Pos (n+1) => x i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => IonLieb.E3) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => IonLieb.E3) i).hasFDerivAt
  exact h1.comp x h2
lemma sum_pos' (x : Pos (n+1)) : 0 < ∑ i, (‖x i‖^2 + 1/20)⁻¹ :=
  Finset.sum_pos (fun i _ => inv_pos.2 (sP_pos x i)) ⟨0, Finset.mem_univ _⟩
lemma in_e (x : Pos (n+1)) (i j : Fin (n+1)) (α : Fin 3) : ⟪x i, (e j α : Pos (n+1)) i⟫ = if i = j then (x i) α else 0 := by
  by_cases h : i = j
  · subst h; simp [e, EuclideanSpace.inner_single_right]
  · simp [e, Pi.single_apply, h]
lemma Ph_fd (x : Pos (n+1)) : ∃ L : Pos (n+1) →L[ℝ] ℝ, HasFDerivAt Ph L x ∧ ∀ j α, L (e j α) = 2 * Ph x^2 * (x j) α / (sP x j)^2 := by
  have h1 : ∀ i, HasFDerivAt (fun x : Pos (n+1) => (‖x i‖^2 + 1/20)⁻¹) _ x := fun i =>
    (hasDerivAt_inv (sP_pos x i).ne').comp_hasFDerivAt x ((dn2 i x).add_const (1/20))
  have h2 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h1 i
  have hs : 0 < ∑ i, (‖x i‖^2 + 1/20)⁻¹ := Finset.sum_pos (fun i _ => inv_pos.2 (sP_pos x i)) ⟨0, Finset.mem_univ _⟩
  have h3 := (hasDerivAt_inv hs.ne').comp_hasFDerivAt x h2
  refine ⟨_, h3, fun j α => ?_⟩
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, in_e]
  have es : ∀ c : Fin (n+1) → ℝ, ∑ i, c i * (2 * if i = j then (x i) α else 0) = c j * (2 * (x j) α) := fun c => by
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]; simp
  push_cast
  rw [es (fun i => -(sP x i ^ 2)⁻¹)]
  have h4 := (sP_pos x j).ne'
  have h5 := hs.ne'
  unfold Ph
  rw [inv_pow]
  generalize ∑ i, (‖x i‖^2 + 1/20)⁻¹ = S at h5 ⊢
  field_simp
lemma sm_n2 (i : Fin (n+1)) : ContDiff ℝ 1 (fun x : Pos (n+1) => ‖x i‖^2) := (contDiff_apply ℝ IonLieb.E3 i).norm_sq ℝ
lemma Ph_sm : ContDiff ℝ 1 (Ph : Pos (n+1) → ℝ) := by
  unfold Ph
  refine ContDiff.inv (ContDiff.sum fun i _ => ContDiff.inv ((sm_n2 i).add contDiff_const) fun x => (sP_pos x i).ne') fun x => ?_
  exact (Finset.sum_pos (fun i _ => inv_pos.2 (sP_pos x i)) ⟨0, Finset.mem_univ _⟩).ne'
lemma Wt_sm : ContDiff ℝ 1 (Wt : Pos (n+1) → ℝ) := by
  unfold Wt
  exact (contDiff_const.add (ContDiff.sum fun i _ => sm_n2 i)).add (Ph_sm.div_const 5)
lemma Wt_fd (x : Pos (n+1)) (j : Fin (n+1)) (α : Fin 3) :
    fderiv ℝ Wt x (e j α) = 2 * (x j) α + 2 * Ph x^2 * (x j) α / (sP x j)^2 / 5 := by
  obtain ⟨L, hL, hLe⟩ := Ph_fd x
  have h2 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => dn2 i x
  have h : HasFDerivAt Wt _ x := (h2.const_add 2).add (hL.mul_const (5⁻¹))
  rw [h.fderiv]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, in_e, hLe]
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [if_true]; push_cast; ring

lemma nsq3 (y : IonLieb.E3) : ∑ α, (y α)^2 = ‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun α _ => by simp

/-- the kinetic part of the `Φ`-weighted form -/
lemma Ph_kin (x : Pos (n+1)) (v : ℂ) (p : Fin (n+1) → Fin 3 → ℂ) :
    -(1/2) * ‖v‖^2 ≤ Ph x * ((∑ i, ∑ α, ‖p i α‖^2)/2) + (1/2) * ∑ i, ∑ α, (2 * Ph x^2 * (x i) α / (sP x i)^2) * ⟪v, p i α⟫ := by
  have hP := Ph_pos x
  set P := Ph x
  have t : ∀ i α, -(P^3 * ((x i) α)^2/(sP x i)^4 / 2) * ‖v‖^2 ≤ P * (‖p i α‖^2/2) + (1/2) * ((2 * P^2 * (x i) α / (sP x i)^2) * ⟪v, p i α⟫) := by
    intro i α
    have hs := sP_pos x i
    set c := P * (x i) α / (sP x i)^2 with hc
    have h1 : 0 ≤ ‖p i α + c • v‖^2 := sq_nonneg _
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    have h2 := mul_nonneg (by positivity : 0 ≤ P/2) h1
    have e1 : (1/2) * ((2 * P^2 * (x i) α / (sP x i)^2) * ⟪v, p i α⟫) = P * c * ⟪v, p i α⟫ := by rw [hc]; field_simp
    have e2 : P^3 * ((x i) α)^2/(sP x i)^4 / 2 = P/2 * c^2 := by rw [hc]; field_simp
    rw [e1, e2]; linarith
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => t i α
  have e3 : ∑ i, ∑ α, (P * (‖p i α‖^2/2) + (1/2) * ((2 * P^2 * (x i) α / (sP x i)^2) * ⟪v, p i α⟫)) =
      P * ((∑ i, ∑ α, ‖p i α‖^2)/2) + (1/2) * ∑ i, ∑ α, (2 * P^2 * (x i) α / (sP x i)^2) * ⟪v, p i α⟫ := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  rw [e3] at s1
  refine le_trans ?_ s1
  have e4 : ∑ i, ∑ α, -(P^3 * ((x i) α)^2/(sP x i)^4 / 2) * ‖v‖^2 = -(1/2) * (∑ i, P^3 * ‖x i‖^2/(sP x i)^4) * ‖v‖^2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsq3, ← Finset.sum_mul]; congr 1
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [e4]
  have k : ∑ i, P^3 * ‖x i‖^2/(sP x i)^4 ≤ 1 := by
    have q : ∀ i, P * (sP x i)⁻¹ ≤ 1 := by
      intro i
      have : (sP x i)⁻¹ ≤ ∑ j, (‖x j‖^2 + 1/20)⁻¹ :=
        Finset.single_le_sum (f := fun j => (‖x j‖^2 + 1/20)⁻¹) (fun j _ => (inv_pos.2 (sP_pos x j)).le) (Finset.mem_univ i)
      have h2 : P * ∑ j, (‖x j‖^2 + 1/20)⁻¹ = 1 := by
        simp only [P, Ph]; exact inv_mul_cancel₀ (sum_pos' x).ne'
      calc _ ≤ P * ∑ j, (‖x j‖^2 + 1/20)⁻¹ := by gcongr
        _ = 1 := h2
    have h2 : ∑ i, P * (sP x i)⁻¹ = 1 := by
      rw [← Finset.mul_sum]; simp only [P, Ph, sP]; exact inv_mul_cancel₀ (sum_pos' x).ne'
    rw [← h2]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs := sP_pos x i
    have hx : ‖x i‖^2 ≤ sP x i := by unfold sP; linarith
    have q0 : 0 ≤ P * (sP x i)⁻¹ := by positivity
    calc P^3 * ‖x i‖^2/(sP x i)^4 ≤ P^3 * sP x i/(sP x i)^4 := by gcongr
      _ = (P * (sP x i)⁻¹)^3 := by field_simp
      _ ≤ P * (sP x i)⁻¹ := by
        have := q i
        calc (P * (sP x i)⁻¹)^3 = (P * (sP x i)⁻¹) * (P * (sP x i)⁻¹)^2 := by ring
          _ ≤ (P * (sP x i)⁻¹) * 1 := by gcongr; nlinarith
          _ = _ := mul_one _
  nlinarith [sq_nonneg ‖v‖]

/-- the `W`-weighted energy density -/
noncomputable def wd (W : Pos (n+1) → ℝ) (f : Pos (n+1) → ℂ) (x : Pos (n+1)) : ℝ :=
  W x * ed 2 f x + (1/2) * ∑ i, ∑ α, fderiv ℝ W x (e i α) * ⟪f x, fderiv ℝ f x (e i α)⟫

/-- pointwise lower bound for the weighted energy density -/
lemma wd_ge (f : Pos (n+1) → ℂ) (x : Pos (n+1)) :
    ∑ i, (‖x i‖^2 + 2)/2 * kin i f x + ∑ i, ‖x i‖^2 * edr 2 i f x + ∑ i, ∑ α, (x i) α * ⟪f x, fderiv ℝ f x (e i α)⟫
      + (2 * pot 2 x + ∑ i, ‖x i‖^2 * ri 2 i x + Ph x/5 * pot 2 x - 0.1) * ‖f x‖^2 ≤ wd Wt f x := by
  have k := Ph_kin x (f x) (fun i α => fderiv ℝ f x (e i α))
  have e1 : wd Wt f x = 2 * ed 2 f x + ∑ i, (‖x i‖^2 * ed 2 f x) + ∑ i, ∑ α, (x i) α * ⟪f x, fderiv ℝ f x (e i α)⟫
      + (1/5) * (Ph x * ed 2 f x + (1/2) * ∑ i, ∑ α, (2 * Ph x^2 * (x i) α / (sP x i)^2) * ⟪f x, fderiv ℝ f x (e i α)⟫) := by
    unfold wd
    have : ∀ i α, fderiv ℝ Wt x (e i α) * ⟪f x, fderiv ℝ f x (e i α)⟫ = 2 * ((x i) α * ⟪f x, fderiv ℝ f x (e i α)⟫)
        + (1/5) * ((2 * Ph x^2 * (x i) α / (sP x i)^2) * ⟪f x, fderiv ℝ f x (e i α)⟫) := fun i α => by rw [Wt_fd]; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Wt, ← Finset.sum_mul]
    ring
  have e2 : ∀ i, ‖x i‖^2 * ed 2 f x = ‖x i‖^2 * edr 2 i f x + ‖x i‖^2/2 * kin i f x + ‖x i‖^2 * ri 2 i x * ‖f x‖^2 := fun i => by
    rw [IonLieb.ed_split 2 i]; ring
  have e3 : ed 2 f x = (∑ i, kin i f x)/2 + pot 2 x * ‖f x‖^2 := by unfold ed; rw [IonLieb.gradSq_eq]
  have e4 : ∑ i, (‖x i‖^2 + 2)/2 * kin i f x = ∑ i, ‖x i‖^2/2 * kin i f x + ∑ i, kin i f x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e5 : ∑ i, ‖x i‖^2 * ri 2 i x * ‖f x‖^2 = (∑ i, ‖x i‖^2 * ri 2 i x) * ‖f x‖^2 := by rw [Finset.sum_mul]
  rw [e1, Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_add_distrib, Finset.sum_add_distrib, e4, e5, e3]
  have k' : -(1/2) * ‖f x‖^2 ≤ Ph x * ((∑ i, kin i f x)/2) + (1/2) * ∑ i, ∑ α, (2 * Ph x^2 * (x i) α / (sP x i)^2) * ⟪f x, fderiv ℝ f x (e i α)⟫ := k
  norm_num at k' ⊢
  linarith
end
end HeFour
end

section
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace
namespace HeFour
open IonLieb (Pos Spin Good ins kin e ed pot ri edr mass en gradSq)

section
variable {n : ℕ} {f : Pos (n+1) → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)

/-- an integrable function supported in the support of `f` stays integrable after multiplication by a continuous one -/
lemma int_cm {g c : Pos (n+1) → ℝ} (hc : HasCompactSupport f) (hg : Integrable g) (h0 : ∀ x, x ∉ tsupport f → g x = 0) (hcc : Continuous c) :
    Integrable (fun x => c x * g x) := by
  obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn hcc.continuousOn
  have cm : Continuous (fun x => max (min (c x) C) (-C)) := (hcc.min continuous_const).max continuous_const
  have h1 : Integrable (fun x => max (min (c x) C) (-C) * g x) := by
    refine IonLieb.bdd_mul' hg cm (C := |C|) fun x => ?_
    rw [abs_le]
    constructor
    · exact (neg_le_neg (le_abs_self C)).trans (le_max_right _ _)
    · exact max_le ((min_le_right _ _).trans (le_abs_self C)) (neg_le_abs C)
  refine h1.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport f
  · have := hC x hx
    rw [Real.norm_eq_abs, abs_le] at this
    simp only [min_eq_left this.2, max_eq_left this.1]
  · simp only [h0 x hx, mul_zero]

include hf hc
lemma iq {c : Pos (n+1) → ℝ} (h : Continuous c) : Integrable (fun x => c x * ‖f x‖^2) :=
  IonLieb.int_cc (h.mul (hf.continuous.norm.pow 2)) (IonLieb.cs_normsq hc).mul_left
lemma ik (i : Fin (n+1)) {c : Pos (n+1) → ℝ} (h : Continuous c) : Integrable (fun x => c x * kin i f x) :=
  IonLieb.int_cc (h.mul (IonLieb.continuous_kin i hf)) (IonLieb.cs_kin i hc).mul_left
omit hc in
lemma off {x : Pos (n+1)} (h : x ∉ tsupport f) : f x = 0 ∧ fderiv ℝ f x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport h, IonLieb.fderiv_zero_off h⟩
lemma ig (j : Fin (n+1)) (α : Fin 3) {c : Pos (n+1) → ℝ} (h : Continuous c) :
    Integrable (fun x => c x * ⟪f x, fderiv ℝ f x (e j α)⟫) := by
  refine IonLieb.int_cc (h.mul (hf.continuous.inner (IonLieb.continuous_dir hf _))) (IonLieb.cs_of_zero hc fun x hx => ?_)
  rw [(off hf hx).1, inner_zero_left, mul_zero]
lemma cn2 (i : Fin (n+1)) : Continuous (fun x : Pos (n+1) => ‖x i‖^2) := (continuous_apply i).norm.pow 2

lemma ibp_x (i : Fin (n+1)) : ∫ x, ∑ α, (x i) α * ⟪f x, fderiv ℝ f x (e i α)⟫ = -(3/2) * ∫ x, ‖f x‖^2 := by
  have h := IonLieb.ibp_field (IonLieb.Up i) i (IonLieb.Up_e i) (fun _ => 1) (fun _ => 0) contDiff_const (fun x v => by simp) f hf hc
  simp only [mul_one, mul_zero, add_zero, IonLieb.Up_apply] at h
  rw [integral_const_mul] at h
  have e1 : ∫ x, ∑ α, (x i) α * (2 * ⟪f x, fderiv ℝ f x (e i α)⟫) = 2 * ∫ x, ∑ α, (x i) α * ⟪f x, fderiv ℝ f x (e i α)⟫ := by
    rw [← integral_const_mul]; congr 1; ext x; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  have h' : 3 * ∫ x, ‖f x‖^2 = -∫ x, ∑ α, (x i) α * (2 * ⟪f x, fderiv ℝ f x (e i α)⟫) := h
  rw [e1] at h'
  linarith
end

/-- **positivity of the weighted form** on antisymmetric four-electron functions -/
theorem posi {u : Spin 4 → Pos 4 → ℂ} (h : Good u) (hE : IonLieb.E 4 2 ≤ IonLieb.E 3 2) (hU : IonLieb.E 4 2 ≤ -2.745) :
    IonLieb.E 4 2 * (∑ s, ∫ x, Wt x * ‖u s x‖^2) + 0.01 * mass u ≤ ∑ s, ∫ x, wd Wt (u s) x := by
  -- a common radius
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ s x, x ∈ tsupport (u s) → ‖x‖ ≤ R := by
    have : ∀ s, ∃ r : ℝ, ∀ x ∈ tsupport (u s), ‖x‖ ≤ r := fun s => by
      obtain ⟨r, hr⟩ := (h.cs s).isCompact.isBounded.subset_closedBall 0
      exact ⟨r, fun x hx => by simpa using hr hx⟩
    choose r hr using this
    refine ⟨∑ s, |r s|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s x hx => (hr s x hx).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun s => |r s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  have hz : ∀ s x, R < ‖x‖ → u s x = 0 := fun s x hx => image_eq_zero_of_notMem_tsupport fun h' => absurd (hR s x h') (not_le.2 hx)
  obtain ⟨φ, cφ, sφ, φ1, φ2, φ3⟩ := ph_exists R hR0
  have cW : Continuous (Wt : Pos 4 → ℝ) := Wt_sm.continuous
  have cPh : Continuous (Ph : Pos 4 → ℝ) := Ph_sm.continuous
  -- the slices
  have sl : IonLieb.E 4 2 * ∑ s, ∑ i, ∫ x : Pos 4, ‖x i‖^2 * ‖u s x‖^2 ≤ ∑ s, ∑ i, ∫ x : Pos 4, ‖x i‖^2 * edr (n := 3) 2 i (u s) x := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun s i => ∫ x : Pos 4, ‖x i‖^2 * edr (n := 3) 2 i (u s) x), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have b := IonLieb.slice_bound (Z := 2) (by norm_num) h i (fun y => min (‖y‖^2) (R^2)) (by fun_prop) (fun y => by positivity) (C := R^2) (fun y => min_le_right _ _)
    have m1 : ∀ s, ∀ x : Pos 4, x ∈ tsupport (u s) → min (‖x i‖^2) (R^2) = ‖x i‖^2 := by
      intro s x hx
      have := (norm_le_pi_norm x i).trans (hR s x hx)
      exact min_eq_left (by gcongr)
    have e1 : ∀ s, ∫ x : Pos 4, min (‖x i‖^2) (R^2) * ‖u s x‖^2 = ∫ x : Pos 4, ‖x i‖^2 * ‖u s x‖^2 := by
      intro s; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport (u s)
      · simp only [m1 s x hx]
      · simp [(off (h.sm s) hx).1]
    have e2 : ∀ s, ∫ x : Pos 4, min (‖x i‖^2) (R^2) * edr (n := 3) 2 i (u s) x = ∫ x : Pos 4, ‖x i‖^2 * edr (n := 3) 2 i (u s) x := by
      intro s; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport (u s)
      · simp only [m1 s x hx]
      · simp [edr, kin, off (h.sm s) hx]
    simp only [e1, e2] at b
    refine le_trans ?_ b
    exact mul_le_mul_of_nonneg_right hE (Finset.sum_nonneg fun s _ => integral_nonneg fun x => by positivity)
  -- one spin configuration
  have one : ∀ s, (∑ i, ∫ x : Pos 4, ‖x i‖^2 * edr (n := 3) 2 i (u s) x) - IonLieb.E 4 2 * (∑ i, ∫ x : Pos 4, ‖x i‖^2 * ‖u s x‖^2)
      + IonLieb.E 4 2 * (∫ x, Wt x * ‖u s x‖^2) + 0.01 * ∫ x, ‖u s x‖^2 ≤ ∫ x, wd Wt (u s) x := by
    intro s
    set f := u s with hfd
    have hf : ContDiff ℝ 1 f := h.sm s
    have hc : HasCompactSupport f := h.cs s
    have N0 := NN_pos
    -- Pauli
    have spin : ∀ σ : Fin 2, ∑ i ∈ Finset.univ.filter (fun i => s i = σ), Sf φ f i ≤ NN * ∫ x, ‖f x‖^2 := by
      intro σ
      refine pauli (R := R + 2) hf.continuous cφ sφ (by linarith) (fun x hx => hz s x (by linarith)) φ2 _ ?_ N0 φ3
      intro i hi j hj hij x
      have hi := (Finset.mem_filter.1 hi).2
      have hj := (Finset.mem_filter.1 hj).2
      have a := h.anti (Equiv.swap i j) s x
      have : s ∘ Equiv.swap i j = s := by
        funext k
        simp only [Function.comp]
        by_cases h1 : k = i
        · subst h1; rw [Equiv.swap_apply_left, hi, hj]
        · by_cases h2 : k = j
          · subst h2; rw [Equiv.swap_apply_right, hi, hj]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [this, Equiv.Perm.sign_swap hij] at a
      rw [hfd, a]; simp
    have pau : ∑ i, Sf φ f i ≤ 2 * (NN * ∫ x, ‖f x‖^2) := by
      have : ∑ i, Sf φ f i = ∑ σ : Fin 2, ∑ i ∈ Finset.univ.filter (fun i => s i = σ), Sf φ f i :=
        (Finset.sum_fiberwise _ _ _).symm
      rw [this, Fin.sum_univ_two]
      linarith [spin 0, spin 1]
    have ks : ∑ i, ∫ x : Pos 4, (qR ‖x i‖ + 4.02/‖x i‖ + 3/2) * ‖f x‖^2 ≤ (∑ i, ∫ x : Pos 4, (‖x i‖^2+2)/2 * kin i f x) + 3 * ∫ x, ‖f x‖^2 := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => kin_slice hf hc i cφ sφ (hz s) φ1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at this
      refine this.trans (add_le_add le_rfl ?_)
      have h2 : (∑ i, Sf φ f i)/NN ≤ 2 * ∫ x, ‖f x‖^2 := by rw [div_le_iff₀ N0]; linarith
      linarith
    -- integrability
    have I0 := IonLieb.int_sq hf hc
    have I1 : ∀ i, Integrable (fun x : Pos 4 => (‖x i‖^2+2)/2 * kin i f x) := fun i => ik hf hc i ((((continuous_apply i).norm.pow 2).add continuous_const).div_const 2)
    have I2 : ∀ i, Integrable (fun x : Pos 4 => ‖x i‖^2 * edr (n := 3) 2 i f x) := fun i =>
      int_cm hc (IonLieb.int_edr 2 i hf hc) (fun x hx => by simp [edr, kin, off hf hx]) ((continuous_apply i).norm.pow 2)
    have I3 : ∀ i, Integrable (fun x : Pos 4 => ∑ α, (x i) α * ⟪f x, fderiv ℝ f x (e i α)⟫) := fun i =>
      integrable_finsetSum _ fun α _ => ig hf hc i α (by fun_prop)
    have Ip := IonLieb.int_pot hf hc 2
    have Ir : ∀ i, Integrable (fun x : Pos 4 => ‖x i‖^2 * (ri (n := 3) 2 i x * ‖f x‖^2)) := fun i =>
      int_cm hc (IonLieb.int_ri 2 i hf hc) (fun x hx => by simp [off hf hx]) ((continuous_apply i).norm.pow 2)
    have IP : Integrable (fun x : Pos 4 => Ph x * (pot 2 x * ‖f x‖^2)) := int_cm hc Ip (fun x hx => by simp [off hf hx]) cPh
    have I4 : Integrable (fun x : Pos 4 => (2 * pot 2 x + ∑ i, ‖x i‖^2 * ri (n := 3) 2 i x + Ph x/5 * pot 2 x - 0.1) * ‖f x‖^2) := by
      refine (((Ip.const_mul 2).add (integrable_finsetSum Finset.univ fun i _ => Ir i)).add (IP.const_mul (1/5)) |>.sub (I0.const_mul 0.1)).congr
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]
      have : ∑ i, ‖x i‖^2 * (ri (n := 3) 2 i x * ‖f x‖^2) = (∑ i, ‖x i‖^2 * ri (n := 3) 2 i x) * ‖f x‖^2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    have Iw : Integrable (wd Wt f) := by
      refine ((int_cm hc (IonLieb.int_ed hf hc 2) (fun x hx => IonLieb.ed_zero 2 hx) cW).add
        ((integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun α _ =>
          ig hf hc i α ((Wt_sm.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := e i α)))).const_mul (1/2)))
    have Iq : ∀ i, Integrable (fun x : Pos 4 => (qR ‖x i‖ + 4.02/‖x i‖ + 3/2) * ‖f x‖^2) := by
      intro i
      have a := iq hf hc (c := fun x : Pos 4 => qR ‖x i‖ + 3/2) ((cont_qn.comp (continuous_apply i)).add continuous_const)
      refine (a.add ((IonLieb.int_nuc hf hc i).const_mul 4.02)).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]; ring
    -- integrate the pointwise bound
    have low := integral_mono ((((integrable_finsetSum Finset.univ fun i _ => I1 i).add (integrable_finsetSum Finset.univ fun i _ => I2 i)).add
      (integrable_finsetSum Finset.univ fun i _ => I3 i)).add I4) Iw fun x => wd_ge f x
    rw [integral_add' (((integrable_finsetSum Finset.univ fun i _ => I1 i).add (integrable_finsetSum Finset.univ fun i _ => I2 i)).add
      (integrable_finsetSum Finset.univ fun i _ => I3 i)) I4, integral_add' ((integrable_finsetSum Finset.univ fun i _ => I1 i).add (integrable_finsetSum Finset.univ fun i _ => I2 i))
      (integrable_finsetSum Finset.univ fun i _ => I3 i), integral_add' (integrable_finsetSum Finset.univ fun i _ => I1 i) (integrable_finsetSum Finset.univ fun i _ => I2 i),
      integral_finsetSum _ fun i _ => I1 i, integral_finsetSum _ fun i _ => I2 i, integral_finsetSum _ fun i _ => I3 i] at low
    have e3 : ∑ i : Fin 4, ∫ x : Pos 4, ∑ α, (x i) α * ⟪f x, fderiv ℝ f x (e i α)⟫ = -6 * ∫ x, ‖f x‖^2 := by
      rw [Finset.sum_congr rfl fun i _ => ibp_x (n := 3) hf hc i]; simp; ring
    rw [e3] at low
    -- the potential
    have IW := iq hf hc (c := Wt) cW
    have In : ∀ i, Integrable (fun x : Pos 4 => ‖x i‖^2 * ‖f x‖^2) := fun i => iq hf hc ((continuous_apply i).norm.pow 2)
    have pw : IonLieb.E 4 2 * (∫ x, Wt x * ‖f x‖^2) - IonLieb.E 4 2 * (∑ i, ∫ x : Pos 4, ‖x i‖^2 * ‖f x‖^2) + 9.01 * ∫ x, ‖f x‖^2 ≤
        (∫ x : Pos 4, (2 * pot 2 x + ∑ i, ‖x i‖^2 * ri (n := 3) 2 i x + Ph x/5 * pot 2 x - 0.1) * ‖f x‖^2)
        + ∑ i, ∫ x : Pos 4, (qR ‖x i‖ + 4.02/‖x i‖ + 3/2) * ‖f x‖^2 := by
      have jn : Integrable (fun x : Pos 4 => ∑ i, ‖x i‖^2 * ‖f x‖^2) := integrable_finsetSum _ fun i _ => In i
      have jq : Integrable (fun x : Pos 4 => ∑ i, (qR ‖x i‖ + 4.02/‖x i‖ + 3/2) * ‖f x‖^2) := integrable_finsetSum _ fun i _ => Iq i
      have j1 : Integrable (fun x : Pos 4 => IonLieb.E 4 2 * (Wt x * ‖f x‖^2)) := IW.const_mul _
      have j2 : Integrable (fun x : Pos 4 => IonLieb.E 4 2 * ∑ i, ‖x i‖^2 * ‖f x‖^2) := jn.const_mul _
      have j3 : Integrable (fun x : Pos 4 => 9.01 * ‖f x‖^2) := I0.const_mul _
      have j4 : Integrable (fun x : Pos 4 => IonLieb.E 4 2 * (Wt x * ‖f x‖^2) - IonLieb.E 4 2 * ∑ i, ‖x i‖^2 * ‖f x‖^2) := j1.sub j2
      have j5 : Integrable (fun x : Pos 4 => IonLieb.E 4 2 * (Wt x * ‖f x‖^2) - IonLieb.E 4 2 * (∑ i, ‖x i‖^2 * ‖f x‖^2) + 9.01 * ‖f x‖^2) := j4.add j3
      have j6 : Integrable (fun x : Pos 4 => (2 * pot 2 x + ∑ i, ‖x i‖^2 * ri (n := 3) 2 i x + Ph x/5 * pot 2 x - 0.1) * ‖f x‖^2
        + ∑ i, (qR ‖x i‖ + 4.02/‖x i‖ + 3/2) * ‖f x‖^2) := I4.add jq
      have l1 : IonLieb.E 4 2 * (∫ x, Wt x * ‖f x‖^2) - IonLieb.E 4 2 * (∑ i, ∫ x : Pos 4, ‖x i‖^2 * ‖f x‖^2) + 9.01 * ∫ x, ‖f x‖^2 =
          ∫ x : Pos 4, (IonLieb.E 4 2 * (Wt x * ‖f x‖^2) - IonLieb.E 4 2 * (∑ i, ‖x i‖^2 * ‖f x‖^2) + 9.01 * ‖f x‖^2) := by
        rw [integral_add j4 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => In i]
      have l2 : (∫ x : Pos 4, (2 * pot 2 x + ∑ i, ‖x i‖^2 * ri (n := 3) 2 i x + Ph x/5 * pot 2 x - 0.1) * ‖f x‖^2)
        + ∑ i, ∫ x : Pos 4, (qR ‖x i‖ + 4.02/‖x i‖ + 3/2) * ‖f x‖^2 = ∫ x : Pos 4, ((2 * pot 2 x + ∑ i, ‖x i‖^2 * ri (n := 3) 2 i x + Ph x/5 * pot 2 x - 0.1) * ‖f x‖^2
        + ∑ i, (qR ‖x i‖ + 4.02/‖x i‖ + 3/2) * ‖f x‖^2) := by
        rw [integral_add I4 jq, integral_finsetSum _ fun i _ => Iq i]
      rw [l1, l2]
      refine integral_mono_ae j5 j6 ?_
      have an : ∀ᵐ x : Pos 4, ∀ i, x i ≠ 0 := ae_all_iff.2 fun i => IonLieb.ae_ne (IonLieb.Up i) i (IonLieb.Up_e i)
      filter_upwards [an, IonLieb.ae_distinct 4] with x h1 h2
      have pt := pt_ineq x h1 h2
      have hP := Ph_pos x
      have g1 : IonLieb.E 4 2 * (2 + Ph x/5) ≤ -2.745 * (2 + Ph x/5) := mul_le_mul_of_nonneg_right hU (by positivity)
      have g2 := mul_le_mul_of_nonneg_right (show IonLieb.E 4 2 * (2 + Ph x/5) + 0.01 ≤ 2 * pot 2 x + ∑ i, ‖x i‖^2 * ri (n := 3) 2 i x + Ph x/5 * pot 2 x + ∑ i, (qR ‖x i‖ + 4.02/‖x i‖) - 3.1 by linarith) (sq_nonneg ‖f x‖)
      simp only [Pi.add_apply, ← Finset.sum_mul, Finset.sum_add_distrib, Wt] at g2 ⊢
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num at g2 ⊢
      linarith
    linarith
  have tot := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => one s
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at tot
  have em : mass u = ∑ s, ∫ x, ‖u s x‖^2 := rfl
  rw [em]
  linarith
end HeFour
end

section
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace
namespace HeFour
open IonLieb (Pos Spin Good ins kin e ed pot ri edr mass en gradSq ww tt phi bb)

/-- the variational principle, tested with `√(1 - tΘ) ψ` -/
lemma vari {n : ℕ} {Θ : Pos (n+1) → ℝ} (sΘ : ContDiff ℝ 1 Θ) {K : ℝ} (h0 : ∀ x, 0 ≤ Θ x) (hK : ∀ x, Θ x ≤ K)
    (hd : ∀ x i α, |fderiv ℝ Θ x (e i α)| ≤ K) (hsym : ∀ (π : Equiv.Perm (Fin (n+1))) x, Θ (x ∘ π) = Θ x)
    {ψ : Spin (n+1) → Pos (n+1) → ℂ} (h : Good ψ) {t : ℝ} (ht : 0 ≤ t) (htK : t * K ≤ 1/2) :
    IonLieb.E (n+1) 2 * (mass ψ - t * ∑ s, ∫ x, Θ x * ‖ψ s x‖^2) ≤
      en 2 ψ - t * (∑ s, ∫ x, wd Θ (ψ s) x) + t^2 * (3*(n+1)/4*K^2) * mass ψ := by
  set G : Pos (n+1) → ℝ := fun x => 1 - t * Θ x with hG
  have Gge : ∀ x, 1/2 ≤ G x := fun x => by
    have := mul_le_mul_of_nonneg_left (hK x) ht
    simp only [hG]; linarith
  have Gp : ∀ x, 0 < G x := fun x => by linarith [Gge x]
  have sG : ContDiff ℝ 1 G := contDiff_const.sub (contDiff_const.mul sΘ)
  have dG : ∀ x v, fderiv ℝ G x v = -t * fderiv ℝ Θ x v := by
    intro x v
    have h1 : HasFDerivAt G _ x := ((sΘ.differentiable (by norm_num) x).hasFDerivAt.const_mul t).const_sub 1
    rw [h1.fderiv]; simp
  set u : Spin (n+1) → Pos (n+1) → ℂ := fun s x => √(G x) • ψ s x with hu
  have gu : Good u := by
    refine ⟨fun s => (sG.sqrt fun x => (Gp x).ne').smul (h.sm s), fun s => cs_of (h.cs s) fun x hx => by simp [hu, hx], fun π s x => ?_⟩
    have : G (x ∘ π) = G x := by simp only [hG, hsym]
    simp only [hu, this, h.anti]
    simp only [Complex.real_smul]; ring
  have cΘ := sΘ.continuous
  have dΘ : ∀ i α, Continuous (fun x => fderiv ℝ Θ x (e i α)) := fun i α => (sΘ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have I0 := fun s => IonLieb.int_sq (h.sm s) (h.cs s)
  have I1 := fun s => iq (h.sm s) (h.cs s) cΘ
  have Iw : ∀ s, Integrable (wd Θ (ψ s)) := fun s =>
    (int_cm (h.cs s) (IonLieb.int_ed (h.sm s) (h.cs s) 2) (fun x hx => IonLieb.ed_zero 2 hx) cΘ).add
      ((integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun α _ => ig (h.sm s) (h.cs s) i α (dΘ i α)).const_mul (1/2))
  have Ie := fun s => IonLieb.int_ed (h.sm s) (h.cs s) 2
  -- the pointwise bound
  have pw : ∀ s x, ed 2 (u s) x ≤ ed 2 (ψ s) x - t * wd Θ (ψ s) x + t^2 * (3*(n+1)/4*K^2) * ‖ψ s x‖^2 := by
    intro s x
    set f := ψ s
    have hD : ∀ i α, fderiv ℝ (u s) x (e i α) = √(G x) • fderiv ℝ f x (e i α) + ((-t * fderiv ℝ Θ x (e i α)) / (2 * √(G x))) • f x := by
      intro i α
      have h1 : HasFDerivAt (u s) _ x :=
        ((sG.differentiable (by norm_num) x).hasFDerivAt.sqrt (Gp x).ne').smul ((h.sm s).differentiable (by norm_num) x).hasFDerivAt
      rw [h1.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, dG, smul_eq_mul]
      congr 2
      field_simp
    have k1 : ∀ i α, ‖fderiv ℝ (u s) x (e i α)‖^2 ≤ G x * ‖fderiv ℝ f x (e i α)‖^2 - t * (fderiv ℝ Θ x (e i α) * ⟪f x, fderiv ℝ f x (e i α)⟫) + t^2/2 * K^2 * ‖f x‖^2 := by
      intro i α
      rw [hD]
      refine (IonLieb.var_alg (Gge x) _ _).trans ?_
      have : (fderiv ℝ Θ x (e i α))^2 ≤ K^2 := sq_le_sq' (by linarith [neg_abs_le (fderiv ℝ Θ x (e i α)), hd x i α]) ((le_abs_self _).trans (hd x i α))
      gcongr
    have k2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => k1 i α
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k2
    have hn : ‖u s x‖^2 = G x * ‖f x‖^2 := by
      simp only [hu]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Gp x).le]
    unfold wd ed
    rw [hn]
    have g1 : gradSq (u s) x = ∑ i, ∑ α, ‖fderiv ℝ (u s) x (e i α)‖^2 := rfl
    have g2 : gradSq f x = ∑ i, ∑ α, ‖fderiv ℝ f x (e i α)‖^2 := rfl
    rw [g1, g2]
    simp only [hG] at k2 ⊢
    push_cast at k2
    linarith
  have v := IonLieb.variational (Z := 2) (by norm_num) gu
  have hm : mass u = mass ψ - t * ∑ s, ∫ x, Θ x * ‖ψ s x‖^2 := by
    unfold mass
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul, ← integral_sub (I0 s) ((I1 s).const_mul t)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hu]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Gp x).le]
    simp only [hG]; ring
  have he : en 2 u ≤ en 2 ψ - t * (∑ s, ∫ x, wd Θ (ψ s) x) + t^2 * (3*(n+1)/4*K^2) * mass ψ := by
    unfold mass en
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have j1 : Integrable (fun x => ed 2 (ψ s) x - t * wd Θ (ψ s) x) := (Ie s).sub ((Iw s).const_mul t)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (Ie s) ((Iw s).const_mul t), ← integral_add j1 ((I0 s).const_mul _)]
    exact integral_mono (IonLieb.int_ed (gu.sm s) (gu.cs s) 2) (j1.add ((I0 s).const_mul _)) (pw s)
  rw [hm] at v
  exact v.trans he

/-- near-minimisers have uniformly bounded first moments if the last electron is bound -/
lemma tails {n : ℕ} (hE : IonLieb.E (n+1) 2 < IonLieb.E n 2) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∃ η0 : ℝ, 0 < η0 ∧
    ∀ ψ : Spin (n+1) → Pos (n+1) → ℂ, Good ψ → mass ψ = 1 → en 2 ψ < IonLieb.E (n+1) 2 + η0 → ∑ i, ww (1/ρ) 1 ψ i ≤ C := by
  set δ := IonLieb.E n 2 - IonLieb.E (n+1) 2 with hδ
  have dp : 0 < δ := sub_pos.2 hE
  set M : ℝ := ((n+1 : ℕ) : ℝ) with hM
  have M1 : 1 ≤ M := by rw [hM]; push_cast; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  set A : (Spin (n+1) → Pos (n+1) → ℂ) → ℝ := fun ψ => ∑ s, ∑ i, ∫ x, ‖ψ s x‖ ^ 2 / ‖x i‖ with hA
  set A0 := (IonLieb.E (n+1) 2 + 1 + 2 * M * 2^2) / 2 with hA0
  have Ale : ∀ ψ, Good ψ → mass ψ = 1 → en 2 ψ < IonLieb.E (n+1) 2 + 1 → A ψ ≤ A0 := by
    intro ψ h h1 h2
    have := IonLieb.en_lower (Z := 2) (by norm_num) h
    rw [h1] at this
    rw [hA0, le_div_iff₀ (by norm_num)]
    simp only [hA]; linarith
  refine ⟨(2 + 2 * (M + |A0|)) / δ, by positivity, fun ρ hρ => ?_⟩
  have rp : 0 < ρ := by linarith
  set t := 1/(2*M*ρ) with ht
  have tp : 0 < t := by positivity
  have t1 : t ≤ 1/M := by
    rw [ht]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have t2 : t ≤ 1 := t1.trans (by rw [div_le_one (by positivity)]; exact M1)
  refine ⟨t, tp, fun ψ h h1 h2 => ?_⟩
  have e0 : (0:ℝ) < 1/ρ := by positivity
  have htN : t * (((n+1 : ℕ) : ℝ) * (1/ρ)⁻¹) ≤ 1/2 := by
    rw [← hM, ht, one_div ρ, inv_inv]
    have : 1/(2*M*ρ) * (M*ρ) = 1/2 := by field_simp
    exact this.le
  have v := IonLieb.variation e0 one_pos (Z := 2) (by norm_num) h tp.le htN
  rw [h1] at v
  have l := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => IonLieb.tt_lower e0 one_pos (Z := 2) (by norm_num) h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at l
  have a := Ale ψ h h1 (by linarith)
  have q : -(2 * (M + A ψ)) ≤ ∑ i, ∑ s, ∫ x : Pos (n+1), phi (1/ρ) 1 (x i) * (ri 2 i x * ‖ψ s x‖ ^ 2) := by
    have h3 : ∀ i s, -(2 * ((∫ x, ‖ψ s x‖^2) + ∫ x : Pos (n+1), ‖ψ s x‖^2/‖x i‖)) ≤ ∫ x : Pos (n+1), phi (1/ρ) 1 (x i) * (ri 2 i x * ‖ψ s x‖ ^ 2) := by
      intro i s
      have i1 := IonLieb.int_sq (h.sm s) (h.cs s)
      have i2 := IonLieb.int_nuc (h.sm s) (h.cs s) i
      have i3 := IonLieb.bdd_mul' (IonLieb.int_ri 2 i (h.sm s) (h.cs s)) (IonLieb.cphi e0 one_pos i) (IonLieb.bphi e0 one_pos i)
      rw [← integral_add i1 i2, ← integral_const_mul, ← integral_neg]
      refine integral_mono_ae ((i1.add i2).const_mul 2).neg i3 ?_
      filter_upwards [IonLieb.ae_ne (IonLieb.Up i) i (IonLieb.Up_e i)] with x hx
      have hx : 0 < ‖x i‖ := norm_pos_iff.2 hx
      have p1 := IonLieb.phi_div_le e0 (one_pos) (x i)
      have p2 := IonLieb.bb_nonneg e0 (x i)
      have p3 := IonLieb.phi_pos e0 one_pos (x i)
      have r1 : -2/‖x i‖ ≤ ri 2 i x := by
        unfold ri; have : 0 ≤ ∑ j, 1 / dist (x i) (x j) := Finset.sum_nonneg fun j _ => by positivity
        linarith
      have r2 : -(2 * (1 + 1/‖x i‖)) ≤ phi (1/ρ) 1 (x i) * ri 2 i x := by
        have a1 := mul_le_mul_of_nonneg_left r1 p3.le
        have a2 : phi (1/ρ) 1 (x i) * (-2/‖x i‖) = -2 * (phi (1/ρ) 1 (x i)/‖x i‖) := by ring
        rw [a2] at a1; linarith
      have r3 := mul_le_mul_of_nonneg_right r2 (sq_nonneg ‖ψ s x‖)
      calc _ = -(2 * (1 + 1/‖x i‖)) * ‖ψ s x‖^2 := by ring
        _ ≤ _ := r3
        _ = _ := by ring
    have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h3 i s
    refine le_trans (le_of_eq ?_) h4
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have m1 : ∑ s, ∫ x, ‖ψ s x‖^2 = 1 := h1
    rw [m1, Finset.sum_comm (f := fun i s => ∫ x : Pos (n+1), ‖ψ s x‖^2/‖x i‖)]
    simp [hA, hM]
  set Wd := ∑ i, ww (1/ρ) 1 ψ i
  set T := ∑ i, tt 2 (1/ρ) 1 ψ i
  have k1 : t * (IonLieb.E n 2 * Wd - 2 * (M + A ψ)) ≤ t * T := by gcongr; linarith
  have k2 : t^2 * M/4 * 1 ≤ t := by
    have : t * M ≤ 1 := by rw [le_div_iff₀ (by positivity)] at t1; exact t1
    nlinarith
  have k3 : t * (δ * Wd) ≤ t * (2 + 2 * (M + |A0|)) := by
    have : A ψ ≤ |A0| := a.trans (le_abs_self _)
    have e1 : t * (δ * Wd) = t * (IonLieb.E n 2 * Wd) - t * (IonLieb.E (n+1) 2 * Wd) := by rw [hδ]; ring
    have e2 : IonLieb.E (n+1) 2 * (1 - t * Wd) = IonLieb.E (n+1) 2 - t * (IonLieb.E (n+1) 2 * Wd) := by ring
    rw [e2] at v
    have k4 : t * (M + A ψ) ≤ t * (M + |A0|) := by gcongr
    rw [e1]
    have hMe : t ^ 2 * ((n+1 : ℕ) : ℝ) / 4 * 1 = t^2 * M/4 * 1 := rfl
    rw [hMe] at v
    linarith
  have k5 := le_of_mul_le_mul_left k3 tp
  rw [le_div_iff₀ dp]; linarith
end HeFour
end

section
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace
namespace HeFour
open IonLieb (Pos Spin Good ins kin e ed pot ri edr mass en gradSq ww tt phi bb)

/-- the cutoff in all four electrons -/
noncomputable def ch (h : E3 → ℝ) (ρ : ℝ) (x : Pos 4) : ℝ := ∏ i, h (ρ⁻¹ • x i)

section
variable {h : E3 → ℝ} (sh : ContDiff ℝ 1 h) (h01 : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (h1 : ∀ y, ‖y‖ ≤ 1 → h y = 1)
  (h2 : ∀ y, 2 ≤ ‖y‖ → h y = 0) {C : ℝ} (hC : ∀ y, ‖fderiv ℝ h y‖ ≤ C) {ρ : ℝ} (hρ : 1 ≤ ρ)
include sh
lemma ch_sm : ContDiff ℝ 1 (ch h ρ) := by
  unfold ch
  refine contDiff_prod fun i _ => ?_
  have a : ContDiff ℝ 1 (fun x : Pos 4 => ρ⁻¹ • x i) := (contDiff_const_smul ρ⁻¹).comp (contDiff_apply ℝ IonLieb.E3 i)
  exact sh.comp a

lemma ch_fd (x : Pos 4) (j : Fin 4) (α : Fin 3) :
    fderiv ℝ (ch h ρ) x (e j α) = (∏ i ∈ Finset.univ.erase j, h (ρ⁻¹ • x i)) * (ρ⁻¹ * fderiv ℝ h (ρ⁻¹ • x j) (bv α)) := by
  have hi : ∀ i : Fin 4, HasFDerivAt (fun x : Pos 4 => h (ρ⁻¹ • x i))
      ((fderiv ℝ h (ρ⁻¹ • x i)).comp (ρ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => IonLieb.E3) i)) x := by
    intro i
    have a : HasFDerivAt (fun x : Pos 4 => ρ⁻¹ • x i) (ρ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => IonLieb.E3) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => IonLieb.E3) i).hasFDerivAt.const_smul ρ⁻¹
    exact ((sh.differentiable (by norm_num)) (ρ⁻¹ • x i)).hasFDerivAt.comp x a
  have hp : HasFDerivAt (ch h ρ) _ x := HasFDerivAt.finsetProd fun i (_ : i ∈ Finset.univ) => hi i
  rw [hp.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · congr 1
    have : (e j α : Pos 4) j = bv α := by simp [e]
    rw [this, map_smul, smul_eq_mul]
  · intro i _ hij
    have : (e j α : Pos 4) i = 0 := by simp [e, hij]
    rw [this]; simp
  · simp

include h01
/-- the cutoff has zero slope where it is constant -/
lemma flat {y : E3} (hy : h y = 0 ∨ h y = 1) : fderiv ℝ h y = 0 := by
  rcases hy with hy | hy
  · exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun z => by rw [hy]; exact (h01 z).1)
  · exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun z => by rw [hy]; exact (h01 z).2)
omit sh in
lemma ch_01 (x : Pos 4) : 0 ≤ ch h ρ x ∧ ch h ρ x ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (h01 _).1, Finset.prod_le_one (fun _ _ => (h01 _).1) fun _ _ => (h01 _).2⟩

include h1 hρ in
omit sh h01 in
lemma ch_one {x : Pos 4} (hx : ∀ i, ‖x i‖ ≤ ρ) : ch h ρ x = 1 := by
  refine Finset.prod_eq_one fun i _ => h1 _ ?_
  have : 0 < ρ := by linarith
  rw [norm_smul, norm_inv, Real.norm_of_nonneg this.le, inv_mul_le_iff₀ this]; linarith [hx i]

include h1 h2 hC hρ
/-- the slope of the cutoff: zero inside, `≤ C/ρ` in the shell, zero outside -/
lemma ch_slope (x : Pos 4) (j : Fin 4) (α : Fin 3) :
    (fderiv ℝ (ch h ρ) x (e j α) = 0 ∨ (∀ i, ‖x i‖ ≤ 2*ρ)) ∧ ((∀ i, ‖x i‖ ≤ ρ) → fderiv ℝ (ch h ρ) x (e j α) = 0) ∧
      |fderiv ℝ (ch h ρ) x (e j α)| ≤ C/ρ := by
  have rp : 0 < ρ := by linarith
  have nn : ∀ i, ‖ρ⁻¹ • x i‖ = ρ⁻¹ * ‖x i‖ := fun i => by rw [norm_smul, norm_inv, Real.norm_of_nonneg rp.le]
  rw [ch_fd sh]
  refine ⟨?_, fun hx => ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨a, i, hi⟩ := hcon
    have hz : h (ρ⁻¹ • x i) = 0 := h2 _ (by rw [nn, le_inv_mul_iff₀ rp]; linarith)
    apply a
    by_cases hij : i = j
    · subst hij; rw [flat sh h01 (Or.inl hz)]; simp
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩) hz, zero_mul]
  · rw [flat sh h01 (Or.inr (h1 _ (by rw [nn, inv_mul_le_iff₀ rp]; linarith [hx j])))]; simp
  · have p1 : |∏ i ∈ Finset.univ.erase j, h (ρ⁻¹ • x i)| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (h01 _).1)]
      exact Finset.prod_le_one (fun i _ => (h01 _).1) fun i _ => (h01 _).2
    have p2 : |fderiv ℝ h (ρ⁻¹ • x j) (bv α)| ≤ C := by
      have := (fderiv ℝ h (ρ⁻¹ • x j)).le_opNorm (bv α)
      have e : ‖bv α‖ = 1 := by simp
      rw [e, mul_one, Real.norm_eq_abs] at this
      exact this.trans (hC _)
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 rp)]
    calc _ ≤ 1 * (ρ⁻¹ * C) := by gcongr
      _ = C/ρ := by ring
end

lemma Ph_le (x : Pos 4) (i : Fin 4) : Ph x ≤ sP x i := by
  have : (sP x i)⁻¹ ≤ ∑ j, (‖x j‖^2 + 1/20)⁻¹ :=
    Finset.single_le_sum (f := fun j => (‖x j‖^2 + 1/20)⁻¹) (fun j _ => (inv_pos.2 (sP_pos x j)).le) (Finset.mem_univ i)
  have h3 := inv_anti₀ (inv_pos.2 (sP_pos x i)) this
  rwa [inv_inv] at h3
lemma Wt_pos (x : Pos 4) : 0 < Wt x := by
  have := Ph_pos x
  have : 0 ≤ ∑ i, ‖x i‖^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold Wt; linarith
lemma Wt_shell {ρ : ℝ} (hρ : 1 ≤ ρ) {x : Pos 4} (hx : ∀ i, ‖x i‖ ≤ 2*ρ) :
    Wt x ≤ 20*ρ^2 ∧ ∀ i α, |fderiv ℝ Wt x (e i α)| ≤ 5*ρ := by
  have s : ∀ i, ‖x i‖^2 ≤ 4*ρ^2 := fun i => by
    calc ‖x i‖^2 ≤ (2*ρ)^2 := by have := hx i; gcongr
      _ = _ := by ring
  have r2 : 1 ≤ ρ^2 := by nlinarith
  constructor
  · have p := Ph_le x 0
    unfold sP at p
    have := s 0; have := s 1; have := s 2; have := s 3
    unfold Wt; rw [Fin.sum_univ_four]; linarith
  · intro i α
    rw [Wt_fd]
    have hp := Ph_pos x
    have hs := sP_pos x i
    have q : Ph x^2/(sP x i)^2 ≤ 1 := by rw [div_le_one (by positivity)]; have := Ph_le x i; gcongr
    have q0 : 0 ≤ Ph x^2/(sP x i)^2 := by positivity
    have ca : |(x i) α| ≤ 2*ρ := (by simpa using PiLp.norm_apply_le (x i) α : |(x i) α| ≤ ‖x i‖).trans (hx i)
    have : 2 * (x i) α + 2 * Ph x^2 * (x i) α / (sP x i)^2 / 5 = (2 + 2/5 * (Ph x^2/(sP x i)^2)) * (x i) α := by ring
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ (2 + 2/5 * 1) * (2*ρ) := by gcongr
      _ ≤ 5*ρ := by linarith

/-- the change of the weighted form under the cutoff -/
lemma cut_id {χ : Pos 4 → ℝ} (sχ : ContDiff ℝ 1 χ) {f : Pos 4 → ℂ} (sf : ContDiff ℝ 1 f) (x : Pos 4) :
    wd (fun x => χ x^2 * Wt x) f x = wd Wt (fun x => χ x • f x) x
      - (1/2 * Wt x * ∑ i, ∑ α, (fderiv ℝ χ x (e i α))^2 + 1/2 * χ x * ∑ i, ∑ α, fderiv ℝ χ x (e i α) * fderiv ℝ Wt x (e i α)) * ‖f x‖^2 := by
  have dc := (sχ.differentiable (by norm_num) x).hasFDerivAt
  have dW := (Wt_sm.differentiable (by norm_num) x).hasFDerivAt (𝕜 := ℝ) (f := (Wt : Pos 4 → ℝ))
  have df := (sf.differentiable (by norm_num) x).hasFDerivAt
  have d1 : ∀ i α, fderiv ℝ (fun x => χ x^2 * Wt x) x (e i α) = 2 * χ x * fderiv ℝ χ x (e i α) * Wt x + χ x^2 * fderiv ℝ Wt x (e i α) := by
    intro i α
    have : HasFDerivAt (fun x => χ x^2 * Wt x) _ x := (dc.pow 2).mul dW
    rw [this.fderiv]; simp; ring
  have d2 : ∀ i α, fderiv ℝ (fun x => χ x • f x) x (e i α) = χ x • fderiv ℝ f x (e i α) + (fderiv ℝ χ x (e i α)) • f x := by
    intro i α
    have : HasFDerivAt (fun x => χ x • f x) _ x := dc.smul df
    rw [this.fderiv]; simp
  have n1 : ‖χ x • f x‖^2 = χ x^2 * ‖f x‖^2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold wd ed
  have g1 : ∀ F : Pos 4 → ℂ, gradSq F x = ∑ i, ∑ α, ‖fderiv ℝ F x (e i α)‖^2 := fun F => rfl
  rw [g1, g1, n1]
  have t : ∀ i α, Wt x * (‖fderiv ℝ (fun x => χ x • f x) x (e i α)‖^2/2) + 1/2 * (fderiv ℝ Wt x (e i α) * ⟪χ x • f x, fderiv ℝ (fun x => χ x • f x) x (e i α)⟫) =
      χ x^2 * Wt x * (‖fderiv ℝ f x (e i α)‖^2/2) + 1/2 * (fderiv ℝ (fun x => χ x^2 * Wt x) x (e i α) * ⟪f x, fderiv ℝ f x (e i α)⟫)
      + (1/2 * Wt x * (fderiv ℝ χ x (e i α))^2 + 1/2 * χ x * (fderiv ℝ χ x (e i α) * fderiv ℝ Wt x (e i α))) * ‖f x‖^2 := by
    intro i α
    rw [d1, d2, norm_add_sq_real, norm_smul, norm_smul, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (f x) (fderiv ℝ f x (e i α)), mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [conj_trivial]; ring
  have T := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => Finset.sum_congr rfl fun α (_ : α ∈ (Finset.univ : Finset (Fin 3))) => t i α
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul] at T
  linarith
end HeFour
end

section
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace
namespace HeFour
open IonLieb (Pos Spin Good ins kin e ed pot ri edr mass en gradSq ww tt phi bb)

lemma ww_eq (ρ : ℝ) (ψ : Spin 4 → Pos 4 → ℂ) : ∑ i, ww (1/ρ) 1 ψ i = ∑ i, ∑ s, ∫ x, phi (1/ρ) 1 (x i) * ‖ψ s x‖^2 := rfl

set_option maxHeartbeats 1600000 in
/-- **a nucleus of charge two does not bind a fourth electron** (the hard half) -/
theorem he4_lower : IonLieb.E 3 2 ≤ IonLieb.E 4 2 := by
  by_contra hcon
  push Not at hcon
  -- the energy lies below `-2.745`
  have hU : IonLieb.E 4 2 ≤ -2.745 := by
    have a := IonLieb.E_succ_le (Z := 2) (by norm_num) 2
    have b := E2_le
    linarith
  obtain ⟨h, sh, hcs, h01, h1, h2⟩ := cutoff
  obtain ⟨C, hC⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous (sh.continuous_fderiv (by norm_num))
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨T, T0, tail⟩ := tails (n := 3) hcon
  set C2 := 120*C^2 + 30*C with hC2
  have C20 : 0 ≤ C2 := by positivity
  set ρ := 1 + 400 * (C2 + 0.01) * T with hρd
  have hρ : 1 ≤ ρ := by have : 0 ≤ 400 * (C2 + 0.01) * T := by positivity
                        linarith
  have rp : 0 < ρ := by linarith
  have small : (C2 + 0.01) * (2/ρ * T) ≤ 0.005 := by
    have : (C2 + 0.01) * (2/ρ * T) = (2 * (C2 + 0.01) * T)/ρ := by ring
    rw [this, div_le_iff₀ rp, hρd]
    have : 0 ≤ (C2 + 0.01) * T := by positivity
    nlinarith
  obtain ⟨η0, hη0, tl⟩ := tail ρ hρ
  -- the cut-off multiplier
  set χ := ch h ρ with hχ
  have sχ : ContDiff ℝ 1 χ := ch_sm sh
  have χ01 := ch_01 (ρ := ρ) h01
  have χout : ∀ x : Pos 4, (∃ i, 2*ρ < ‖x i‖) → χ x = 0 := by
    rintro x ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) (h2 _ ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg rp.le, le_inv_mul_iff₀ rp]; linarith
  set Θ : Pos 4 → ℝ := fun x => χ x^2 * Wt x with hΘ
  have sΘ : ContDiff ℝ 1 Θ := (sχ.pow 2).mul Wt_sm
  have cΘ : HasCompactSupport Θ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos 4) (2*ρ)) fun x hx => ?_
    have hx : 2*ρ < ‖x‖ := by simpa using hx
    obtain ⟨i, hi⟩ : ∃ i, 2*ρ < ‖x i‖ := by
      by_contra hn; push Not at hn
      exact absurd ((pi_norm_le_iff_of_nonneg (by positivity)).2 hn) (not_le.2 hx)
    simp only [hΘ, χout x ⟨i, hi⟩]; ring
  obtain ⟨K1, hK1⟩ := cΘ.exists_bound_of_continuous sΘ.continuous
  obtain ⟨K2, hK2⟩ := (cΘ.fderiv ℝ).exists_bound_of_continuous (sΘ.continuous_fderiv (by norm_num))
  set K := |K1| + |K2| + 1 with hK
  have Kp : 0 < K := by positivity
  have t0 : ∀ x, 0 ≤ Θ x := fun x => mul_nonneg (sq_nonneg _) (Wt_pos x).le
  have tK : ∀ x, Θ x ≤ K := fun x => by
    have := hK1 x; rw [Real.norm_eq_abs] at this
    have := le_abs_self (Θ x); have := le_abs_self K1; have := abs_nonneg K2; linarith
  have tD : ∀ x i α, |fderiv ℝ Θ x (e i α)| ≤ K := fun x i α => by
    have a := (fderiv ℝ Θ x).le_opNorm (e i α)
    have b : ‖(e i α : Pos 4)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
      by_cases hk : k = i
      · subst hk; simp [e]
      · simp [e, hk]
    have c := hK2 x
    have := le_abs_self K2; have := abs_nonneg K1
    rw [← Real.norm_eq_abs]
    calc _ ≤ ‖fderiv ℝ Θ x‖ * ‖(e i α : Pos 4)‖ := a
      _ ≤ ‖fderiv ℝ Θ x‖ * 1 := by gcongr
      _ ≤ K := by linarith
  have sy : ∀ (π : Equiv.Perm (Fin 4)) x, Θ (x ∘ π) = Θ x := by
    intro π x
    have a : χ (x ∘ π) = χ x := Equiv.prod_comp π (fun i => h (ρ⁻¹ • x i))
    have b : ∑ i, ‖(x ∘ π) i‖^2 = ∑ i, ‖x i‖^2 := Equiv.sum_comp π (fun i => ‖x i‖^2)
    have c : Ph (x ∘ π) = Ph x := by
      unfold Ph; congr 1; exact Equiv.sum_comp π (fun i => (‖x i‖^2 + 1/20)⁻¹)
    simp only [hΘ, a, Wt, b, c]
  -- the near-minimiser
  set t := 1/(2*K + 3000*K^2) with ht
  have tp : 0 < t := by positivity
  have ht1 : t * K ≤ 1/2 := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg K]
  have ht2 : t * (3*K^2) ≤ 0.001 := by
    rw [ht, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg K]
  set η := min η0 (0.001*t) with hη
  have ηp : 0 < η := by positivity
  obtain ⟨ψ, gψ, m1, en1⟩ : ∃ ψ : Spin 4 → Pos 4 → ℂ, Good ψ ∧ mass ψ = 1 ∧ en 2 ψ < IonLieb.E 4 2 + η := by
    have hs : {r : ℝ | ∃ ψ : Spin 4 → Pos 4 → ℂ, IonLieb.IsTrialState ψ ∧ IonLieb.energyForm (fun y => -2 / ‖y‖) ψ = r}.Nonempty := by
      obtain ⟨ψ, h⟩ := IonLieb.exists_trial 4; exact ⟨_, ψ, h, rfl⟩
    obtain ⟨r, ⟨ψ, h, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (IonLieb.E 4 2) ηp)
    obtain ⟨h1, h2⟩ := (IonLieb.isTrial_iff ψ).1 h
    exact ⟨ψ, h1, h2, by rwa [IonLieb.energyForm_eq] at hr⟩
  have tb := tl ψ gψ m1 (en1.trans_le (by gcongr; exact min_le_left _ _))
  have va := vari (n := 3) sΘ t0 tK tD sy gψ tp.le ht1
  -- the cut-off state
  set u : Spin 4 → Pos 4 → ℂ := fun s x => χ x • ψ s x with hu
  have gu : Good u := by
    refine ⟨fun s => sχ.smul (gψ.sm s), fun s => cs_of (gψ.cs s) fun x hx => by simp [hu, hx], fun π s x => ?_⟩
    have : χ (x ∘ π) = χ x := Equiv.prod_comp π (fun i => h (ρ⁻¹ • x i))
    simp only [hu, this, gψ.anti]
    simp only [Complex.real_smul]; ring
  have ps := posi gu hcon.le hU
  -- pointwise errors are controlled by the tails
  set φs : Pos 4 → ℝ := fun x => ∑ i, phi (1/ρ) 1 (x i) with hφs
  have e0 : (0:ℝ) < 1/ρ := by positivity
  have φnn : ∀ x, 0 ≤ φs x := fun x => Finset.sum_nonneg fun i _ => (IonLieb.phi_pos e0 one_pos _).le
  have φbig : ∀ x : Pos 4, (∃ i, ρ < ‖x i‖) → 1 ≤ 2/ρ * φs x := by
    rintro x ⟨i, hi⟩
    have a : phi (1/ρ) 1 (x i) ≤ φs x := Finset.single_le_sum (f := fun i => phi (1/ρ) 1 (x i)) (fun j _ => (IonLieb.phi_pos e0 one_pos _).le) (Finset.mem_univ i)
    have b := IonLieb.phi_ge e0 one_pos (x i)
    have c : ‖x i‖ * (1 - bb (1/ρ) (x i)) = ‖x i‖/(1 + 1/ρ*‖x i‖) := by unfold IonLieb.bb; field_simp; ring
    have d : ρ/2 ≤ ‖x i‖/(1 + 1/ρ*‖x i‖) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : ρ * (1 + 1/ρ*‖x i‖) = ρ + ‖x i‖ := by field_simp
      rw [this]; linarith
    have f : ρ/2 ≤ φs x := by linarith
    calc (1:ℝ) = 2/ρ * (ρ/2) := by field_simp
      _ ≤ _ := by gcongr
  have err : ∀ x, 1/2 * Wt x * ∑ i, ∑ α, (fderiv ℝ χ x (e i α))^2 + 1/2 * χ x * ∑ i, ∑ α, fderiv ℝ χ x (e i α) * fderiv ℝ Wt x (e i α) ≤ C2 * (2/ρ * φs x) := by
    intro x
    have sl := fun j α => ch_slope sh h01 h1 h2 hC hρ x j α
    have rhs : 0 ≤ C2 * (2/ρ * φs x) := by have := φnn x; positivity
    by_cases hin : ∀ i, ‖x i‖ ≤ ρ
    · have z : ∀ j α, fderiv ℝ χ x (e j α) = 0 := fun j α => (sl j α).2.1 hin
      simp only [z]; simpa using rhs
    · by_cases hout : ∀ i, ‖x i‖ ≤ 2*ρ
      · push Not at hin
        have big := φbig x hin
        obtain ⟨w1, w2⟩ := Wt_shell hρ hout
        have w0 := Wt_pos x
        have b1 : ∑ i, ∑ α, (fderiv ℝ χ x (e i α))^2 ≤ 12 * (C/ρ)^2 := by
          calc _ ≤ ∑ _i : Fin 4, ∑ _α : Fin 3, (C/ρ)^2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => by
                have := (sl i α).2.2
                exact sq_le_sq' (by linarith [neg_abs_le (fderiv ℝ χ x (e i α))]) ((le_abs_self _).trans this)
            _ = _ := by simp; ring
        have b2 : ∑ i, ∑ α, fderiv ℝ χ x (e i α) * fderiv ℝ Wt x (e i α) ≤ 12 * (C/ρ * (5*ρ)) := by
          calc _ ≤ ∑ _i : Fin 4, ∑ _α : Fin 3, (C/ρ * (5*ρ)) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun α _ => by
                refine (le_abs_self _).trans ?_
                rw [abs_mul]
                exact mul_le_mul (sl i α).2.2 (w2 i α) (abs_nonneg _) (by positivity)
            _ = _ := by simp; ring
        have b3 : 1/2 * Wt x * ∑ i, ∑ α, (fderiv ℝ χ x (e i α))^2 ≤ 120*C^2 := by
          calc _ ≤ 1/2 * (20*ρ^2) * (12 * (C/ρ)^2) := by gcongr
            _ = _ := by field_simp; ring
        have b4 : 1/2 * χ x * ∑ i, ∑ α, fderiv ℝ χ x (e i α) * fderiv ℝ Wt x (e i α) ≤ 30*C := by
          obtain ⟨c0, c1⟩ := χ01 x
          calc _ ≤ 1/2 * χ x * (12 * (C/ρ * (5*ρ))) := by have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 1/2 * χ x); exact this
            _ ≤ 1/2 * 1 * (12 * (C/ρ * (5*ρ))) := by gcongr
            _ = _ := by field_simp; ring
        calc _ ≤ C2 * 1 := by rw [hC2]; linarith
          _ ≤ _ := by gcongr
      · have z : ∀ j α, fderiv ℝ χ x (e j α) = 0 := fun j α => (sl j α).1.resolve_right hout
        simp only [z]; simpa using rhs
  have lost : ∀ x, 1 - 2/ρ * φs x ≤ χ x^2 := by
    intro x
    by_cases hin : ∀ i, ‖x i‖ ≤ ρ
    · have : χ x = 1 := ch_one h1 hρ hin
      have := φnn x
      rw [‹χ x = 1›]; have : 0 ≤ 2/ρ * φs x := by positivity
      linarith
    · push Not at hin
      have := φbig x hin
      nlinarith [sq_nonneg (χ x)]
  -- integrated versions
  have cφ : Continuous φs := continuous_finsetSum _ fun i _ => IonLieb.cphi e0 one_pos i
  have If := fun s => iq (gψ.sm s) (gψ.cs s) cφ
  have I0 := fun s => IonLieb.int_sq (gψ.sm s) (gψ.cs s)
  have tot : ∑ s, ∫ x, φs x * ‖ψ s x‖^2 ≤ T := by
    refine le_trans (le_of_eq ?_) tb
    rw [ww_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_finsetSum _ fun i _ => IonLieb.bdd_mul' (I0 s) (IonLieb.cphi e0 one_pos i) (IonLieb.bphi e0 one_pos i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hφs, Finset.sum_mul]
  have wdint : ∀ {W : Pos 4 → ℝ} (_ : ContDiff ℝ 1 W) {f : Pos 4 → ℂ} (_ : ContDiff ℝ 1 f) (_ : HasCompactSupport f), Integrable (wd W f) := by
    intro W sW f sf cf
    exact (int_cm cf (IonLieb.int_ed sf cf 2) (fun x hx => IonLieb.ed_zero 2 hx) sW.continuous).add
      ((integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun α _ =>
        ig sf cf i α ((sW.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := e i α)))).const_mul (1/2))
  have f1 : (∑ s, ∫ x, wd Wt (u s) x) - C2 * (2/ρ * T) ≤ ∑ s, ∫ x, wd Θ (ψ s) x := by
    have a : ∀ s, (∫ x, wd Wt (u s) x) - C2 * (2/ρ) * ∫ x, φs x * ‖ψ s x‖^2 ≤ ∫ x, wd Θ (ψ s) x := by
      intro s
      rw [← integral_const_mul, ← integral_sub (wdint Wt_sm (gu.sm s) (gu.cs s)) ((If s).const_mul _)]
      refine integral_mono ((wdint Wt_sm (gu.sm s) (gu.cs s)).sub ((If s).const_mul _)) (wdint sΘ (gψ.sm s) (gψ.cs s)) fun x => ?_
      have b := cut_id sχ (gψ.sm s) x
      have c := mul_le_mul_of_nonneg_right (err x) (sq_nonneg ‖ψ s x‖)
      have b' : wd Θ (ψ s) x = wd Wt (u s) x - (1/2 * Wt x * ∑ i, ∑ α, (fderiv ℝ χ x (e i α))^2 + 1/2 * χ x * ∑ i, ∑ α, fderiv ℝ χ x (e i α) * fderiv ℝ Wt x (e i α)) * ‖ψ s x‖^2 := b
      simp only [Pi.sub_apply]
      rw [b']
      have d : C2 * (2/ρ) * (φs x * ‖ψ s x‖^2) = C2 * (2/ρ * φs x) * ‖ψ s x‖^2 := by ring
      rw [d]; linarith
    have b := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => a s
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at b
    have c := mul_le_mul_of_nonneg_left tot (by positivity : 0 ≤ C2 * (2/ρ))
    have d : C2 * (2/ρ) * T = C2 * (2/ρ * T) := by ring
    linarith
  have nu : ∀ s x, ‖u s x‖^2 = χ x^2 * ‖ψ s x‖^2 := fun s x => by
    simp only [hu]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have f2 : 1 - 2/ρ * T ≤ mass u := by
    have a : ∀ s, (∫ x, ‖ψ s x‖^2) - 2/ρ * ∫ x, φs x * ‖ψ s x‖^2 ≤ ∫ x, ‖u s x‖^2 := by
      intro s
      rw [← integral_const_mul, ← integral_sub (I0 s) ((If s).const_mul _)]
      refine integral_mono ((I0 s).sub ((If s).const_mul _)) (IonLieb.int_sq (gu.sm s) (gu.cs s)) fun x => ?_
      have c := mul_le_mul_of_nonneg_right (lost x) (sq_nonneg ‖ψ s x‖)
      simp only [Pi.sub_apply]
      rw [nu]
      calc _ = (1 - 2/ρ * φs x) * ‖ψ s x‖^2 := by ring
        _ ≤ _ := c
    have b := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => a s
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at b
    have m1' : ∑ s, ∫ x, ‖ψ s x‖^2 = 1 := m1
    rw [m1'] at b
    have c := mul_le_mul_of_nonneg_left tot (by positivity : 0 ≤ 2/ρ)
    exact le_trans (by linarith) b
  have f3 : ∑ s, ∫ x, Wt x * ‖u s x‖^2 = ∑ s, ∫ x, Θ x * ‖ψ s x‖^2 := by
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [nu, hΘ]; ring
  rw [f3] at ps
  rw [m1] at va
  set P := ∑ s, ∫ x, Θ x * ‖ψ s x‖^2
  set Q := ∑ s, ∫ x, wd Θ (ψ s) x
  have g1 : t * (Q - IonLieb.E 4 2 * P) ≤ t * 0.002 := by
    have a : η ≤ 0.001 * t := min_le_right _ _
    have b : t^2 * (3*((3:ℕ)+1:ℝ)/4*K^2) * 1 = t * (t * (3*K^2)) := by push_cast; ring
    have c := mul_le_mul_of_nonneg_left ht2 tp.le
    have d : t * (Q - IonLieb.E 4 2 * P) = t * Q - t * (IonLieb.E 4 2 * P) := by ring
    have e' : IonLieb.E 4 2 * (1 - t * P) = IonLieb.E 4 2 - t * (IonLieb.E 4 2 * P) := by ring
    rw [d]
    have va' : IonLieb.E 4 2 * (1 - t * P) ≤ en 2 ψ - t * Q + t^2 * (3*((3:ℕ)+1:ℝ)/4*K^2) * 1 := va
    rw [e', b] at va'
    linarith
  have g2 := le_of_mul_le_mul_left g1 tp
  have g3 : (C2 + 0.01) * (2/ρ * T) = C2 * (2/ρ * T) + 0.01 * (2/ρ * T) := by ring
  rw [g3] at small
  linarith

end HeFour
end

theorem OMA.solution : OMA.R_atoms_bind_at_most_one_extra_electron_R1.H2 := by
  have h := HeFour.he4_lower
  unfold OMA.R_atoms_bind_at_most_one_extra_electron_R1.H2
  rw [IonLieb.bridge, IonLieb.bridge]
  exact_mod_cast h
