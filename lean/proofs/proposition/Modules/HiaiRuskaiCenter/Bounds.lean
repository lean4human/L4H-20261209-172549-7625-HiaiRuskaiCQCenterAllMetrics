import Target

namespace HiaiRuskaiCenter

private theorem input_lower_scalar
    {x u v y p q b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : 0 < b + c)
    (hr : x^2 + u^2 + v^2 < 1) :
    y^2 / (1 - x^2) ≤
      ((b+c) * (y^2+p^2+q^2) + c * (x*y+u*p+v*q)^2 / (1-(x^2+u^2+v^2))) /
        ((b+c) - b*(x^2+u^2+v^2)) := by
  let r := x^2 + u^2 + v^2
  let d := x*y + u*p + v*q
  have hxr : x^2 ≤ r := by dsimp [r]; nlinarith [sq_nonneg u, sq_nonneg v]
  have hx : 0 < 1-x^2 := by linarith
  have hr' : 0 < 1-r := by linarith
  have hden : 0 < b+c-b*r := by
    have hscale := mul_pos hbc hr'
    have hrest := mul_nonneg hc (show 0 ≤ r by dsimp [r]; positivity)
    nlinarith only [hscale, hrest]
  have hy : y^2 ≤ y^2+p^2+q^2 := by nlinarith [sq_nonneg p, sq_nonneg q]
  have hsum : y^2/(1-x^2) ≤ (y^2+p^2+q^2) + d^2/(1-r) := by
    have hidentity :
        (y^2+p^2+q^2) + d^2/(1-r) - y^2/(1-x^2) =
          (p + x*y*u/(1-x^2))^2 + (q + x*y*v/(1-x^2))^2 +
          (d - x*y*(1-r)/(1-x^2))^2/(1-r) := by
      dsimp [d, r]
      field_simp [ne_of_gt hx, ne_of_gt hr']
      ring
    have hnonneg : 0 ≤ (p + x*y*u/(1-x^2))^2 + (q + x*y*v/(1-x^2))^2 +
          (d - x*y*(1-r)/(1-x^2))^2/(1-r) := by positivity
    linarith only [hidentity, hnonneg]
  have hcoef : b+c-b*r ≤ b*(1-x^2)+c := by
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr hxr)]
  have hdiv : y^2 / (1-x^2) * (1-x^2) = y^2 :=
    div_mul_cancel₀ _ (ne_of_gt hx)
  change y^2/(1-x^2) ≤ ((b+c)*(y^2+p^2+q^2) + c*d^2/(1-r))/(b+c-b*r)
  apply (le_div_iff₀ hden).mpr
  calc
    y^2/(1-x^2)*(b+c-b*r) ≤ y^2/(1-x^2)*(b*(1-x^2)+c) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = b*y^2+c*(y^2/(1-x^2)) := by
      conv_rhs => rw (occs := .pos [1]) [← hdiv]
      ring
    _ ≤ b*(y^2+p^2+q^2)+c*((y^2+p^2+q^2)+d^2/(1-r)) :=
      add_le_add (mul_le_mul_of_nonneg_left hy hb) (mul_le_mul_of_nonneg_left hsum hc)
    _ = _ := by ring

private theorem output_scalar
    {b c v a q : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : 0 < b+c)
    (hv : 0 ≤ v) (hv1 : v < 1) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hsum : a+q ≤ 1) (hq1 : q < 1) :
    ((b+c) + c*(a*v)/(1-q-a*v)) / ((b+c)-b*(q+a*v)) ≤
      (((b+c)/((b+c)-b*q)) / (1-v)) := by
  let z := a*v
  let Z := (1-q)*v
  have hz : 0 ≤ z := mul_nonneg ha hv
  have hzz : z ≤ Z := mul_le_mul_of_nonneg_right (by linarith) hv
  have hZ : 0 < 1-q-Z := by
    have h := mul_pos (sub_pos.mpr hq1) (sub_pos.mpr hv1)
    dsimp [Z]
    nlinarith only [h]
  have hz' : 0 < 1-q-z := by linarith
  have hdenZ : 0 < (b+c)-b*(q+Z) := by
    by_cases h : b = 0
    · subst b; simpa using hbc
    · nlinarith only [mul_pos (lt_of_le_of_ne hb (Ne.symm h)) hZ, hc]
  have hden : 0 < (b+c)-b*(q+z) := by
    nlinarith only [hdenZ, mul_nonneg hb (sub_nonneg.mpr hzz)]
  have hcenter : 0 < (b+c)-b*q := by
    nlinarith only [hden, mul_nonneg hb hz]
  have hfrac : z/(1-q-z) ≤ Z/(1-q-Z) := by
    exact div_le_div₀ (hz.trans hzz) hzz hZ (by linarith)
  have hnum : b+c+c*(z/(1-q-z)) ≤ b+c+c*(Z/(1-q-Z)) :=
    add_le_add_right (mul_le_mul_of_nonneg_left hfrac hc) _
  have horig :
      (b+c+c*(z/(1-q-z)))/((b+c)-b*(q+z)) ≤
        (b+c+c*(Z/(1-q-Z)))/((b+c)-b*(q+Z)) := by
    apply div_le_div₀ (by positivity) hnum hdenZ
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) hb) _
  change (b+c+c*z/(1-q-z))/((b+c)-b*(q+z)) ≤ _
  rw [mul_div_assoc]
  apply horig.trans
  have hV : 0 < 1-v := sub_pos.mpr hv1
  have hrel : 1-q-Z = (1-q)*(1-v) := by dsimp [Z]; ring
  have hrewrite : b+c+c*(Z/(1-q-Z)) = (b+c-b*v)/(1-v) := by
    rw [hrel]
    dsimp [Z]
    field_simp [ne_of_gt (sub_pos.mpr hq1), ne_of_gt hV]
    ring
  rw [hrewrite, div_div, div_div]
  apply (div_le_div_iff₀ (mul_pos hV hdenZ) (mul_pos hcenter hV)).mpr
  have hexpand :
      (b+c)*( (b+c)-b*(q+Z)) * (1-v) - (b+c-b*v)*((b+c)-b*q)*(1-v) =
        b*v*q*c*(1-v) := by dsimp [Z]; ring
  have hproduct : 0 ≤ b*v*q*c*(1-v) := by positivity
  nlinarith only [hexpand,hproduct]



private theorem dot_self (w : HiaiRuskaiBlochVector) :
    hiaiRuskaiBlochDot w w = (w 0)^2 + (w 1)^2 + (w 2)^2 := by
  unfold hiaiRuskaiBlochDot
  ring

private theorem extreme_den_pos {s r : ℝ} (hs : 0 ≤ s) (hr : r < 1) :
    0 < (1+s)^2-(1-s)^2*r := by
  have hdiff : (1+s)^2 - (1-s)^2 = 4*s := by ring
  by_cases hb : (1-s)^2 = 0
  · rw [hb, zero_mul, sub_zero]
    positivity
  · nlinarith only [hdiff, mul_pos (lt_of_le_of_ne (sq_nonneg (1-s)) (Ne.symm hb))
      (sub_pos.mpr hr), hs]

private theorem extreme_integrable (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (hμ : μ.restrict (Set.Icc (0 : ℝ) 1) = μ) (w y : HiaiRuskaiBlochVector)
    (hw : hiaiRuskaiBlochDot w w < 1) :
    MeasureTheory.Integrable (fun s => hiaiRuskaiExtremeForm s w y) μ := by
  have hcont : ContinuousOn (fun s => hiaiRuskaiExtremeForm s w y) (Set.Icc 0 1) := by
    unfold hiaiRuskaiExtremeForm
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · exact fun s hs => ne_of_gt (extreme_den_pos hs.1 hw)
  have hi := hcont.integrableOn_compact (μ := μ) isCompact_Icc
  change MeasureTheory.Integrable _ (μ.restrict _) at hi
  rwa [hμ] at hi

private theorem extreme_input_lower {s : ℝ} (hs : 0 ≤ s) {w y : HiaiRuskaiBlochVector}
    (hw : hiaiRuskaiBlochDot w w < 1) :
    (y 0)^2/(1-(w 0)^2) ≤ hiaiRuskaiExtremeForm s w y := by
  have hbc : (1-s)^2 + 4*s = (1+s)^2 := by ring
  have hpos : 0 < (1-s)^2 + 4*s := by rw [hbc]; positivity
  have h :=
    input_lower_scalar (b := (1-s)^2) (c := 4*s) (x := w 0) (u := w 1) (v := w 2)
      (y := y 0) (p := y 1) (q := y 2) (sq_nonneg _) (by positivity) hpos
      (dot_self w ▸ hw)
  rw [hbc] at h
  unfold hiaiRuskaiExtremeForm
  rw [dot_self w, dot_self y]
  exact h

private noncomputable def centerScale (α τ s : ℝ) : ℝ :=
  α^2 * ((1+s)^2/((1+s)^2-(1-s)^2*τ^2))

private theorem centerScale_nonneg (α τ s : ℝ) (hs : 0 ≤ s) (hτ : τ^2 < 1) :
    0 ≤ centerScale α τ s := by
  unfold centerScale
  exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (extreme_den_pos hs hτ).le)

private theorem output_vertex_radius {α τ : ℝ} {w : HiaiRuskaiBlochVector}
    (hα : 0 < α) (hparam : α^2 + τ^2 ≤ 1) (hw : hiaiRuskaiBlochDot w w < 1) :
    hiaiRuskaiBlochDot ![α*w 0, 0, τ] ![α*w 0, 0, τ] < 1 := by
  have hv : (w 0)^2 < 1 := by
    rw [dot_self] at hw
    nlinarith only [hw, sq_nonneg (w 1), sq_nonneg (w 2)]
  simp [dot_self, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  nlinarith only [hparam, mul_pos (sq_pos_of_pos hα) (sub_pos.mpr hv)]

private theorem extreme_output_upper {α τ s : ℝ} {w y : HiaiRuskaiBlochVector}
    (hs : 0 ≤ s) (hτ : τ^2 < 1) (hparam : α^2+τ^2 ≤ 1)
    (hw : hiaiRuskaiBlochDot w w < 1) :
    hiaiRuskaiExtremeForm s ![α*w 0, 0, τ] ![α*y 0, 0, 0] ≤
      ((y 0)^2/(1-(w 0)^2)) * centerScale α τ s := by
  have hw' : (w 0)^2 < 1 := by
    rw [dot_self] at hw
    nlinarith only [hw, sq_nonneg (w 1), sq_nonneg (w 2)]
  have hbc : (1-s)^2 + 4*s = (1+s)^2 := by ring
  have hpos : 0 < (1-s)^2 + 4*s := by rw [hbc]; positivity
  have h := output_scalar (b := (1-s)^2) (c := 4*s) (v := (w 0)^2)
    (a := α^2) (q := τ^2) (sq_nonneg _) (by positivity) hpos (sq_nonneg _) hw'
    (sq_nonneg _) (sq_nonneg _) hparam hτ
  rw [hbc] at h
  have h := mul_le_mul_of_nonneg_left h (show 0 ≤ α^2*(y 0)^2 by positivity)
  unfold hiaiRuskaiExtremeForm centerScale
  rw [dot_self, dot_self]
  simp [hiaiRuskaiBlochDot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at ⊢
  convert h using 1 <;> ring

private theorem extreme_center_input (s t : ℝ) (hs : 0 ≤ s) :
    hiaiRuskaiExtremeForm s 0 ![t,0,0] = t^2 := by
  simp [hiaiRuskaiExtremeForm, hiaiRuskaiBlochDot, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp [show 1+s ≠ 0 by positivity]

private theorem extreme_center_output (α τ s t : ℝ) :
    hiaiRuskaiExtremeForm s ![0,0,τ] ![α*t,0,0] = t^2 * centerScale α τ s := by
  simp [hiaiRuskaiExtremeForm, hiaiRuskaiBlochDot, centerScale, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  ring

private theorem extreme_input_norm {s : ℝ} (hs : 0 ≤ s) {w y : HiaiRuskaiBlochVector}
    (hw : hiaiRuskaiBlochDot w w < 1) :
    hiaiRuskaiBlochDot y y ≤ hiaiRuskaiExtremeForm s w y := by
  have hy : 0 ≤ hiaiRuskaiBlochDot y y := by rw [dot_self]; positivity
  have hx : 0 ≤ hiaiRuskaiBlochDot w w := by rw [dot_self]; positivity
  have hden := extreme_den_pos hs hw
  have hterm : 0 ≤ 4*s*(hiaiRuskaiBlochDot w y)^2/(1-hiaiRuskaiBlochDot w w) :=
    div_nonneg (by positivity) (sub_pos.mpr hw).le
  unfold hiaiRuskaiExtremeForm
  apply (le_div_iff₀ hden).mpr
  nlinarith only [hterm, mul_nonneg hy (mul_nonneg (sq_nonneg (1-s)) hx)]

open MeasureTheory

theorem center_optimal :
  ∀ (α τ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
    0 ≤ α → τ ≠ 0 → α^2 + τ^2 ≤ 1 →
    μ (Set.Icc (0 : ℝ) 1) = 1 →
    ∀ (t : ℝ), t ≠ 0 → ∀ (w y : HiaiRuskaiBlochVector),
      hiaiRuskaiBlochDot w w < 1 → y ≠ 0 →
        hiaiRuskaiContractionRatio μ α τ w y ≤
          hiaiRuskaiContractionRatio μ α τ 0 ![t, 0, 0] := by
  intro α τ μ _ hα _ hparam hmass t ht w y hw hy
  by_cases hαzero : α = 0
  · simp [hiaiRuskaiContractionRatio, hαzero]
  have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hαzero)
  have hτ : τ^2 < 1 := by nlinarith only [hparam, sq_pos_of_pos hαpos]
  have hae : ∀ᵐ s ∂μ, s ∈ Set.Icc (0 : ℝ) 1 := by
    apply ae_iff.mpr
    change μ (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [measure_compl measurableSet_Icc (measure_ne_top _ _), hmass, measure_univ, tsub_self]
  have hrestrict := Measure.restrict_eq_self_of_ae_mem hae
  let f := fun s => hiaiRuskaiExtremeForm s w y
  let g := fun s => hiaiRuskaiExtremeForm s ![α*w 0,0,τ] ![α*y 0,0,0]
  let g₀ := fun s => hiaiRuskaiExtremeForm s ![0,0,τ] ![α*t,0,0]
  let c := centerScale α τ
  let m := (y 0)^2/(1-(w 0)^2)
  have hf : Integrable f μ := extreme_integrable μ hrestrict w y hw
  have hg : Integrable g μ := extreme_integrable μ hrestrict _ _ (output_vertex_radius hαpos hparam hw)
  have hg₀ : Integrable g₀ μ := by
    apply extreme_integrable μ hrestrict
    simpa [dot_self, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using hτ
  have htpos : 0 < t^2 := sq_pos_of_ne_zero ht
  have hc : Integrable c μ := by
    have ht' : Integrable (fun s => (t^2)⁻¹ * g₀ s) μ := hg₀.const_mul _
    apply ht'.congr
    exact Filter.Eventually.of_forall (fun s => by
      simp [g₀, c, extreme_center_output, inv_mul_cancel_left₀ (ne_of_gt htpos)])
  have hc_nonneg : 0 ≤ ∫ s, c s ∂μ :=
    integral_nonneg_of_ae (hae.mono (fun s hs => centerScale_nonneg α τ s hs.1 hτ))
  have h_in : m ≤ ∫ s, f s ∂μ := by
    have hle := integral_mono_ae (integrable_const m) hf
      (hae.mono (fun s hs => extreme_input_lower hs.1 hw (y := y)))
    simpa using hle
  have h_norm : 0 < hiaiRuskaiBlochDot y y := by
    rw [dot_self]
    by_contra! h
    have h0 : y 0 = 0 := by nlinarith only [h,sq_nonneg (y 1),sq_nonneg (y 2)]
    have h1 : y 1 = 0 := by nlinarith only [h,sq_nonneg (y 0),sq_nonneg (y 2)]
    have h2 : y 2 = 0 := by nlinarith only [h,sq_nonneg (y 0),sq_nonneg (y 1)]
    apply hy
    funext i
    fin_cases i
    all_goals assumption
  have h_integral_pos : 0 < ∫ s, f s ∂μ := by
    apply h_norm.trans_le
    have hle := integral_mono_ae (integrable_const (hiaiRuskaiBlochDot y y)) hf
      (hae.mono (fun s hs => extreme_input_norm hs.1 hw (y := y)))
    simpa using hle
  have h_out : (∫ s, g s ∂μ) ≤ m * (∫ s, c s ∂μ) := by
    have hle := integral_mono_ae hg (hc.const_mul m)
      (hae.mono (fun s hs => extreme_output_upper hs.1 hτ hparam hw (y := y)))
    rwa [integral_const_mul] at hle
  have hcenter_num : (∫ s, g₀ s ∂μ) = t^2 * (∫ s, c s ∂μ) := by
    simp only [g₀, c, extreme_center_output, integral_const_mul]
  have hcenter_den : (∫ s, hiaiRuskaiExtremeForm s 0 ![t,0,0] ∂μ) = t^2 := by
    have h := integral_congr_ae (hae.mono (fun s hs => extreme_center_input s t hs.1))
    simpa using h
  unfold hiaiRuskaiContractionRatio hiaiRuskaiMetricForm
  simp only [hαzero, ite_false, Pi.zero_apply, mul_zero]
  change (∫ s, g s ∂μ) / (∫ s, f s ∂μ) ≤
    (∫ s, g₀ s ∂μ) / (∫ s, hiaiRuskaiExtremeForm s 0 ![t,0,0] ∂μ)
  rw [hcenter_num, hcenter_den, mul_comm (t^2), mul_div_cancel_right₀ _ (ne_of_gt htpos)]
  apply (div_le_iff₀ h_integral_pos).mpr
  exact h_out.trans (by simpa [mul_comm] using (mul_le_mul_of_nonneg_right h_in hc_nonneg))

end HiaiRuskaiCenter
