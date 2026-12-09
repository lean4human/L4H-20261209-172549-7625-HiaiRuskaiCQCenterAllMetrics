import Mathlib

open MeasureTheory

abbrev HiaiRuskaiBlochVector := Fin 3 → ℝ

def hiaiRuskaiBlochDot (w y : HiaiRuskaiBlochVector) : ℝ :=
  w 0 * y 0 + w 1 * y 1 + w 2 * y 2

/-- The quadratic form of the extreme kernel, divided by four for a trace-one state.
Uses the Bloch formula in Appendix B.2.7, with the denominator from (69). -/
noncomputable def hiaiRuskaiExtremeForm (s : ℝ) (w y : HiaiRuskaiBlochVector) : ℝ :=
  let radiusSq := hiaiRuskaiBlochDot w w
  let xi := (1 + s)^2 - (1 - s)^2 * radiusSq
  ((1 + s)^2 * hiaiRuskaiBlochDot y y +
    4 * s * (hiaiRuskaiBlochDot w y)^2 / (1 - radiusSq)) / xi

/-- Equation (8) represents each metric kernel by a probability measure on the unit interval. -/
noncomputable def hiaiRuskaiMetricForm (μ : Measure ℝ) (w y : HiaiRuskaiBlochVector) : ℝ :=
  ∫ s, hiaiRuskaiExtremeForm s w y ∂μ

/-- The quotient in (19) in Bloch coordinates. At the singular-output endpoints the
channel has the same output for every input and the output form on its support is zero. -/
noncomputable def hiaiRuskaiContractionRatio (μ : Measure ℝ) (α τ : ℝ)
    (w y : HiaiRuskaiBlochVector) : ℝ := by
  classical
  exact if α = 0 then 0 else
    hiaiRuskaiMetricForm μ ![α * w 0, 0, τ] ![α * y 0, 0, 0] /
      hiaiRuskaiMetricForm μ w y

/-- The center and any nonzero first-axis tangent attain the supremum. -/
def wishpool_target_prop : Prop :=
  ∀ (α τ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
    0 ≤ α → τ ≠ 0 → α^2 + τ^2 ≤ 1 →
    μ (Set.Icc (0 : ℝ) 1) = 1 →
    ∀ (t : ℝ), t ≠ 0 → ∀ (w y : HiaiRuskaiBlochVector),
      hiaiRuskaiBlochDot w w < 1 → y ≠ 0 →
        hiaiRuskaiContractionRatio μ α τ w y ≤
          hiaiRuskaiContractionRatio μ α τ 0 ![t, 0, 0]
