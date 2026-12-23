import Equilibrium
import Mathlib.MeasureTheory.Measure.Stieltjes
noncomputable section
open Function Set Filter MeasureTheory Topology
namespace QuoteGame

-- This constructs a continuous bid subdistribution by its Stieltjes
-- measure and verifies the equilibrium directly for every price deviation.
theorem cdf_law {l M : ℝ} (hl : 0 < l) (hM : l < M) :
    ∃ P : Law, a P = l/M ∧ (∀ᵐ x ∂P.μ, l ≤ x ∧ x ≤ M) ∧
      ∀ x : ℝ, l ≤ x → x ≤ M → win P x = l/x := by
  have mp := hl.trans hM
  let c : ℝ → ℝ := fun x => min M (max l x)
  have cp : ∀ x, 0 < c x := fun x => lt_min mp (hl.trans_le (le_max_left _ _))
  have cm : Monotone c := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)
  let F : ℝ → ℝ := fun x => 1 - l/c x
  have cf : Continuous F := continuous_const.sub
    (continuous_const.div (continuous_const.min (continuous_const.max continuous_id))
      (fun x => (cp x).ne'))
  have mf : Monotone F := by
    intro x y h
    exact sub_le_sub_left ((div_le_div_iff (cp y) (cp x)).mpr
      (mul_le_mul_of_nonneg_left (cm h) hl.le)) _
  let G : StieltjesFunction := ⟨F,mf,fun x => cf.continuousAt.continuousWithinAt⟩
  have flip : ∀ x, leftLim G x = G x := fun x =>
    leftLim_eq_of_tendsto (NeBot.ne (by infer_instance)) (cf.continuousAt.continuousWithinAt (s := Iio x))
  have bot : ∀ x, x ≤ l → G x = 0 := by
    intro x hx
    change 1-l/(min M (max l x)) = 0
    rw [max_eq_left hx, min_eq_right hM.le, div_self hl.ne',sub_self]
  have top : ∀ x, M ≤ x → G x = 1-l/M := by
    intro x hx
    change 1-l/(min M (max l x)) = _
    rw [min_eq_left (hx.trans (le_max_right _ _))]
  have lo : Tendsto G atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot l).mono fun x hx => (bot x hx).symm)
  have hi : Tendsto G atTop (𝓝 (1-l/M)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun x hx => (top x hx).symm)
  have total : (G.measure univ).toReal = 1-l/M := by
    rw [G.measure_univ lo hi,sub_zero,ENNReal.toReal_ofReal
      (sub_nonneg.mpr ((div_le_one mp).mpr hM.le))]
  let P : Law := ⟨G.measure,G.isFiniteMeasure lo hi,
    total.le.trans (sub_le_self _ (div_pos hl mp).le)⟩
  have abst : a P = l/M := by
    change 1-(G.measure univ).toReal = _
    rw [total]; ring
  refine ⟨P, abst, ?_, ?_⟩
  · have low : G.measure (Iic l) = 0 := by
      rw [G.measure_Iic lo, bot l le_rfl]; simp
    have high : G.measure (Ici M) = 0 := by
      rw [G.measure_Ici hi,flip M,top M le_rfl]; simp
    apply ae_iff.mpr
    apply measure_mono_null _ (measure_union_null low high)
    intro x hx
    by_cases e : x ≤ l
    · exact Or.inl e
    · exact Or.inr (show M ≤ x from le_of_not_ge (fun m => hx ⟨(lt_of_not_ge e).le,m⟩))
  · intro x xl xm
    have atom : G.measure {x} = 0 := by
      rw [G.measure_singleton, flip]; simp
    have nt : ∀ᵐ y ∂G.measure, y ≠ x := by
      rw [ae_iff]; simpa using atom
    have same : G.measure (Ioi x) = G.measure (Ici x) := by
      apply measure_congr
      filter_upwards [nt] with y hy
      exact propext (show x < y ↔ x ≤ y from lt_iff_le_not_le.trans
        ⟨And.left,fun h => ⟨h,fun hh => hy (le_antisymm hh h)⟩⟩)
    have val : G x = 1-l/x := by
      change 1-l/(min M (max l x)) = _
      rw [max_eq_right xl,min_eq_right xm]
    have tailval : (G.measure (Ici x)).toReal = l/x-l/M := by
      rw [G.measure_Ici hi,flip,val,ENNReal.toReal_ofReal]
      · ring
      · exact sub_nonneg.mpr (sub_le_sub_left
          ((div_le_div_iff mp (hl.trans_le xl)).mpr
            (mul_le_mul_of_nonneg_left xm hl.le)) _)
    unfold win tail
    rw [abst]
    change ((l/M+(G.measure (Ici x)).toReal)+(l/M+(G.measure (Ioi x)).toReal))/2 = _
    rw [same,tailval]; ring
theorem symmetric_exists {M f d : ℝ} (hf : 0 < f) (hm : f < M) (_hd : 0 ≤ d) :
    ∃ (P : Law) (U : ℝ), Reply P P M f d U ∧ a P = rate M f d := by
  by_cases hb : d < M-f
  · have mp := hf.trans hm
    have dp : 0 < M-d := by linarith
    let b := f/(M-d)
    have bp : 0 < b := div_pos hf dp
    have bl : b < 1 := (div_lt_one dp).mpr (by linarith)
    let l := M*b
    have lp : 0 < l := mul_pos mp bp
    have lm : l < M := mul_lt_of_lt_one_right mp bl
    obtain ⟨P, pa, mass, ww⟩ := cdf_law lp lm
    have ab : a P = b := by rw [pa]; change M*b/M=b; field_simp
    have fee : l = f+d*a P := by
      rw [ab]; change M*(f/(M-d))=f+d*(f/(M-d)); field_simp; ring
    have val : ∀ x : ℝ, l ≤ x → x ≤ M → x*win P x = l := by
      intro x xl xm
      rw [ww x xl xm]
      have pos := lp.trans_le xl
      field_simp
    refine ⟨P,l,?_,by simpa [rate,if_pos hb] using ab⟩
    refine ⟨fee.ge,fun _ => fee,?_,?_⟩
    · intro x xp xm
      rcases le_total l x with h|h
      · exact (val x h xm).le
      · exact (mul_le_of_le_one_right xp (win_bounds P x).2).trans h
    · exact mass.mono fun x hx => ⟨lp.le.trans hx.1,hx.2,val x hx.1 hx.2⟩
  · exact ⟨emptyLaw,f+d,refusal_exists (le_of_not_gt hb),by simp [a,emptyLaw,rate,hb]⟩

#print axioms symmetric_exists
end QuoteGame
