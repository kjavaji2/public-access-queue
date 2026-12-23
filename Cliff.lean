import Dynamic
noncomputable section
open Filter Topology AccessQueue Dynamic
namespace Cliff

def d (R f : ℝ) (n : ℕ) := (1/2 : ℝ)*(path 1 f R (1/2) n).1
def w (R f : ℝ) (n : ℕ) := (path 1 f R (1/2) n).2

theorem approach {R : ℝ} {n : ℕ}
    (h : ∀ i : ℕ, i < n → R*(1-(1/2 : ℝ)^i) < 1) :
    Tendsto (fun f => d R f n) (𝓝 0) (𝓝 (R*(1-(1/2 : ℝ)^n))) ∧
    Tendsto (fun f => w R f n) (𝓝 0) (𝓝 (n : ℝ)) := by
  induction n with
  | zero => simp [d,w,path,tendsto_const_nhds]
  | succ t ih =>
    obtain ⟨ht,hw⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have lt := h t (Nat.lt_succ_self t)
    have id0 : Tendsto (fun f : ℝ => f) (𝓝 0) (𝓝 0) := tendsto_id
    have one : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝 0) (𝓝 1) := tendsto_const_nhds
    have br : ∀ᶠ f in 𝓝 (0:ℝ), d R f t < 1-f :=
      ht.eventually_lt (one.sub id0) (by simpa using lt)
    have rat := id0.div (one.sub ht) (sub_pos.mpr lt).ne'
    rw [zero_div] at rat
    have sil : Tendsto (fun f => silence 1 f (d R f t)) (𝓝 0) (𝓝 0) :=
      rat.congr' (br.mono (fun f hh => (if_pos hh).symm))
    have r0 : Tendsto (fun _ : ℝ => R) (𝓝 0) (𝓝 R) := tendsto_const_nhds
    have half : Tendsto (fun _ : ℝ => (1/2:ℝ)) (𝓝 0) (𝓝 (1/2:ℝ)) := tendsto_const_nhds
    have hd := half.mul (r0.add (ht.mul (one.sub sil)))
    have hcount := one.add ((one.sub (sil.pow 2)).mul hw)
    constructor
    · rw [show R*(1-(1/2:ℝ)^(t+1)) =
        1/2*(R+R*(1-(1/2:ℝ)^t)*(1-0)) from by rw [pow_succ]; ring]
      exact hd
    · rw [show ((t+1:ℕ):ℝ) = 1+(1-(0:ℝ)^2)*(t:ℝ) by push_cast; ring]
      exact hcount

-- For every k, the same positive bid cost and the same market parameters
-- apply to both lists. Quantification over outcomes includes asymmetric play.
theorem arbitrary_drop (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ R f : ℝ, 1 < R ∧ 0 < f ∧ f < 1 ∧
      (∀ l r y, Outcome 1 f R (1/2) k l r y → (k:ℝ)-ε < y) ∧
      (∀ l r y, Outcome 1 f R (1/2) (k+1) l r y → y = 1) := by
  let x := (1/2:ℝ)^k
  let R := 1+(3/2:ℝ)*x
  have xp : 0 < x := pow_pos (by norm_num) _
  have xl : x ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have rp : 1 < R := by dsimp [R]; linarith
  have cross : 1 < R*(1-(1/2:ℝ)^k) := by
    change 1 < (1+3/2*x)*(1-x)
    nlinarith
  have pre : ∀ i : ℕ, i < k → R*(1-(1/2:ℝ)^i) < 1 := by
    intro i hi
    have cmp : x ≤ (1/2:ℝ)^(i+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
    rw [pow_succ] at cmp
    have cmp' : 1-(1/2:ℝ)^i ≤ 1-2*x := by linarith
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left cmp' (by linarith : 0 ≤ R))
    change (1+3/2*x)*(1-2*x) < 1
    nlinarith
  obtain ⟨hd,hw⟩ := approach pre
  have all : ∀ᶠ f in 𝓝[>] (0:ℝ), 0 < f ∧ f < 1 ∧ 1 < d R f k ∧
      (k:ℝ)-ε < w R f k := by
    apply Eventually.and self_mem_nhdsWithin
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (gt_mem_nhds (by norm_num : (0:ℝ)<1) : ∀ᶠ f in 𝓝 (0:ℝ), f < 1).and
      ((hd.eventually (lt_mem_nhds cross)).and
        (hw.eventually (lt_mem_nhds (by linarith : (k:ℝ)-ε < k))))
  obtain ⟨f,fp,fl,dc,wc⟩ := all.exists
  have loss : 1-f < R := by linarith
  refine ⟨R,f,rp,fp,fl,?_,?_⟩
  · intro l r y o
    have eq := (recursion fp fl loss (by norm_num) o).2.1
    unfold w at wc
    rw [← eq] at wc
    exact wc
  · intro l r y o
    have eq := (recursion fp fl loss (by norm_num) o).2.1
    have cut : 1-f ≤ d R f k := by linarith
    rw [path,reset 1 f R (1/2) _ cut] at eq
    exact (Prod.mk.inj eq).2

#print axioms arbitrary_drop
end Cliff
