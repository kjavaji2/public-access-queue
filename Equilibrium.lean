import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Independent mixed pricing with participation. A bid law is a finite
   subprobability measure on the reals. Missing mass is refusal. No
   assumption about support endpoints, symmetry, uniqueness, densities,
   absence of ties or continuity of the bid distribution. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace QuoteGame

-- Almost all draws lie in S. Some point of S has arbitrarily small
-- strict upper tail, even if the maximum is an atom.
theorem small_tail (μ : Measure ℝ) [IsFiniteMeasure μ] {S : Set ℝ}
    (ne : S.Nonempty) (bd : BddAbove S) (h : ∀ᵐ x ∂μ, x ∈ S)
    {ε : ℝ} (he : 0 < ε) : ∃ x ∈ S, (μ (Ioi x)).toReal < ε := by
  have hz : ∀ A : Set ℝ, (∀ y ∈ S, y ∉ A) → μ A = 0 := by
    intro A ha
    exact measure_mono_null (fun y hy hy' => ha y hy' hy) (ae_iff.mp h)
  by_cases hm : sSup S ∈ S
  · refine ⟨sSup S, hm, ?_⟩
    rw [hz (Ioi (sSup S)) (fun y hy => not_lt.mpr (le_csSup bd hy)), ENNReal.zero_toReal]
    exact he
  obtain ⟨u, mono, lim, mem⟩ := exists_seq_tendsto_sSup ne bd
  let A : ℕ → Set ℝ := fun n => Ioi (u n)
  have zero : μ (⋂ n, A n) = 0 := by
    apply hz
    intro y hy hy'
    have hs : sSup S ≤ y := le_of_tendsto lim (eventually_of_forall
      (fun n => le_of_lt (show u n < y from mem_iInter.mp hy' n)))
    exact hm ((le_antisymm hs (le_csSup bd hy)) ▸ hy)
  have ht := tendsto_measure_iInter (μ := μ) (s := A)
    (fun _ => measurableSet_Ioi) (fun _ _ hmn => Ioi_subset_Ioi (mono hmn))
    ⟨0, measure_ne_top _ _⟩
  rw [zero] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.zero_toReal] at ht'
  obtain ⟨n,hn⟩ := (ht'.eventually (gt_mem_nhds he)).exists
  exact ⟨u n,mem n,hn⟩

structure Law where
  μ : Measure ℝ
  finite : IsFiniteMeasure μ
  bound : (μ univ).toReal ≤ 1

attribute [instance] Law.finite
def a (P : Law) := 1 - (P.μ univ).toReal
def tail (P : Law) (s : Set ℝ) := a P + (P.μ s).toReal
def win (P : Law) (x : ℝ) := (tail P (Ici x) + tail P (Ioi x))/2

theorem rates (P : Law) : 0 ≤ a P ∧ a P ≤ 1 :=
  ⟨sub_nonneg.mpr P.bound,sub_le_self _ ENNReal.toReal_nonneg⟩

theorem tail_bounds (P : Law) (s : Set ℝ) : a P ≤ tail P s ∧ tail P s ≤ 1 := by
  have h : (P.μ s).toReal ≤ (P.μ univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ s))
  unfold tail a
  exact ⟨le_add_of_nonneg_right ENNReal.toReal_nonneg, by linarith⟩

theorem tail_order (P : Law) {s t : Set ℝ} (h : s ⊆ t) : tail P s ≤ tail P t :=
  add_le_add_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)) _

theorem win_bounds (P : Law) (x : ℝ) : a P ≤ win P x ∧ win P x ≤ 1 := by
  unfold win
  constructor <;> linarith [(tail_bounds P (Ici x)).1, (tail_bounds P (Ici x)).2,
    (tail_bounds P (Ioi x)).1,(tail_bounds P (Ioi x)).2]

-- U is the firm's value plus f+d. The shifted payoff from refusing
-- is f+d*a Q, that from a feasible bid x is x*win Q x.
structure Reply (P Q : Law) (M f d U : ℝ) : Prop where
  refuse : f + d*a Q ≤ U
  mix : 0 < a P → U = f + d*a Q
  dev : ∀ x : ℝ, 0 ≤ x → x ≤ M → x * win Q x ≤ U
  best : ∀ᵐ x ∂P.μ, 0 ≤ x ∧ x ≤ M ∧ x * win Q x = U

variable {P Q : Law} {M f d U V : ℝ}

-- Undercutting arbitrarily closely takes all the mass tied at x.
theorem undercut (h : Reply P Q M f d U) (u : 0 < U)
    {x : ℝ} (hx : x ≤ M) : x * tail Q (Ici x) ≤ U := by
  by_contra! hn
  have hp : 0 < tail Q (Ici x) := by
    have nn := (rates Q).1.trans (tail_bounds Q (Ici x)).1
    exact lt_of_le_of_ne nn (by intro hh; rw [← hh] at hn; linarith)
  obtain ⟨y,hy,yx⟩ := exists_between ((div_lt_iff hp).mpr hn)
  have yp : 0 ≤ y := (div_pos u hp).le.trans hy.le
  have h1 := tail_order Q (Ioi_subset_Ici_self (a := y))
  have h2 : tail Q (Ici x) ≤ tail Q (Ioi y) :=
    tail_order Q (fun _ hz => lt_of_lt_of_le yx hz)
  have hw : tail Q (Ici x) ≤ win Q y := by unfold win; linarith
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left hw yp).trans
    (h.dev y yp (yx.le.trans hx)))) ((div_lt_iff hp).mp hy)

theorem positive (h : Reply P Q M f d U) (hf : 0 < f) (hd : 0 ≤ d) :
    0 < U := lt_of_lt_of_le (by linarith [mul_nonneg hd (rates Q).1]) h.refuse

theorem ceiling (h : Reply P Q M f d U) (ha : a P < 1) : U ≤ M := by
  haveI : (ae P.μ).NeBot := ae_neBot.mpr (by
    intro he; unfold a at ha; simp [he] at ha)
  obtain ⟨x,xp,xm,e⟩ := h.best.exists
  exact e ▸ (le_trans (mul_le_of_le_one_right xp (win_bounds Q x).2) xm)

theorem lower (h : Reply P Q M f d U) (g : Reply Q P M f d V)
    (hf : 0 < f) (hd : 0 ≤ d) (ha : a P < 1) : U ≤ V := by
  have prob : P.μ univ ≤ P.μ (Ici U) := by
    apply measure_mono_ae
    filter_upwards [h.best] with x hx
    intro _
    exact show U ≤ x from hx.2.2 ▸ (mul_le_of_le_one_right hx.1 (win_bounds Q x).2)
  have t : tail P (Ici U) = 1 := by
    have hh := ENNReal.toReal_mono (measure_ne_top _ _) prob
    apply le_antisymm (tail_bounds _ _).2
    unfold tail a; linarith
  simpa [t] using undercut g (positive g hf hd) (ceiling h ha)
theorem cap (h : Reply P Q M f d U) (hm : 0 < M) : M*a Q ≤ U :=
  (mul_le_mul_of_nonneg_left (win_bounds Q M).1 hm.le).trans (h.dev M hm.le le_rfl)

theorem other_active (h : Reply P Q M f d U) (g : Reply Q P M f d V)
    (hf : 0 < f) (hm : f < M) (hd : 0 ≤ d) (ha : a P < 1) : a Q < 1 := by
  by_contra! bad
  have one := le_antisymm (rates Q).2 bad
  have H := h.refuse
  have G := g.mix (by linarith)
  have A := cap h (hf.trans hm)
  rw [one] at H A
  have b := lower h g hf hd ha
  rcases hd.eq_or_lt with e|e
  · rw [← e] at G; linarith
  · nlinarith [mul_lt_mul_of_pos_left ha e]

theorem strict_tail (h : Reply P Q M f d U) (hu : 0 < U)
    {x : ℝ} (_hx : 0 ≤ x) (xm : x ≤ M) (e : x * win Q x = U) :
    U ≤ M*tail Q (Ioi x) := by
  have t := undercut h hu xm
  have p := (rates Q).1.trans (tail_bounds Q (Ioi x)).1
  unfold win at e
  nlinarith [mul_le_mul_of_nonneg_right xm p]

theorem upper (h : Reply P Q M f d U) (g : Reply Q P M f d U)
    (hu : 0 < U) (hm : 0 < M) (ha : a P < 1) (order : a P ≤ a Q) :
    U ≤ M*a Q := by
  by_contra! bad
  let S := {x : ℝ | 0 ≤ x ∧ x ≤ M ∧ (x*win Q x = U ∨ x*win P x = U)}
  have h1 : ∀ᵐ x ∂P.μ, x ∈ S :=
    h.best.mono (fun x hx => ⟨hx.1,hx.2.1,Or.inl hx.2.2⟩)
  have h2 : ∀ᵐ x ∂Q.μ, x ∈ S :=
    g.best.mono (fun x hx => ⟨hx.1,hx.2.1,Or.inr hx.2.2⟩)
  haveI : (ae P.μ).NeBot := ae_neBot.mpr (by
    intro he; unfold a at ha; simp [he] at ha)
  obtain ⟨x,hx,hs⟩ := small_tail (P.μ+Q.μ) (S := S) h1.exists
    ⟨M,fun _ hy => hy.2.1⟩ (ae_add_measure_iff.mpr ⟨h1,h2⟩)
    (div_pos (sub_pos.mpr bad) hm)
  rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hs
  have ht := (lt_div_iff hm).mp hs
  rcases hx with ⟨xp,xm,e|e⟩
  · have hi := strict_tail h hu xp xm e
    unfold tail at hi
    nlinarith [mul_nonneg hm.le (show 0 ≤ (P.μ (Ioi x)).toReal from ENNReal.toReal_nonneg)]
  · have hi := strict_tail g hu xp xm e
    unfold tail at hi
    nlinarith [mul_le_mul_of_nonneg_left order hm.le,
      mul_nonneg hm.le (show 0 ≤ (Q.μ (Ioi x)).toReal from ENNReal.toReal_nonneg)]

theorem ordered_active (h : Reply P Q M f d U) (g : Reply Q P M f d V)
    (hf : 0 < f) (hm : f < M) (hd : 0 ≤ d) (ha : a P < 1) (order : a P ≤ a Q) :
    d < M-f ∧ a Q = f/(M-d) ∧ (0 < d → a P = a Q) ∧ U = M*a Q ∧ V = U := by
  have hb := other_active h g hf hm hd ha
  have e := le_antisymm (lower g h hf hd hb) (lower h g hf hd ha)
  subst V
  have hp := positive h hf hd
  have top := le_antisymm (upper h g hp (hf.trans hm) ha order) (cap h (hf.trans hm))
  have qp : 0 < a Q := by
    exact pos_of_mul_pos_right (top ▸ hp : 0 < M*a Q) (hf.trans hm).le
  have av := g.mix qp
  have eq : 0 < d → a P = a Q := by
    intro dp
    apply le_antisymm order
    by_contra! lt
    linarith [mul_lt_mul_of_pos_left lt dp, h.refuse]
  have id : (M-d)*a Q = f := by
    rcases hd.eq_or_lt with z|p
    · rw [← z] at av ⊢; nlinarith
    · rw [eq p] at av; nlinarith
  have md : 0 < M-d := pos_of_mul_pos_left (by rw [id]; exact hf : 0 < (M-d)*a Q) qp.le
  exact ⟨by nlinarith [mul_lt_mul_of_pos_left hb md],
    (eq_div_iff md.ne').2 (by nlinarith),eq,top,rfl⟩
def rate (M f d : ℝ) := if d < M - f then f/(M-d) else 1

/-- Asymmetric strategies are allowed. At a zero continuation cost the
    maximum abstention rate is identified, but not each individual rate.
    Subtract f+d from U,V to recover original (unshifted) payoffs. -/
theorem all_equilibria (h : Reply P Q M f d U) (g : Reply Q P M f d V)
    (hf : 0 < f) (hm : f < M) (hd : 0 ≤ d) :
    max (a P) (a Q) = rate M f d ∧
    (0 < d → a P = a Q) ∧
    U-(f+d) = -d*(1-rate M f d) ∧ V = U := by
  have hv : 0 < M := hf.trans hm
  by_cases hp : a P < 1
  · have hq := other_active h g hf hm hd hp
    have aux : ∀ {A C : Law} {u v : ℝ}, Reply A C M f d u → Reply C A M f d v →
        a A < 1 → a A ≤ a C →
        a C = rate M f d ∧ (0 < d → a A = a C) ∧
        u-(f+d) = -d*(1-rate M f d) ∧ v = u := by
      intro A C u v hr gr ha ha'
      obtain ⟨hb,eq,sym,ub,vu⟩ := ordered_active hr gr hf hm hd ha ha'
      have r : a C = rate M f d := by simpa [rate,if_pos hb] using eq
      refine ⟨r,sym,?_,vu⟩
      have prod := (eq_div_iff (by linarith : M-d ≠ 0)).mp eq
      rw [← r]; nlinarith
    rcases le_total (a P) (a Q) with l|l
    · rw [max_eq_right l]; exact aux h g hp l
    · obtain ⟨r,e,c,v⟩ := aux g h hq l
      rw [max_eq_left l]
      exact ⟨r,fun hh => (e hh).symm,by rw [v]; exact c,v.symm⟩
  · have p := le_antisymm (rates P).2 (le_of_not_gt hp)
    have q := le_antisymm (rates Q).2 (le_of_not_gt
      (fun hn => hp (other_active g h hf hm hd hn)))
    have hp' := h.mix (by linarith)
    have hq' := g.mix (by linarith)
    have hcap := cap h hv
    have hb : ¬ d < M-f := by rw [q] at hp' hcap; linarith
    simp [rate,hb,p,q,hp',hq']

def emptyLaw : Law := ⟨0,by infer_instance,by simp⟩

theorem refusal_exists (hb : M-f ≤ d) :
    Reply emptyLaw emptyLaw M f d (f+d) := by
  constructor
  · simp [a,emptyLaw]
  · intro _; simp [a,emptyLaw]
  · intro x hx xm
    exact (mul_le_of_le_one_right hx (win_bounds emptyLaw x).2).trans (by linarith)
  · simp [emptyLaw]

#print axioms all_equilibria
#print axioms refusal_exists
end QuoteGame
