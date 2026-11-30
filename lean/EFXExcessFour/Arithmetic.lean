module

public import Mathlib

/-!
# Exact arithmetic used in the excess-four EFX manuscript

This file proves only the local real-arithmetic implications listed below.
It does not assert the EFX existence theorem, establish that a particular
allocation satisfies a case's hypotheses, or prove any path/matching claim.

The original checkers treat every named quantity as a positive real number.
That convention is explicit in every theorem here. Juxtaposition in the
source records denotes addition, including repeated letters. In generated
statements `u` is the value of alpha and `v` is the value of beta; uppercase
letters retain their source meanings. There are no comparisons across agents.

The file contains the 308 conclusions in case-audit/row-checks.txt, the 43
conclusions checked by check_short.py (including the source-standby table),
and all six fixed-holder certificates from check_tables.py. Each source row
is represented by one theorem; a row with several conclusions returns their
conjunction. Every proof is reconstructed by linarith and checked by Lean.
-/

set_option linter.unusedVariables false

@[expose] public section

namespace EFXExcessFour.Arithmetic

/-- case-audit/row-checks.txt: B.1 pair improvement at b.
Source premises: d>py.
Source conclusions: dv>yv. -/
theorem appendix_b_1_pair_improvement_at_b
    {d p v y : ℝ}
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : d > p + y)
    : d + v > y + v := by
  linarith

/-- case-audit/row-checks.txt: B.5 high entry covers the old menu.
Source premises: r>=d; d>xuv; d>py; d>e.
Source conclusions: r>xu; r>xv; r>uv; r>p; r>y; r>=d; r>e. -/
theorem appendix_b_5_high_entry_covers_the_old_menu
    {d e p r u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : r >= d)
    (h2 : d > x + u + v)
    (h3 : d > p + y)
    (h4 : d > e)
    : r > x + u ∧ r > x + v ∧ r > u + v ∧ r > p ∧ r > y ∧ r >= d ∧ r > e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.7 low versus high entry.
Source premises: r<d; z>dm.
Source conclusions: z>d; z>r. -/
theorem appendix_b_7_low_versus_high_entry
    {d m r z : ℝ}
    (pos_d : 0 < d)
    (pos_m : 0 < m)
    (pos_r : 0 < r)
    (pos_z : 0 < z)
    (h1 : r < d)
    (h2 : z > d + m)
    : z > d ∧ z > r := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.9 role exchange, source a.
Source premises: d>px; d>yvu.
Source conclusions: du>xu. -/
theorem appendix_b_9_role_exchange_source_a
    {d p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : d > p + x)
    (h2 : d > y + v + u)
    : d + u > x + u := by
  linarith

/-- case-audit/row-checks.txt: B.13 singleton after high-low separation.
Source premises: z>dm; r<d; d>py; d>xuv; d>e.
Source conclusions: z>r; z>x; z>u; z>y; z>v; z>p; z>e; z>d. -/
theorem appendix_b_13_singleton_after_high_low_separation
    {d e m p r u v x y z : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_m : 0 < m)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (pos_z : 0 < z)
    (h1 : z > d + m)
    (h2 : r < d)
    (h3 : d > p + y)
    (h4 : d > x + u + v)
    (h5 : d > e)
    : z > r ∧ z > x ∧ z > u ∧ z > y ∧ z > v ∧ z > p ∧ z > e ∧ z > d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.14 c covers old A.
Source premises: d>xuv.
Source conclusions: dp>xu. -/
theorem appendix_b_14_c_covers_old_a
    {d p u v x : ℝ}
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : d > x + u + v)
    : d + p > x + u := by
  linarith

/-- case-audit/row-checks.txt: B.15 failed final test.
Source premises: eh>dp; d>r.
Source conclusions: eh>d; eh>r. -/
theorem appendix_b_15_failed_final_test
    {d e h p r : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_h : 0 < h)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (h1 : e + h > d + p)
    (h2 : d > r)
    : e + h > d ∧ e + h > r := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.18 pool-bottom exclusion at xi.
Source premises: px>U; U>=vx.
Source conclusions: p>v. -/
theorem appendix_b_18_pool_bottom_exclusion_at_xi
    {U p v x : ℝ}
    (pos_U : 0 < U)
    (pos_p : 0 < p)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : p + x > U)
    (h2 : U >= v + x)
    : p > v := by
  linarith

/-- case-audit/row-checks.txt: B.18 pool-bottom exclusion at zeta.
Source premises: py>U; U>=uy.
Source conclusions: p>u. -/
theorem appendix_b_18_pool_bottom_exclusion_at_zeta
    {U p u y : ℝ}
    (pos_U : 0 < U)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_y : 0 < y)
    (h1 : p + y > U)
    (h2 : U >= u + y)
    : p > u := by
  linarith

/-- case-audit/row-checks.txt: B.22 marked row rejects Q, L is the larger A-good.
Source premises: d>pL; L>=x.
Source conclusions: d>px. -/
theorem appendix_b_22_marked_row_rejects_q_l_is_the_larger_a_good
    {L d p x : ℝ}
    (pos_L : 0 < L)
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_x : 0 < x)
    (h1 : d > p + L)
    (h2 : L >= x)
    : d > p + x := by
  linarith

/-- case-audit/row-checks.txt: B.24 reversed improvement at a.
Source premises: d>px.
Source conclusions: du>xu. -/
theorem appendix_b_24_reversed_improvement_at_a
    {d p u x : ℝ}
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : d > p + x)
    : d + u > x + u := by
  linarith

/-- case-audit/row-checks.txt: B.26 reversed high entry.
Source premises: r>=d; d>yvu; d>px; d>e.
Source conclusions: r>yv; r>yu; r>vu; r>p; r>x; r>e. -/
theorem appendix_b_26_reversed_high_entry
    {d e p r u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : r >= d)
    (h2 : d > y + v + u)
    (h3 : d > p + x)
    (h4 : d > e)
    : r > y + v ∧ r > y + u ∧ r > v + u ∧ r > p ∧ r > x ∧ r > e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.31 high-low separation.
Source premises: z>dm; r<d.
Source conclusions: z>r; z>d. -/
theorem appendix_b_31_high_low_separation
    {d m r z : ℝ}
    (pos_d : 0 < d)
    (pos_m : 0 < m)
    (pos_r : 0 < r)
    (pos_z : 0 < z)
    (h1 : z > d + m)
    (h2 : r < d)
    : z > r ∧ z > d := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.32 and B.33, failed direct test.
Source premises: eh>dp; d>r; d>yvu.
Source conclusions: eh>r; dp>yv. -/
theorem appendix_b_32_and_b_33_failed_direct_test
    {d e h p r u v y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_h : 0 < h)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : e + h > d + p)
    (h2 : d > r)
    (h3 : d > y + v + u)
    : e + h > r ∧ d + p > y + v := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.35 only mixed deletions can reject C.
Source premises: d>xu; d>p; d>y.
Source conclusions: de>xu; de>p; de>y. -/
theorem appendix_b_35_only_mixed_deletions_can_reject_c
    {d e p u x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : d > x + u)
    (h2 : d > p)
    (h3 : d > y)
    : d + e > x + u ∧ d + e > p ∧ d + e > y := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.36 x an allocated favourite.
Source premises: x>=u; x>=d; x>=e; p>xu; p>xv.
Source conclusions: p>uv; py>xu; py>xv; py>uv; py>d; py>e. -/
theorem appendix_b_36_x_an_allocated_favourite
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x >= u)
    (h2 : x >= d)
    (h3 : x >= e)
    (h4 : p > x + u)
    (h5 : p > x + v)
    : p > u + v ∧ p + y > x + u ∧ p + y > x + v ∧ p + y > u + v ∧ p + y > d ∧ p + y > e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.37 favourite in C, f=d.
Source premises: d>=x; d>=u; p>de; p>dv.
Source conclusions: p>x; p>u; p>xv; p>uv; p>d; p>e. -/
theorem appendix_b_37_favourite_in_c_f_d
    {d e p u v x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : d >= x)
    (h2 : d >= u)
    (h3 : p > d + e)
    (h4 : p > d + v)
    : p > x ∧ p > u ∧ p > x + v ∧ p > u + v ∧ p > d ∧ p > e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.38 old A covers every allocated individual and p.
Source premises: xu>py; p>de; d>=x; d>=u; d>=y; d>=v.
Source conclusions: xu>p; xu>d; xu>e; xu>x; xu>u; xu>y; xu>v. -/
theorem appendix_b_38_old_a_covers_every_allocated_individual_and_p
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x + u > p + y)
    (h2 : p > d + e)
    (h3 : d >= x)
    (h4 : d >= u)
    (h5 : d >= y)
    (h6 : d >= v)
    : x + u > p ∧ x + u > d ∧ x + u > e ∧ x + u > x ∧ x + u > u ∧ x + u > y ∧ x + u > v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.41 p beats all T tails at eta.
Source premises: y>=x; y>=u; y>=v; y>=d; y>=e; p>yu; p>yv; p>ye.
Source conclusions: p>xu; p>xv; p>uv; p>d; p>y; p>e. -/
theorem appendix_b_41_p_beats_all_t_tails_at_eta
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y >= x)
    (h2 : y >= u)
    (h3 : y >= v)
    (h4 : y >= d)
    (h5 : y >= e)
    (h6 : p > y + u)
    (h7 : p > y + v)
    (h8 : p > y + e)
    : p > x + u ∧ p > x + v ∧ p > u + v ∧ p > d ∧ p > y ∧ p > e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.42 eta covers the new menu.
Source premises: y>=x; y>=u; y>=v; y>=d; p>yu; p>yv.
Source conclusions: pe>xu; pe>xv; pe>uv; pe>d; pe>y. -/
theorem appendix_b_42_eta_covers_the_new_menu
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y >= x)
    (h2 : y >= u)
    (h3 : y >= v)
    (h4 : y >= d)
    (h5 : p > y + u)
    (h6 : p > y + v)
    : p + e > x + u ∧ p + e > x + v ∧ p + e > u + v ∧ p + e > d ∧ p + e > y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.45 if alpha maximises, both mixed deletions fall short.
Source premises: d>vu; u>=x.
Source conclusions: xv<de; uv<de. -/
theorem appendix_b_45_if_alpha_maximises_both_mixed_deletions_fall_short
    {d e u v x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : d > v + u)
    (h2 : u >= x)
    : x + v < d + e ∧ u + v < d + e := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.45 combine comparisons.
Source premises: xv>de; xv>dy; d>px; d>vu; d>vy.
Source conclusions: x>u; v>pe; v>py; d>px; xv>dy; xv>de. -/
theorem appendix_b_45_combine_comparisons
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x + v > d + e)
    (h2 : x + v > d + y)
    (h3 : d > p + x)
    (h4 : d > v + u)
    (h5 : d > v + y)
    : x > u ∧ v > p + e ∧ v > p + y ∧ d > p + x ∧ x + v > d + y ∧ x + v > d + e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.47 c source comparison.
Source premises: ex<=de; p<=e; uv<d; ue<d; ve<d; ye<d.
Source conclusions: x<=d; p<d; u<d; v<d; y<d; e<d. -/
theorem appendix_b_47_c_source_comparison
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : e + x <= d + e)
    (h2 : p <= e)
    (h3 : u + v < d)
    (h4 : u + e < d)
    (h5 : v + e < d)
    (h6 : y + e < d)
    : x <= d ∧ p < d ∧ u < d ∧ v < d ∧ y < d ∧ e < d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.49 closure at w.
Source premises: v>pe; d>vy.
Source conclusions: d>ey. -/
theorem appendix_b_49_closure_at_w
    {d e p v y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : v > p + e)
    (h2 : d > v + y)
    : d > e + y := by
  linarith

/-- case-audit/row-checks.txt: B.50 c covers all Z deletions.
Source premises: p<=e; eu<d; ev<d; uv<d; y<d; e<d.
Source conclusions: xd>pu; xd>pv; xd>uv; xd>y; xd>e. -/
theorem appendix_b_50_c_covers_all_z_deletions
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : p <= e)
    (h2 : e + u < d)
    (h3 : e + v < d)
    (h4 : u + v < d)
    (h5 : y < d)
    (h6 : e < d)
    : x + d > p + u ∧ x + d > p + v ∧ x + d > u + v ∧ x + d > y ∧ x + d > e := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: B.52 final pair at eta.
Source premises: y>=x; y>=u; y>=v; y>=e; p>yu; p>yv; p>ye.
Source conclusions: pd>x; pd>u; pd>yv; pd>ye; pd>ve. -/
theorem appendix_b_52_final_pair_at_eta
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y >= x)
    (h2 : y >= u)
    (h3 : y >= v)
    (h4 : y >= e)
    (h5 : p > y + u)
    (h6 : p > y + v)
    (h7 : p > y + e)
    : p + d > x ∧ p + d > u ∧ p + d > y + v ∧ p + d > y + e ∧ p + d > v + e := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.2 replace beta by e.
Source premises: de<=yv; d>y; xv<d; uv<d; xu<d.
Source conclusions: e<v; xe<d; ue<d; xu<d. -/
theorem appendix_d_2_replace_beta_by_e
    {d e u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : d + e <= y + v)
    (h2 : d > y)
    (h3 : x + v < d)
    (h4 : u + v < d)
    (h5 : x + u < d)
    : e < v ∧ x + e < d ∧ u + e < d ∧ x + u < d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.4 all residual goods below d.
Source premises: xu<d; ve<d; d>=y; p<=e.
Source conclusions: x<d; u<d; v<d; e<d; p<d. -/
theorem appendix_d_4_all_residual_goods_below_d
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x + u < d)
    (h2 : v + e < d)
    (h3 : d >= y)
    (h4 : p <= e)
    : x < d ∧ u < d ∧ v < d ∧ e < d ∧ p < d := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.5 gain at b.
Source premises: d>y.
Source conclusions: dv>yv. -/
theorem appendix_d_5_gain_at_b
    {d v y : ℝ}
    (pos_d : 0 < d)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : d > y)
    : d + v > y + v := by
  linarith

/-- case-audit/row-checks.txt: D.11 and D.12 separation.
Source premises: z>pd; h<d.
Source conclusions: z>d; z>h. -/
theorem appendix_d_11_and_d_12_separation
    {d h p z : ℝ}
    (pos_d : 0 < d)
    (pos_h : 0 < h)
    (pos_p : 0 < p)
    (pos_z : 0 < z)
    (h1 : z > p + d)
    (h2 : h < d)
    : z > d ∧ z > h := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.17 c covers p with best pair.
Source premises: H>=y; H>=e; p<=e.
Source conclusions: H>=p. -/
theorem appendix_d_17_c_covers_p_with_best_pair
    {H e p y : ℝ}
    (pos_H : 0 < H)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_y : 0 < y)
    (h1 : H >= y)
    (h2 : H >= e)
    (h3 : p <= e)
    : H >= p := by
  linarith

/-- case-audit/row-checks.txt: D.19 c nonlosing in complete menu.
Source premises: y>d.
Source conclusions: ye>de. -/
theorem appendix_d_19_c_nonlosing_in_complete_menu
    {d e y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_y : 0 < y)
    (h1 : y > d)
    : y + e > d + e := by
  linarith

/-- case-audit/row-checks.txt: D.22 and D.23 high entry.
Source premises: h>pd.
Source conclusions: h>d. -/
theorem appendix_d_22_and_d_23_high_entry
    {d h p : ℝ}
    (pos_d : 0 < d)
    (pos_h : 0 < h)
    (pos_p : 0 < p)
    (h1 : h > p + d)
    : h > d := by
  linarith

/-- case-audit/row-checks.txt: D.24 nonlosing complement protects private tail.
Source premises: P>=U; U>=h.
Source conclusions: P>=h. -/
theorem appendix_d_24_nonlosing_complement_protects_private_tail
    {P U h : ℝ}
    (pos_P : 0 < P)
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (h1 : P >= U)
    (h2 : U >= h)
    : P >= h := by
  linarith

/-- case-audit/row-checks.txt: D.26 high entry cannot be upstream.
Source premises: h>Q; Q>=M; t<M.
Source conclusions: h>M; h>t. -/
theorem appendix_d_26_high_entry_cannot_be_upstream
    {M Q h t : ℝ}
    (pos_M : 0 < M)
    (pos_Q : 0 < Q)
    (pos_h : 0 < h)
    (pos_t : 0 < t)
    (h1 : h > Q)
    (h2 : Q >= M)
    (h3 : t < M)
    : h > M ∧ h > t := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.30 P reaches residual maximum at y.
Source premises: vd>=y; y>T.
Source conclusions: vd>T. -/
theorem appendix_d_30_p_reaches_residual_maximum_at_y
    {T d v y : ℝ}
    (pos_T : 0 < T)
    (pos_d : 0 < d)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : v + d >= y)
    (h2 : y > T)
    : v + d > T := by
  linarith

/-- case-audit/row-checks.txt: D.30 P reaches residual maximum at beta or D.
Source premises: v>T.
Source conclusions: vd>T. -/
theorem appendix_d_30_p_reaches_residual_maximum_at_beta_or_d
    {T d v : ℝ}
    (pos_T : 0 < T)
    (pos_d : 0 < d)
    (pos_v : 0 < v)
    (h1 : v > T)
    : v + d > T := by
  linarith

/-- case-audit/row-checks.txt: D.30 P reaches residual maximum at D.
Source premises: d>T.
Source conclusions: vd>T. -/
theorem appendix_d_30_p_reaches_residual_maximum_at_d
    {T d v : ℝ}
    (pos_T : 0 < T)
    (pos_d : 0 < d)
    (pos_v : 0 < v)
    (h1 : d > T)
    : v + d > T := by
  linarith

/-- case-audit/row-checks.txt: D.31 remaining maximum at y.
Source premises: vd<y; y>xue; p<=e.
Source conclusions: y>v; y>d; y>x; y>u; y>e; y>p. -/
theorem appendix_d_31_remaining_maximum_at_y
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : v + d < y)
    (h2 : y > x + u + e)
    (h3 : p <= e)
    : y > v ∧ y > d ∧ y > x ∧ y > u ∧ y > e ∧ y > p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.33 origin pair dominance.
Source premises: ud<=xu; ue<=xu.
Source conclusions: d<=x; e<=x. -/
theorem appendix_d_33_origin_pair_dominance
    {d e u x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : u + d <= x + u)
    (h2 : u + e <= x + u)
    : d <= x ∧ e <= x := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.33 origin nonloss in first candidate.
Source premises: v>=u.
Source conclusions: xv>=xu. -/
theorem appendix_d_33_origin_nonloss_in_first_candidate
    {u v x : ℝ}
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : v >= u)
    : x + v >= x + u := by
  linarith

/-- case-audit/row-checks.txt: D.35 origin mixed triple deletions.
Source premises: d<=x; e<=x; v<u.
Source conclusions: vd<xu; ve<xu. -/
theorem appendix_d_35_origin_mixed_triple_deletions
    {d e u v x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : d <= x)
    (h2 : e <= x)
    (h3 : v < u)
    : v + d < x + u ∧ v + e < x + u := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.37 source with old deletion guard improves from whole T.
Source premises: xe>U.
Source conclusions: xue>U. -/
theorem appendix_d_37_source_with_old_deletion_guard_improves_from_whole_t
    {U e u x : ℝ}
    (pos_U : 0 < U)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : x + e > U)
    : x + u + e > U := by
  linarith

/-- case-audit/row-checks.txt: D.39 target comparison at j.
Source premises: xv>U; U>=yv.
Source conclusions: x>y. -/
theorem appendix_d_39_target_comparison_at_j
    {U v x y : ℝ}
    (pos_U : 0 < U)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x + v > U)
    (h2 : U >= y + v)
    : x > y := by
  linarith

/-- case-audit/row-checks.txt: D.40 actual pair covers whole T.
Source premises: vd>=M; M>xue.
Source conclusions: vd>xue. -/
theorem appendix_d_40_actual_pair_covers_whole_t
    {M d e u v x : ℝ}
    (pos_M : 0 < M)
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : v + d >= M)
    (h2 : M > x + u + e)
    : v + d > x + u + e := by
  linarith

/-- case-audit/row-checks.txt: D.41 p-only maximum at j.
Source premises: p>xue; x>y; p>vd.
Source conclusions: p>x; p>u; p>e; p>y; p>v; p>d; pd>xue. -/
theorem appendix_d_41_p_only_maximum_at_j
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : p > x + u + e)
    (h2 : x > y)
    (h3 : p > v + d)
    : p > x ∧ p > u ∧ p > e ∧ p > y ∧ p > v ∧ p > d ∧ p + d > x + u + e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.44 later active row.
Source premises: p=M; M>T.
Source conclusions: p>T. -/
theorem appendix_d_44_later_active_row
    {M T p : ℝ}
    (pos_M : 0 < M)
    (pos_T : 0 < T)
    (pos_p : 0 < p)
    (h1 : p = M)
    (h2 : M > T)
    : p > T := by
  linarith

/-- case-audit/row-checks.txt: D.46 x at least y after triple rejection.
Source premises: x>=y; x>ude; p<=u.
Source conclusions: xv>y; xv>ude; xv>p. -/
theorem appendix_d_46_x_at_least_y_after_triple_rejection
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x >= y)
    (h2 : x > u + d + e)
    (h3 : p <= u)
    : x + v > y ∧ x + v > u + d + e ∧ x + v > p := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.46 y exceeds x and whole triple.
Source premises: y>x; y>ude; u>v; p<=u.
Source conclusions: y>ud; y>ue; y>de; y>p; y>v. -/
theorem appendix_d_46_y_exceeds_x_and_whole_triple
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y > x)
    (h2 : y > u + d + e)
    (h3 : u > v)
    (h4 : p <= u)
    : y > u + d ∧ y > u + e ∧ y > d + e ∧ y > p ∧ y > v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.48 first q test.
Source premises: H>hy; H>=p; y>=x; y>=u; y>=v; y>=d; y>=e.
Source conclusions: H>h; H>=p; H>x; H>u; H>v; H>d; H>e. -/
theorem appendix_d_48_first_q_test
    {H d e h p u v x y : ℝ}
    (pos_H : 0 < H)
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_h : 0 < h)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : H > h + y)
    (h2 : H >= p)
    (h3 : y >= x)
    (h4 : y >= u)
    (h5 : y >= v)
    (h6 : y >= d)
    (h7 : y >= e)
    : H > h ∧ H >= p ∧ H > x ∧ H > u ∧ H > v ∧ H > d ∧ H > e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.50 second q test.
Source premises: p>H; H>hy; y>=x; y>=v; y>=d; y>=e.
Source conclusions: p>h; p>y; p>x; p>v; p>d; p>e. -/
theorem appendix_d_50_second_q_test
    {H d e h p v x y : ℝ}
    (pos_H : 0 < H)
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_h : 0 < h)
    (pos_p : 0 < p)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : p > H)
    (h2 : H > h + y)
    (h3 : y >= x)
    (h4 : y >= v)
    (h5 : y >= d)
    (h6 : y >= e)
    : p > h ∧ p > y ∧ p > x ∧ p > v ∧ p > d ∧ p > e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.52 p at w.
Source premises: p=M; M>H; p>h.
Source conclusions: p>H; p>h. -/
theorem appendix_d_52_p_at_w
    {H M h p : ℝ}
    (pos_H : 0 < H)
    (pos_M : 0 < M)
    (pos_h : 0 < h)
    (pos_p : 0 < p)
    (h1 : p = M)
    (h2 : M > H)
    (h3 : p > h)
    : p > H ∧ p > h := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.53 first good at c.
Source premises: h>ude; h>U; U>=M.
Source conclusions: h>ud; h>ue; h>de; h>M. -/
theorem appendix_d_53_first_good_at_c
    {M U d e h u : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_h : 0 < h)
    (pos_u : 0 < u)
    (h1 : h > u + d + e)
    (h2 : h > U)
    (h3 : U >= M)
    : h > u + d ∧ h > u + e ∧ h > d + e ∧ h > M := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.54 favourite at a.
Source premises: y>xv; y>ude; p<=u.
Source conclusions: y>x; y>u; y>v; y>d; y>e; y>p. -/
theorem appendix_d_54_favourite_at_a
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y > x + v)
    (h2 : y > u + d + e)
    (h3 : p <= u)
    : y > x ∧ y > u ∧ y > v ∧ y > d ∧ y > e ∧ y > p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.56 actual gain at a.
Source premises: y>x.
Source conclusions: yu>xu. -/
theorem appendix_d_56_actual_gain_at_a
    {u x y : ℝ}
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y > x)
    : y + u > x + u := by
  linarith

/-- case-audit/row-checks.txt: D.57 source a appending p.
Source premises: p<=u; d<=x; e<=x.
Source conclusions: pd<=xu; pe<=xu. -/
theorem appendix_d_57_source_a_appending_p
    {d e p u x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : p <= u)
    (h2 : d <= x)
    (h3 : e <= x)
    : p + d <= x + u ∧ p + e <= x + u := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.57 source b appending p.
Source premises: p<=v; d<=y; e<=y.
Source conclusions: pd<=yv; pe<=yv. -/
theorem appendix_d_57_source_b_appending_p
    {d e p v y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : p <= v)
    (h2 : d <= y)
    (h3 : e <= y)
    : p + d <= y + v ∧ p + e <= y + v := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.60 own-favourite source inactivity.
Source premises: p<=v; g<=y.
Source conclusions: pg<=yv. -/
theorem appendix_d_60_own_favourite_source_inactivity
    {g p v y : ℝ}
    (pos_g : 0 < g)
    (pos_p : 0 < p)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : p <= v)
    (h2 : g <= y)
    : p + g <= y + v := by
  linarith

/-- case-audit/row-checks.txt: D.61 two strict differences at c.
Source premises: xv>U; U>=yv; U>=xu.
Source conclusions: x>y; v>u. -/
theorem appendix_d_61_two_strict_differences_at_c
    {U u v x y : ℝ}
    (pos_U : 0 < U)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x + v > U)
    (h2 : U >= y + v)
    (h3 : U >= x + u)
    : x > y ∧ v > u := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.65 source-guard shortcut rules out the third branch.
Source premises: xv>U; U>=yv; T=xue.
Source conclusions: T>y. -/
theorem appendix_d_65_source_guard_shortcut_rules_out_the_third_branch
    {T U e u v x y : ℝ}
    (pos_T : 0 < T)
    (pos_U : 0 < U)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x + v > U)
    (h2 : U >= y + v)
    (h3 : T = x + u + e)
    : T > y := by
  linarith

/-- case-audit/row-checks.txt: D.66 regional transition at a.
Source premises: ud<=xu; ue<=xu.
Source conclusions: d<=x; e<=x. -/
theorem appendix_d_66_regional_transition_at_a
    {d e u x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : u + d <= x + u)
    (h2 : u + e <= x + u)
    : d <= x ∧ e <= x := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.67 mixed deletion repair.
Source premises: x>=d; x>=e; u>v.
Source conclusions: xu>vd; xu>ve. -/
theorem appendix_d_67_mixed_deletion_repair
    {d e u v x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : x >= d)
    (h2 : x >= e)
    (h3 : u > v)
    : x + u > v + d ∧ x + u > v + e := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.68 c maximum outside T.
Source premises: x>y; p<=e; M>xue.
Source conclusions: M>x; M>u; M>e; M>p; M>y. -/
theorem appendix_d_68_c_maximum_outside_t
    {M e p u x y : ℝ}
    (pos_M : 0 < M)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x > y)
    (h2 : p <= e)
    (h3 : M > x + u + e)
    : M > x ∧ M > u ∧ M > e ∧ M > p ∧ M > y := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.70 source rejects triple with x at least y.
Source premises: x>=y; x>ude; p<=u.
Source conclusions: xv>ude; xv>=y; xv>p. -/
theorem appendix_d_70_source_rejects_triple_with_x_at_least_y
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x >= y)
    (h2 : x > u + d + e)
    (h3 : p <= u)
    : x + v > u + d + e ∧ x + v >= y ∧ x + v > p := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.70 y global once J and T fail.
Source premises: y>xv; y>ude; p<=u.
Source conclusions: y>x; y>v; y>u; y>d; y>e; y>p. -/
theorem appendix_d_70_y_global_once_j_and_t_fail
    {d e p u v x y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y > x + v)
    (h2 : y > u + d + e)
    (h3 : p <= u)
    : y > x ∧ y > v ∧ y > u ∧ y > d ∧ y > e ∧ y > p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.71 earliest source's own favourite.
Source premises: g<=x; p<=u.
Source conclusions: pg<=xu. -/
theorem appendix_d_71_earliest_source_s_own_favourite
    {g p u x : ℝ}
    (pos_g : 0 < g)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : g <= x)
    (h2 : p <= u)
    : p + g <= x + u := by
  linarith

/-- case-audit/row-checks.txt: D.73 actual best deletion over pair.
Source premises: H>xv; x=M.
Source conclusions: H>M. -/
theorem appendix_d_73_actual_best_deletion_over_pair
    {H M v x : ℝ}
    (pos_H : 0 < H)
    (pos_M : 0 < M)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : H > x + v)
    (h2 : x = M)
    : H > M := by
  linarith

/-- case-audit/row-checks.txt: D.74 high entry at a.
Source premises: h>H; H>xv; x=M.
Source conclusions: h>M; h>H. -/
theorem appendix_d_74_high_entry_at_a
    {H M h v x : ℝ}
    (pos_H : 0 < H)
    (pos_M : 0 < M)
    (pos_h : 0 < h)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : h > H)
    (h2 : H > x + v)
    (h3 : x = M)
    : h > M ∧ h > H := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.75 early bound retains old floor.
Source premises: H<L; L<=U.
Source conclusions: H<U. -/
theorem appendix_d_75_early_bound_retains_old_floor
    {H L U : ℝ}
    (pos_H : 0 < H)
    (pos_L : 0 < L)
    (pos_U : 0 < U)
    (h1 : H < L)
    (h2 : L <= U)
    : H < U := by
  linarith

/-- case-audit/row-checks.txt: D.76 y replaces x.
Source premises: y>=x; xd>U.
Source conclusions: yd>U. -/
theorem appendix_d_76_y_replaces_x
    {U d x y : ℝ}
    (pos_U : 0 < U)
    (pos_d : 0 < d)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y >= x)
    (h2 : x + d > U)
    : y + d > U := by
  linarith

/-- case-audit/row-checks.txt: D.77 favourite x gains in source c test.
Source premises: x>d.
Source conclusions: xe>de. -/
theorem appendix_d_77_favourite_x_gains_in_source_c_test
    {d e x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_x : 0 < x)
    (h1 : x > d)
    : x + e > d + e := by
  linarith

/-- case-audit/row-checks.txt: D.81-D.82 two-F bound at c, G=d F=e.
Source premises: ve<d; xv>de.
Source conclusions: x>ee; x>e. -/
theorem appendix_d_81_d_82_two_f_bound_at_c_g_d_f_e
    {d e v x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : v + e < d)
    (h2 : x + v > d + e)
    : x > e + e ∧ x > e := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.83 opposite active endpoint.
Source premises: pu>U; U>=px; U>=pd.
Source conclusions: u>x; u>d. -/
theorem appendix_d_83_opposite_active_endpoint
    {U d p u x : ℝ}
    (pos_U : 0 < U)
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : p + u > U)
    (h2 : U >= p + x)
    (h3 : U >= p + d)
    : u > x ∧ u > d := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.85 core maximum locations at a.
Source premises: xd<=xu; xe<=xu; p<=u.
Source conclusions: d<=u; e<=u; p<=u. -/
theorem appendix_d_85_core_maximum_locations_at_a
    {d e p u x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : x + d <= x + u)
    (h2 : x + e <= x + u)
    (h3 : p <= u)
    : d <= u ∧ e <= u ∧ p <= u := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.86 q holds its allocated favourite L=y.
Source premises: L=y; p<=L; x<=L; d<=L; u<=L.
Source conclusions: y>=p; y>=x; y>=d; y>=u. -/
theorem appendix_d_86_q_holds_its_allocated_favourite_l_y
    {L d p u x y : ℝ}
    (pos_L : 0 < L)
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : L = y)
    (h2 : p <= L)
    (h3 : x <= L)
    (h4 : d <= L)
    (h5 : u <= L)
    : y >= p ∧ y >= x ∧ y >= d ∧ y >= u := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.87 q holds p above its allocated favourite.
Source premises: p>y; x<=y; d<=y; u<=y.
Source conclusions: p>x; p>d; p>u. -/
theorem appendix_d_87_q_holds_p_above_its_allocated_favourite
    {d p u x y : ℝ}
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : p > y)
    (h2 : x <= y)
    (h3 : d <= y)
    (h4 : u <= y)
    : p > x ∧ p > d ∧ p > u := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.87 sole foreign pair at v.
Source premises: u>x; u>d.
Source conclusions: uy>x; uy>d. -/
theorem appendix_d_87_sole_foreign_pair_at_v
    {d u x y : ℝ}
    (pos_d : 0 < d)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : u > x)
    (h2 : u > d)
    : u + y > x ∧ u + y > d := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: D.88 entry coverage at b.
Source premises: h<y; y=M.
Source conclusions: py>h; yu>h; py>M; yu>M. -/
theorem appendix_d_88_entry_coverage_at_b
    {M h p u y : ℝ}
    (pos_M : 0 < M)
    (pos_h : 0 < h)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_y : 0 < y)
    (h1 : h < y)
    (h2 : y = M)
    : p + y > h ∧ y + u > h ∧ p + y > M ∧ y + u > M := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.2 fixed holder if y maximal.
Source premises: y>de; pd>U; U>=r.
Source conclusions: py>pd; py>r. -/
theorem appendix_e_2_fixed_holder_if_y_maximal
    {U d e p r y : ℝ}
    (pos_U : 0 < U)
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (pos_y : 0 < y)
    (h1 : y > d + e)
    (h2 : p + d > U)
    (h3 : U >= r)
    : p + y > p + d ∧ p + y > r := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.3 and E.5 fixed-holder dominance.
Source premises: r>pu; r>py; U>=r; pd>U; U>=px.
Source conclusions: d>u; d>y; d>x. -/
theorem appendix_e_3_and_e_5_fixed_holder_dominance
    {U d p r u x y : ℝ}
    (pos_U : 0 < U)
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : r > p + u)
    (h2 : r > p + y)
    (h3 : U >= r)
    (h4 : p + d > U)
    (h5 : U >= p + x)
    : d > u ∧ d > y ∧ d > x := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.6 outside label at s.
Source premises: h<L; L=p.
Source conclusions: h<p. -/
theorem appendix_e_6_outside_label_at_s
    {L h p : ℝ}
    (pos_L : 0 < L)
    (pos_h : 0 < h)
    (pos_p : 0 < p)
    (h1 : h < L)
    (h2 : L = p)
    : h < p := by
  linarith

/-- case-audit/row-checks.txt: E.7 actual r,alpha pair at s.
Source premises: r>py; p=M.
Source conclusions: ru>M. -/
theorem appendix_e_7_actual_r_alpha_pair_at_s
    {M p r u y : ℝ}
    (pos_M : 0 < M)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_y : 0 < y)
    (h1 : r > p + y)
    (h2 : p = M)
    : r + u > M := by
  linarith

/-- case-audit/row-checks.txt: E.8-E.10 b entry and partner.
Source premises: r>py; r>ye; r>yu; r<=yv.
Source conclusions: v>p; v>e; v>u. -/
theorem appendix_e_8_e_10_b_entry_and_partner
    {e p r u v y : ℝ}
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : r > p + y)
    (h2 : r > y + e)
    (h3 : r > y + u)
    (h4 : r <= y + v)
    : v > p ∧ v > e ∧ v > u := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.11 source cover of old tail.
Source premises: h>r; r>U; U>=M.
Source conclusions: h>r; h>M. -/
theorem appendix_e_11_source_cover_of_old_tail
    {M U h r : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_r : 0 < r)
    (h1 : h > r)
    (h2 : r > U)
    (h3 : U >= M)
    : h > r ∧ h > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.16 source-return subtraction.
Source premises: ue>U; U>=pu.
Source conclusions: e>p. -/
theorem appendix_e_16_source_return_subtraction
    {U e p u : ℝ}
    (pos_U : 0 < U)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (h1 : u + e > U)
    (h2 : U >= p + u)
    : e > p := by
  linarith

/-- case-audit/row-checks.txt: E.16 later maximum at y.
Source premises: y>e; y>=x; ue>U.
Source conclusions: uy>U. -/
theorem appendix_e_16_later_maximum_at_y
    {U e u x y : ℝ}
    (pos_U : 0 < U)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y > e)
    (h2 : y >= x)
    (h3 : u + e > U)
    : u + y > U := by
  linarith

/-- case-audit/row-checks.txt: E.18 third private entry at c.
Source premises: t>U; U>=r; U>=M.
Source conclusions: t>r; t>M. -/
theorem appendix_e_18_third_private_entry_at_c
    {M U r t : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_r : 0 < r)
    (pos_t : 0 < t)
    (h1 : t > U)
    (h2 : U >= r)
    (h3 : U >= M)
    : t > r ∧ t > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.23 c endpoint gives its own safe floor.
Source premises: ud>U; U>=r; U>=M.
Source conclusions: ud>r; ud>M. -/
theorem appendix_e_23_c_endpoint_gives_its_own_safe_floor
    {M U d r u : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_d : 0 < d)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (h1 : u + d > U)
    (h2 : U >= r)
    (h3 : U >= M)
    : u + d > r ∧ u + d > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.26 c or b row at the triple.
Source premises: r>yu; y>=d; y>=e; de<y.
Source conclusions: r>ud; r>ue; r>de. -/
theorem appendix_e_26_c_or_b_row_at_the_triple
    {d e r u y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_y : 0 < y)
    (h1 : r > y + u)
    (h2 : y >= d)
    (h3 : y >= e)
    (h4 : d + e < y)
    : r > u + d ∧ r > u + e ∧ r > d + e := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.27 only remaining deletion at s.
Source premises: p>de; u<d.
Source conclusions: py>de; py>ue. -/
theorem appendix_e_27_only_remaining_deletion_at_s
    {d e p u y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_y : 0 < y)
    (h1 : p > d + e)
    (h2 : u < d)
    : p + y > d + e ∧ p + y > u + e := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.27 difference at s.
Source premises: ud>py; p>de.
Source conclusions: u>ye. -/
theorem appendix_e_27_difference_at_s
    {d e p u y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_y : 0 < y)
    (h1 : u + d > p + y)
    (h2 : p > d + e)
    : u > y + e := by
  linarith

/-- case-audit/row-checks.txt: E.28-E.29 b covers all triple deletions.
Source premises: r>yu; r<=yv; vd<y; ve<y; de<y.
Source conclusions: v>u; ud<y; ue<y; de<y. -/
theorem appendix_e_28_e_29_b_covers_all_triple_deletions
    {d e r u v y : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : r > y + u)
    (h2 : r <= y + v)
    (h3 : v + d < y)
    (h4 : v + e < y)
    (h5 : d + e < y)
    : v > u ∧ u + d < y ∧ u + e < y ∧ d + e < y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.30 actual triple at s.
Source premises: ud>py; p=M.
Source conclusions: ude>M. -/
theorem appendix_e_30_actual_triple_at_s
    {M d e p u y : ℝ}
    (pos_M : 0 < M)
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_y : 0 < y)
    (h1 : u + d > p + y)
    (h2 : p = M)
    : u + d + e > M := by
  linarith

/-- case-audit/row-checks.txt: E.33 first branch at b.
Source premises: r>=t; r>y; y=M; M>=g.
Source conclusions: r>=t; r>M; r>g. -/
theorem appendix_e_33_first_branch_at_b
    {M g r t y : ℝ}
    (pos_M : 0 < M)
    (pos_g : 0 < g)
    (pos_r : 0 < r)
    (pos_t : 0 < t)
    (pos_y : 0 < y)
    (h1 : r >= t)
    (h2 : r > y)
    (h3 : y = M)
    (h4 : M >= g)
    : r >= t ∧ r > M ∧ r > g := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.33 second branch at b.
Source premises: t>r; r>M.
Source conclusions: te>r; te>M. -/
theorem appendix_e_33_second_branch_at_b
    {M e r t : ℝ}
    (pos_M : 0 < M)
    (pos_e : 0 < e)
    (pos_r : 0 < r)
    (pos_t : 0 < t)
    (h1 : t > r)
    (h2 : r > M)
    : t + e > r ∧ t + e > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.33 third branch at a.
Source premises: t>r; r>U; U>=M.
Source conclusions: t>r; t>M. -/
theorem appendix_e_33_third_branch_at_a
    {M U r t : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_r : 0 < r)
    (pos_t : 0 < t)
    (h1 : t > r)
    (h2 : r > U)
    (h3 : U >= M)
    : t > r ∧ t > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.36 first c good.
Source premises: t>U; U>=r; U>=M.
Source conclusions: t>r; t>M. -/
theorem appendix_e_36_first_c_good
    {M U r t : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_r : 0 < r)
    (pos_t : 0 < t)
    (h1 : t > U)
    (h2 : U >= r)
    (h3 : U >= M)
    : t > r ∧ t > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.37 b covers exposed h.
Source premises: r>y; y>h; y=M.
Source conclusions: r>h; r>M. -/
theorem appendix_e_37_b_covers_exposed_h
    {M h r y : ℝ}
    (pos_M : 0 < M)
    (pos_h : 0 < h)
    (pos_r : 0 < r)
    (pos_y : 0 < y)
    (h1 : r > y)
    (h2 : y > h)
    (h3 : y = M)
    : r > h ∧ r > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.39 c covers exposed r and core.
Source premises: P>=E; E>=r; E>=M.
Source conclusions: P>=r; P>=M. -/
theorem appendix_e_39_c_covers_exposed_r_and_core
    {E M P r : ℝ}
    (pos_E : 0 < E)
    (pos_M : 0 < M)
    (pos_P : 0 < P)
    (pos_r : 0 < r)
    (h1 : P >= E)
    (h2 : E >= r)
    (h3 : E >= M)
    : P >= r ∧ P >= M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.41 b threshold.
Source premises: H<y.
Source conclusions: H<yu; H<ye. -/
theorem appendix_e_41_b_threshold
    {H e u y : ℝ}
    (pos_H : 0 < H)
    (pos_e : 0 < e)
    (pos_u : 0 < u)
    (pos_y : 0 < y)
    (h1 : H < y)
    : H < y + u ∧ H < y + e := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.45 source c chooses D0.
Source premises: pd>=r; E=pd; E>=M; H<E.
Source conclusions: pd>=M; pd>H; E>=r. -/
theorem appendix_e_45_source_c_chooses_d0
    {E H M d p r : ℝ}
    (pos_E : 0 < E)
    (pos_H : 0 < H)
    (pos_M : 0 < M)
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (h1 : p + d >= r)
    (h2 : E = p + d)
    (h3 : E >= M)
    (h4 : H < E)
    : p + d >= M ∧ p + d > H ∧ E >= r := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.45 source c chooses r.
Source premises: r>pd; E=r; E>=M; H<E.
Source conclusions: r>=M; r>H; E>pd. -/
theorem appendix_e_45_source_c_chooses_r
    {E H M d p r : ℝ}
    (pos_E : 0 < E)
    (pos_H : 0 < H)
    (pos_M : 0 < M)
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_r : 0 < r)
    (h1 : r > p + d)
    (h2 : E = r)
    (h3 : E >= M)
    (h4 : H < E)
    : r >= M ∧ r > H ∧ E > p + d := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.48 inside row and b.
Source premises: z<L; L<=U.
Source conclusions: z<U. -/
theorem appendix_e_48_inside_row_and_b
    {L U z : ℝ}
    (pos_L : 0 < L)
    (pos_U : 0 < U)
    (pos_z : 0 < z)
    (h1 : z < L)
    (h2 : L <= U)
    : z < U := by
  linarith

/-- case-audit/row-checks.txt: E.53 only real floors after rematching.
Source premises: V>=U; U>=r; U>=M.
Source conclusions: V>=r; V>=M. -/
theorem appendix_e_53_only_real_floors_after_rematching
    {M U V r : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_V : 0 < V)
    (pos_r : 0 < r)
    (h1 : V >= U)
    (h2 : U >= r)
    (h3 : U >= M)
    : V >= r ∧ V >= M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.54 high a.
Source premises: z>h; h>r; r>U; U>=M.
Source conclusions: z>r; z>M. -/
theorem appendix_e_54_high_a
    {M U h r z : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_r : 0 < r)
    (pos_z : 0 < z)
    (h1 : z > h)
    (h2 : h > r)
    (h3 : r > U)
    (h4 : U >= M)
    : z > r ∧ z > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.55 high c.
Source premises: z>E; E>=r; E>=M.
Source conclusions: z>r; z>M. -/
theorem appendix_e_55_high_c
    {E M r z : ℝ}
    (pos_E : 0 < E)
    (pos_M : 0 < M)
    (pos_r : 0 < r)
    (pos_z : 0 < z)
    (h1 : z > E)
    (h2 : E >= r)
    (h3 : E >= M)
    : z > r ∧ z > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.59-E.60 residual with G favourite.
Source premises: xe<r; e=M; u<=e.
Source conclusions: r>M; xu<r. -/
theorem appendix_e_59_e_60_residual_with_g_favourite
    {M e r u x : ℝ}
    (pos_M : 0 < M)
    (pos_e : 0 < e)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : x + e < r)
    (h2 : e = M)
    (h3 : u <= e)
    : r > M ∧ x + u < r := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.60 residual with beta favourite.
Source premises: ve<r; v>=d; xu<=de; v=M.
Source conclusions: r>M; xu<r. -/
theorem appendix_e_60_residual_with_beta_favourite
    {M d e r u v x : ℝ}
    (pos_M : 0 < M)
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : v + e < r)
    (h2 : v >= d)
    (h3 : x + u <= d + e)
    (h4 : v = M)
    : r > M ∧ x + u < r := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.60 b covers two mixed deletions.
Source premises: r>ye; r<=yv; xv<y; uv<y.
Source conclusions: e<v; xe<y; ue<y. -/
theorem appendix_e_60_b_covers_two_mixed_deletions
    {e r u v x y : ℝ}
    (pos_e : 0 < e)
    (pos_r : 0 < r)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : r > y + e)
    (h2 : r <= y + v)
    (h3 : x + v < y)
    (h4 : u + v < y)
    : e < v ∧ x + e < y ∧ u + e < y := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.60 s covers all triple deletions.
Source premises: d>=x; d>=u; d>=e; p>de.
Source conclusions: pd>xu; pd>xe; pd>ue. -/
theorem appendix_e_60_s_covers_all_triple_deletions
    {d e p u x : ℝ}
    (pos_d : 0 < d)
    (pos_e : 0 < e)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (h1 : d >= x)
    (h2 : d >= u)
    (h3 : d >= e)
    (h4 : p > d + e)
    : p + d > x + u ∧ p + d > x + e ∧ p + d > u + e := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.63 outside-good cut at b.
Source premises: t<L; L=y.
Source conclusions: t<y; py>t. -/
theorem appendix_e_63_outside_good_cut_at_b
    {L p t y : ℝ}
    (pos_L : 0 < L)
    (pos_p : 0 < p)
    (pos_t : 0 < t)
    (pos_y : 0 < y)
    (h1 : t < L)
    (h2 : L = y)
    : t < y ∧ p + y > t := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.66 source b at restored triple.
Source premises: r>y; H<y.
Source conclusions: r>H. -/
theorem appendix_e_66_source_b_at_restored_triple
    {H r y : ℝ}
    (pos_H : 0 < H)
    (pos_r : 0 < r)
    (pos_y : 0 < y)
    (h1 : r > y)
    (h2 : H < y)
    : r > H := by
  linarith

/-- case-audit/row-checks.txt: E.66 holder s at restored triple.
Source premises: p=M; H<p.
Source conclusions: py>M; py>H. -/
theorem appendix_e_66_holder_s_at_restored_triple
    {H M p y : ℝ}
    (pos_H : 0 < H)
    (pos_M : 0 < M)
    (pos_p : 0 < p)
    (pos_y : 0 < y)
    (h1 : p = M)
    (h2 : H < p)
    : p + y > M ∧ p + y > H := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.71 tested source in swapped assignment.
Source premises: t>=h; h>U; U>=M.
Source conclusions: t>=h; t>M. -/
theorem appendix_e_71_tested_source_in_swapped_assignment
    {M U h t : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_t : 0 < t)
    (h1 : t >= h)
    (h2 : h > U)
    (h3 : U >= M)
    : t >= h ∧ t > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.72 repaired suffix, source c.
Source premises: h>t; t>U; U>=M.
Source conclusions: h>t; h>M. -/
theorem appendix_e_72_repaired_suffix_source_c
    {M U h t : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_t : 0 < t)
    (h1 : h > t)
    (h2 : t > U)
    (h3 : U >= M)
    : h > t ∧ h > M := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.73-E.75 new entry chain at b.
Source premises: h<y; t>y; U>=t.
Source conclusions: U>h; t>h. -/
theorem appendix_e_73_e_75_new_entry_chain_at_b
    {U h t y : ℝ}
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_t : 0 < t)
    (pos_y : 0 < y)
    (h1 : h < y)
    (h2 : t > y)
    (h3 : U >= t)
    : U > h ∧ t > h := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.76 tested a, core maximum at least the old tail.
Source premises: M>=t; M>=g; P>=M.
Source conclusions: P>=t; P>=g. -/
theorem appendix_e_76_tested_a_core_maximum_at_least_the_old_tail
    {M P g t : ℝ}
    (pos_M : 0 < M)
    (pos_P : 0 < P)
    (pos_g : 0 < g)
    (pos_t : 0 < t)
    (h1 : M >= t)
    (h2 : M >= g)
    (h3 : P >= M)
    : P >= t ∧ P >= g := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.76 tested a, old tail at least the core maximum.
Source premises: t>=M; M>=g; P>=t.
Source conclusions: P>=M; P>=g. -/
theorem appendix_e_76_tested_a_old_tail_at_least_the_core_maximum
    {M P g t : ℝ}
    (pos_M : 0 < M)
    (pos_P : 0 < P)
    (pos_g : 0 < g)
    (pos_t : 0 < t)
    (h1 : t >= M)
    (h2 : M >= g)
    (h3 : P >= t)
    : P >= M ∧ P >= g := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- case-audit/row-checks.txt: E.76 other source c, shared singleton covers both tails.
Source premises: h>t; t>U; U>=M; M>=g.
Source conclusions: h>U; h>g. -/
theorem appendix_e_76_other_source_c_shared_singleton_covers_both_tails
    {M U g h t : ℝ}
    (pos_M : 0 < M)
    (pos_U : 0 < U)
    (pos_g : 0 < g)
    (pos_h : 0 < h)
    (pos_t : 0 < t)
    (h1 : h > t)
    (h2 : t > U)
    (h3 : U >= M)
    (h4 : M >= g)
    : h > U ∧ h > g := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: a standby.
Source premises: h>r; r>U; U>=k.
Source conclusions: h>k; h>r; r>k. -/
theorem short_a_standby
    {U h k r : ℝ}
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_k : 0 < k)
    (pos_r : 0 < r)
    (h1 : h > r)
    (h2 : r > U)
    (h3 : U >= k)
    : h > k ∧ h > r ∧ r > k := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- check_short.py: b standby.
Source premises: r>y; y=k.
Source conclusions: r>k. -/
theorem short_b_standby
    {k r y : ℝ}
    (pos_k : 0 < k)
    (pos_r : 0 < r)
    (pos_y : 0 < y)
    (h1 : r > y)
    (h2 : y = k)
    : r > k := by
  linarith

/-- check_short.py: c standby.
Source premises: h>U; U>=k; U>=r.
Source conclusions: h>k; h>r. -/
theorem short_c_standby
    {U h k r : ℝ}
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_k : 0 < k)
    (pos_r : 0 < r)
    (h1 : h > U)
    (h2 : U >= k)
    (h3 : U >= r)
    : h > k ∧ h > r := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: standby covers exposed item.
Source premises: z<m; h>=m; m>=k.
Source conclusions: h>z; h>=k. -/
theorem short_standby_covers_exposed_item
    {h k m z : ℝ}
    (pos_h : 0 < h)
    (pos_k : 0 < k)
    (pos_m : 0 < m)
    (pos_z : 0 < z)
    (h1 : z < m)
    (h2 : h >= m)
    (h3 : m >= k)
    : h > z ∧ h >= k := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: distinguished source owns exposed pair.
Source premises: z>=k.
Source conclusions: ze>k; ze>z. -/
theorem short_distinguished_source_owns_exposed_pair
    {e k z : ℝ}
    (pos_e : 0 < e)
    (pos_k : 0 < k)
    (pos_z : 0 < z)
    (h1 : z >= k)
    : z + e > k ∧ z + e > z := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: distinguished source owns core favourite.
Source premises: z<k; f=k.
Source conclusions: fe>z; fe>k. -/
theorem short_distinguished_source_owns_core_favourite
    {e f k z : ℝ}
    (pos_e : 0 < e)
    (pos_f : 0 < f)
    (pos_k : 0 < k)
    (pos_z : 0 < z)
    (h1 : z < k)
    (h2 : f = k)
    : f + e > z ∧ f + e > k := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: owner of restored singleton.
Source premises: z>=U; U>=k.
Source conclusions: ze>k; ze>z. -/
theorem short_owner_of_restored_singleton
    {U e k z : ℝ}
    (pos_U : 0 < U)
    (pos_e : 0 < e)
    (pos_k : 0 < k)
    (pos_z : 0 < z)
    (h1 : z >= U)
    (h2 : U >= k)
    : z + e > k ∧ z + e > z := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: other row with restored singleton.
Source premises: V>=z; V>=U; U>=k.
Source conclusions: V>=z; V>=k. -/
theorem short_other_row_with_restored_singleton
    {U V k z : ℝ}
    (pos_U : 0 < U)
    (pos_V : 0 < V)
    (pos_k : 0 < k)
    (pos_z : 0 < z)
    (h1 : V >= z)
    (h2 : V >= U)
    (h3 : U >= k)
    : V >= z ∧ V >= k := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: D.4.1 eliminates third case.
Source premises: x>y; p<=E; k>xuE.
Source conclusions: k>y; k>p; k>x; k>u; k>E. -/
theorem short_d_4_1_eliminates_third_case
    {E k p u x y : ℝ}
    (pos_E : 0 < E)
    (pos_k : 0 < k)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : x > y)
    (h2 : p <= E)
    (h3 : k > x + u + E)
    : k > y ∧ k > p ∧ k > x ∧ k > u ∧ k > E := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- check_short.py: D.4.1 guard cannot be a.
Source premises: D<=x; v<u.
Source conclusions: Dv<xu. -/
theorem short_d_4_1_guard_cannot_be_a
    {D u v x : ℝ}
    (pos_D : 0 < D)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : D <= x)
    (h2 : v < u)
    : D + v < x + u := by
  linarith

/-- check_short.py: two-source excluded endpoint.
Source premises: px>U; xv<=U.
Source conclusions: p>v. -/
theorem short_two_source_excluded_endpoint
    {U p v x : ℝ}
    (pos_U : 0 < U)
    (pos_p : 0 < p)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : p + x > U)
    (h2 : x + v <= U)
    : p > v := by
  linarith

/-- check_short.py: two-source reversal.
Source premises: pd>px; px>U.
Source conclusions: pd>U. -/
theorem short_two_source_reversal
    {U d p x : ℝ}
    (pos_U : 0 < U)
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_x : 0 < x)
    (h1 : p + d > p + x)
    (h2 : p + x > U)
    : p + d > U := by
  linarith

/-- check_short.py: c reached crossed guard.
Source premises: d>py; yv=U.
Source conclusions: dv>U. -/
theorem short_c_reached_crossed_guard
    {U d p v y : ℝ}
    (pos_U : 0 < U)
    (pos_d : 0 < d)
    (pos_p : 0 < p)
    (pos_v : 0 < v)
    (pos_y : 0 < y)
    (h1 : d > p + y)
    (h2 : y + v = U)
    : d + v > U := by
  linarith

/-- check_short.py: later row would prefer yG.
Source premises: px<=U; xG>U; y>=x.
Source conclusions: G>p; yG>U. -/
theorem short_later_row_would_prefer_yg
    {G U p x y : ℝ}
    (pos_G : 0 < G)
    (pos_U : 0 < U)
    (pos_p : 0 < p)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : p + x <= U)
    (h2 : x + G > U)
    (h3 : y >= x)
    : G > p ∧ y + G > U := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: best pair at t, mate y.
Source premises: yu>=yx; yu>=yG.
Source conclusions: u>=x; u>=G. -/
theorem short_best_pair_at_t_mate_y
    {G u x y : ℝ}
    (pos_G : 0 < G)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : y + u >= y + x)
    (h2 : y + u >= y + G)
    : u >= x ∧ u >= G := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: best pair at t, mate v.
Source premises: vu>=vx; vu>=vG.
Source conclusions: u>=x; u>=G. -/
theorem short_best_pair_at_t_mate_v
    {G u v x : ℝ}
    (pos_G : 0 < G)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : v + u >= v + x)
    (h2 : v + u >= v + G)
    : u >= x ∧ u >= G := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: standby entry at b, distinguished a.
Source premises: r>y; y=k.
Source conclusions: r>=r; r>=k. -/
theorem short_standby_entry_at_b_distinguished_a
    {k r y : ℝ}
    (pos_k : 0 < k)
    (pos_r : 0 < r)
    (pos_y : 0 < y)
    (h1 : r > y)
    (h2 : y = k)
    : r >= r ∧ r >= k := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: standby entry at c, distinguished a.
Source premises: h>U; U>=k; U>=r.
Source conclusions: h>=r; h>=k. -/
theorem short_standby_entry_at_c_distinguished_a
    {U h k r : ℝ}
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_k : 0 < k)
    (pos_r : 0 < r)
    (h1 : h > U)
    (h2 : U >= k)
    (h3 : U >= r)
    : h >= r ∧ h >= k := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: standby entry at a, distinguished b.
Source premises: h>r; r>U; U>=k.
Source conclusions: r>=r; r>=k. -/
theorem short_standby_entry_at_a_distinguished_b
    {U h k r : ℝ}
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_k : 0 < k)
    (pos_r : 0 < r)
    (h1 : h > r)
    (h2 : r > U)
    (h3 : U >= k)
    : r >= r ∧ r >= k := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: standby entry at c, distinguished b.
Source premises: h>U; U>=k; U>=r.
Source conclusions: h>=r; h>=k. -/
theorem short_standby_entry_at_c_distinguished_b
    {U h k r : ℝ}
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_k : 0 < k)
    (pos_r : 0 < r)
    (h1 : h > U)
    (h2 : U >= k)
    (h3 : U >= r)
    : h >= r ∧ h >= k := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: standby entry at a, distinguished c.
Source premises: h>r; r>U; U>=k.
Source conclusions: h>=r; h>=k. -/
theorem short_standby_entry_at_a_distinguished_c
    {U h k r : ℝ}
    (pos_U : 0 < U)
    (pos_h : 0 < h)
    (pos_k : 0 < k)
    (pos_r : 0 < r)
    (h1 : h > r)
    (h2 : r > U)
    (h3 : U >= k)
    : h >= r ∧ h >= k := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_short.py: standby entry at b, distinguished c.
Source premises: r>y; y=k.
Source conclusions: r>=r; r>=k. -/
theorem short_standby_entry_at_b_distinguished_c
    {k r y : ℝ}
    (pos_k : 0 < k)
    (pos_r : 0 < r)
    (pos_y : 0 < y)
    (h1 : r > y)
    (h2 : y = k)
    : r >= r ∧ r >= k := by
  refine ⟨?_, ?_⟩ <;> linarith

/-- check_tables.py: fixed holder covers triple y_alpha_G.
Source premises: p>FG; F>y; F>u.
Source conclusions: pF>yuG. -/
theorem table_fixed_holder_covers_triple_y_alpha_g
    {F G p u y : ℝ}
    (pos_F : 0 < F)
    (pos_G : 0 < G)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_y : 0 < y)
    (h1 : p > F + G)
    (h2 : F > y)
    (h3 : F > u)
    : p + F > y + u + G := by
  linarith

/-- check_tables.py: fixed holder covers triple y_x_G.
Source premises: p>FG; F>y; F>x.
Source conclusions: pF>yxG. -/
theorem table_fixed_holder_covers_triple_y_x_g
    {F G p x y : ℝ}
    (pos_F : 0 < F)
    (pos_G : 0 < G)
    (pos_p : 0 < p)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : p > F + G)
    (h2 : F > y)
    (h3 : F > x)
    : p + F > y + x + G := by
  linarith

/-- check_tables.py: fixed holder covers triple x_y_alpha.
Source premises: p>xu; F>y.
Source conclusions: pF>xyu. -/
theorem table_fixed_holder_covers_triple_x_y_alpha
    {F p u x y : ℝ}
    (pos_F : 0 < F)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_x : 0 < x)
    (pos_y : 0 < y)
    (h1 : p > x + u)
    (h2 : F > y)
    : p + F > x + y + u := by
  linarith

/-- check_tables.py: fixed holder covers triple alpha_beta_G.
Source premises: p>uv; F>=G.
Source conclusions: pF>uvG. -/
theorem table_fixed_holder_covers_triple_alpha_beta_g
    {F G p u v : ℝ}
    (pos_F : 0 < F)
    (pos_G : 0 < G)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (h1 : p > u + v)
    (h2 : F >= G)
    : p + F > u + v + G := by
  linarith

/-- check_tables.py: fixed holder covers triple x_beta_G.
Source premises: p>xv; F>=G.
Source conclusions: pF>xvG. -/
theorem table_fixed_holder_covers_triple_x_beta_g
    {F G p v x : ℝ}
    (pos_F : 0 < F)
    (pos_G : 0 < G)
    (pos_p : 0 < p)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : p > x + v)
    (h2 : F >= G)
    : p + F > x + v + G := by
  linarith

/-- check_tables.py: fixed holder covers triple x_alpha_beta.
Source premises: p>xv; F>u.
Source conclusions: pF>xuv. -/
theorem table_fixed_holder_covers_triple_x_alpha_beta
    {F p u v x : ℝ}
    (pos_F : 0 < F)
    (pos_p : 0 < p)
    (pos_u : 0 < u)
    (pos_v : 0 < v)
    (pos_x : 0 < x)
    (h1 : p > x + v)
    (h2 : F > u)
    : p + F > x + u + v := by
  linarith

end EFXExcessFour.Arithmetic
