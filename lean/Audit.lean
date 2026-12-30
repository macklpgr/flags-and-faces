import Five.Sharp
import Six.Degrees
import Six.Polygons
import Six.SelectedPolygons
import Wider.Main
import Rank.Main
import Six.Final
import extremal.CheckSix
#print Barany.PolygonSet
#check @Barany.five_intrinsic
#check @Barany.five_sharp
#print axioms Barany.rank_lift_intrinsic
#print axioms Barany.Sharp.planar
#print axioms Barany.Sharp.lattice
#print axioms Barany.five_sharp
#print Kalai.Hull.ProperFlags
#print Kalai.Hull.ordinaryCount
#check @Barany.five
#check @Barany.polygon_bound
#print axioms Barany.corners
#print axioms Barany.sparse_of_sweep
#print axioms Barany.figure_bound
#print axioms Barany.flags_eq
#print axioms Barany.pq_sum
#print axioms Barany.band_bound
#print axioms Barany.polygon_bound
#print axioms Barany.lattice_bound
#print axioms Barany.five
#print axioms Barany.five_intrinsic
#check @Wider.power
#check @Barany.subquadratic
#print axioms Kalai.Grading.pair_extended
#print axioms Wider.power_log
#print axioms Wider.power
#print axioms Barany.subquadratic
#print Barany.RankFaces
#print SignBound.A
#print SignBound.D
#print SignBound.scale
#check @Barany.single_rank_intrinsic
#check @Barany.sign_power
#print axioms Kalai.Grading.Realization.short_coloring
#print axioms Kalai.Grading.Realization.short_up
#print axioms SignBound.telescope
#print axioms SignBound.single_rank
#print axioms Barany.single_rank_intrinsic
#print axioms Barany.sign_power

/-! Dimension six. `SixFlags.six_of_configuration` is the main statement:
the linear bound for every six-polytope, assuming `Cubic.ConfigurationBound`
(f₂ ≤ 4 f₁ for every five-polytope, the case of Theorem 3 with all polygons).
`SixFlags.six_residual` and `SixFlags.six_intrinsic` have no extra hypotheses. -/
#print SixFlags.Cubic.ConfigurationBound
#print SixFlags.PolygonInequality
#print SixFlags.countRank
#print Kalai.Exposed.IsFace
#print Kalai.Exposed.rank
#check @SixFlags.six_of_configuration
#check @SixFlags.six_of_five
#check @SixFlags.six_residual
#print SixFlags.geometricBudget
#check @SixFlags.six_of_counts
#print axioms SixFlags.six_of_configuration
#print axioms SixFlags.six_of_five
#print axioms SixFlags.linear_of_five
#print axioms SixFlags.Cubic.polygon_of_configuration
#print Six.constant
#print Kalai.Hull.ordinaryCount
#print Kalai.Hull.ProperFlags
#print SixFlags.Incidences
#check @SixFlags.six_intrinsic
#print SixFlags.Local.Exact
#print SixFlags.Local.need
#print SixFlags.Local.budget
#check @SixFlags.Local.residual
#print SixFlags.PolygonInequality
#check @SixFlags.six_of_five
#print SixFlags.CubicSurjectivity
#print SixFlags.Cubic.Frame.coeffs
#check @SixFlags.six_of_cubics
#print axioms Six.Table.pressure
#print axioms Six.Table.discard
#print axioms Six.Table.costs
#print axioms Six.profile
#print axioms Six.Totals.excess
#print axioms Six.Totals.triangles
#print axioms Six.Totals.orders
#print axioms SixFlags.Sweep.cone_test
#print axioms SixFlags.interval_euler
#print axioms SixFlags.euler_above
#print axioms SixFlags.euler_below
#print axioms SixFlags.Local.slice_euler
#print axioms SixFlags.chain_eq
#print axioms SixFlags.mass_euler
#print axioms SixFlags.cells_eq
#print axioms SixFlags.lengths_eq
#print axioms SixFlags.Local.totalP
#print axioms SixFlags.Local.totalQ
#print axioms SixFlags.Local.totalDelta
#print axioms SixFlags.Local.total_adj
#print axioms SixFlags.Local.total_excessQ
#print axioms SixFlags.Local.matchLoss
#print axioms SixFlags.Local.winner_kept
#print axioms SixFlags.Local.exact_of_zero
#print axioms SixFlags.Local.exceptional_size
#print axioms SixFlags.Local.cell_flags
#print axioms SixFlags.Local.either_exceptional_flags
#print axioms SixFlags.Local.total_cost_sharp
#print axioms SixFlags.Local.exactCounts
#print axioms SixFlags.Local.noDouble
#print axioms SixFlags.Local.obstruction
#print SixFlags.Local.Clean
#check @SixFlags.Local.within_four
#print axioms SixFlags.Local.inspect
#print axioms SixFlags.Local.within_four
#print axioms SixFlags.Local.within_five
#print axioms SixFlags.Local.local_flag_bound
#print axioms SixFlags.figure_count
#print axioms SixFlags.from_five
#print axioms SixFlags.Fan.columns
#print axioms SixFlags.Fan.triangles
#print axioms SixFlags.Cubic.channels
#print axioms SixFlags.Cubic.Frame.onto
#print axioms SixFlags.Cubic.Frame.readout_rank
#print axioms SixFlags.Fan.frame_rank
#print axioms SixFlags.polygons_of_cubics
#print axioms SixFlags.six_of_cubics
#print axioms SixFlags.Local.residual
#print SixFlags.Cubic.ConfigurationBound
#print SixFlags.geometricBudget
#check @SixFlags.six_residual
#check @SixFlags.six_of_counts
#check @SixFlags.six_of_configuration
#print axioms SixFlags.Cubic.zeros
#print axioms SixFlags.Cubic.faceIso
#print axioms SixFlags.Cubic.rank_preserved
#print axioms SixFlags.Cubic.polygon_of_configuration
#print axioms SixFlags.ShadowCount.defect
#print axioms SixFlags.ShadowCount.sparse_excess
#print axioms SixFlags.ShadowCount.bounded_degree
#print axioms SixFlags.ShadowCount.shadow_of_tests
#print axioms SixFlags.linear_of_tests
#print axioms SixFlags.six_residual
#print axioms SixFlags.six_of_counts
#print axioms SixFlags.six_of_configuration

/-! The ordinary and homogeneous inputs are equivalent. Neither input
is assumed in the residual or local degree bounds. -/
#print SixFlags.faceRank
#print SixFlags.fc
#print SixFlags.ic
#print SixFlags.FivePolygons
#check @SixFlags.faceRank_lift
#check @SixFlags.Cubic.coordinate_model
#check @SixFlags.Cubic.configuration_iff
#check @SixFlags.polygon_inequality
#check @SixFlags.five_polygons
#check @SixFlags.selected_polygons
#check @SixFlags.six_of_five_polygons
#print SixFlags.LocalDegrees
#check @SixFlags.six_of_local_degrees
#check @SixFlags.Fan.subset_of_coeffs
#check @SixFlags.Fan.subset_of_cubics
#check @SixFlags.subset_intrinsic
#print axioms SixFlags.faceRank_lift
#print axioms SixFlags.fc_lift
#print axioms SixFlags.five_polygons_of_lattice
#print axioms SixFlags.Cubic.rank_congr
#print axioms SixFlags.Cubic.coordinate_model
#print axioms SixFlags.Cubic.configuration_of_five_polygons
#print axioms SixFlags.Cubic.configuration_iff
#print axioms SixFlags.Trace.Shell.represent
#print axioms SixFlags.Chambers.valid_exists
#print axioms SixFlags.Chambers.coarse_exists
#print axioms SixFlags.Chambers.Valid.strict_one
#print axioms SixFlags.Chambers.Valid.step
#print axioms SixFlags.Chambers.Valid.link
#print axioms SixFlags.Spokes.count_of_geometry
#print axioms SixFlags.polygon_inequality
#print axioms SixFlags.five_polygons
#print axioms SixFlags.selected_polygons
#print axioms SixFlags.six_of_five_polygons
#print axioms SixFlags.degree_figure
#print axioms SixFlags.shadow_of_degrees
#print axioms SixFlags.six_of_local_degrees
#print axioms SixFlags.Cubic.Frame.rank_on
#print axioms SixFlags.Fan.subset_of_coeffs
#print axioms SixFlags.Fan.subset_of_cubics
#print axioms SixFlags.subset_intrinsic
