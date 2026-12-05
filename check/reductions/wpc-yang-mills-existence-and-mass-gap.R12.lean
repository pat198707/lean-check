import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

/-! Session 12 scratch (NOT a reduction, not submitted): instantiates Session 11's `n1_exact`
against the real statement. For n = 1 every height is StrictMono, so `Reconstructed.boundary`
with height 0 is an exact identity (no limit): the real-time continuation smeared against the
test equals the Wightman vacuum expectation. -/

namespace OMA.S12_YM_scratch

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Filter Topology

theorem n1_boundary_exact {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) (v : Fin 1 → T.Tag) (tests : Fin 1 → TestFunction) :
    (∫ x : Points 1, T.continuation v (fun i => ((time (x.ofLp i) : ℝ) : ℂ)) (spatialPoints x) *
        tensorTest tests x) =
      T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests := by
  have h := hR.boundary v (fun _ => 0) (Subsingleton.strictMono _) tests
  have h' := h.congr (fun r => by
    congr 1
    funext x
    simp [complexShift])
  exact tendsto_const_nhds_iff.mp h'

#print axioms n1_boundary_exact

end OMA.S12_YM_scratch
