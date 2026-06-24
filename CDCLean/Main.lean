import CDCLean.CubicTheorem
import CDCLean.CycleDecomposition
import CDCLean.Expansion
import CDCLean.PathCut

/-!
# The assembled implication

This file composes the verified flow-count transfer, cubic construction, vertex-ring expansion,
projection, and cycle decomposition.  The first theorem retains an explicit transfer premise as
a reusable integration boundary; `cycleDoubleCover_of_sixFlow` discharges it internally and is
the final Seymour-only statement.
-/

namespace CDCLean

open FiniteGraph

universe u

/-- All graph-theoretic parts of the implication, assembled around the still-explicit
order-eight coefficient-transfer statement. -/
theorem cycleDoubleCover_of_sixFlow_of_orderEightFlowTransfer
    (seymour : ∀ (W F : Type u) [Fintype W] [Fintype F]
      [DecidableEq W] [DecidableEq F] (H : FiniteGraph W F),
      H.Bridgeless → Nonempty H.SixFlow)
    (transfer : ∀ (W F : Type u) [Fintype W] [Fintype F]
      [DecidableEq W] [DecidableEq F] (H : FiniteGraph W F),
      Nonempty (H.NowhereZeroFlow (ZMod 8)) →
        Nonempty (H.NowhereZeroFlow Gamma))
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (hb : G.Bridgeless) :
    Nonempty G.CycleDoubleCover := by
  let R : G.RotationSystem := G.rotationSystemOfBridgeless hb
  let K : CubicGraph G.ExpandedVertex G.ExpandedEdge := G.cubicExpansion R
  have hK : K.toFiniteGraph.Bridgeless := by
    simpa [K] using G.cubicExpansion_bridgeless R hb
  have hsix : Nonempty K.toFiniteGraph.SixFlow := by
    exact seymour _ _ K.toFiniteGraph hK
  obtain ⟨sf⟩ := hsix
  have hz8 : Nonempty (K.toFiniteGraph.NowhereZeroFlow (ZMod 8)) :=
    ⟨sf.toZModEight⟩
  have hgamma : Nonempty (K.toFiniteGraph.NowhereZeroFlow Gamma) :=
    transfer _ _ K.toFiniteGraph hz8
  obtain ⟨gamma⟩ := hgamma
  let cubicCover : IndexedEvenDoubleCover K :=
    cubic_even_double_cover K (K.gammaFlowOfNowhereZero gamma)
  let projected : G.IndexedEvenDoubleCover := G.projectEvenDoubleCover R cubicCover
  exact ⟨projected.toCycleDoubleCover⟩

/-- The claimed implication with Seymour's literal nowhere-zero integer 6-flow theorem as its
only mathematical premise.  Tutte's coefficient transfer, cubic expansion, affine-pair
construction, projection, and circuit decomposition are all proved internally. -/
theorem cycleDoubleCover_of_sixFlow
    (seymour : SeymourSixFlowStatement.{u, u})
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (hb : G.Bridgeless) :
    Nonempty G.CycleDoubleCover := by
  apply cycleDoubleCover_of_sixFlow_of_orderEightFlowTransfer seymour ?_ G hb
  intro W F _ _ _ _ H hz8
  exact H.zmodEight_to_gamma_unconditional hz8

end CDCLean
