import Lean
import Lean.Util.CollectAxioms
import AdaptiveTranscript
import CachedCompiler
import CausalCompiler
import CrossExplicitCompiler
import CrossOracleCompiler
import GameAlternative
import IntervalSolver
import SingleLog
import SingleLog.AdaptiveBallotBlocks
import SingleLog.Area
import SingleLog.BallotDeletion
import SingleLog.BallotUpdate
import SingleLog.BlockScale
import SingleLog.BlockStage
import SingleLog.BlockStopped
import SingleLog.CumulativeBounds
import SingleLog.CumulativeOutput
import SingleLog.CumulativeScan
import SingleLog.DriftBridgeReview
import SingleLog.ExactBranch
import SingleLog.FirstHit
import SingleLog.FloorExpectation
import SingleLog.FloorPairUpdate
import SingleLog.GroupedTickets
import SingleLog.HeldPairSum
import SingleLog.HeldSlots
import SingleLog.IndexedTape
import SingleLog.MeasureProtocol
import SingleLog.PairCover
import SingleLog.Parameters
import SingleLog.PermTicketLaw
import SingleLog.PermutationSampler
import SingleLog.PrefixLogWeight
import SingleLog.PrivateTape
import SingleLog.Protocol
import SingleLog.RawAffordable
import SingleLog.RawDecoder
import SingleLog.RawMean
import SingleLog.RawWeightBounds
import SingleLog.RectangleMean
import SingleLog.RectangleRun
import SingleLog.RoundedTrajectory
import SingleLog.ScanCostMeasure
import SingleLog.ScanCounting
import SingleLog.ScanDecoder
import SingleLog.ScanDeletion
import SingleLog.ScanWitness
import SingleLog.ScannerCrossTest
import SingleLog.ScannerDeletion
import SingleLog.ScannerJointMoment
import SingleLog.ScannerMain
import SingleLog.ScannerMicroGain
import SingleLog.ScannerOverflow
import SingleLog.ScannerPrefixAccum
import SingleLog.ScannerProtocol
import SingleLog.ScannerQuietBounds
import SingleLog.ScannerRawTape
import SingleLog.ScannerSampleCounting
import SingleLog.ScannerSampleMoment
import SingleLog.ScannerSeedSets
import SingleLog.ScannerSpecialists
import SingleLog.SpecialistPrefix
import SingleLog.SpecialistRates
import SingleLog.StagePayoffSum
import StageBudget
import ZeroError

open Lean
run_cmd do
  let env ← getEnv
  let mods : List String := ["AdaptiveTranscript", "CachedCompiler", "CausalCompiler", "CrossExplicitCompiler", "CrossOracleCompiler", "GameAlternative", "IntervalSolver", "SingleLog", "SingleLog.AdaptiveBallotBlocks", "SingleLog.Area", "SingleLog.BallotDeletion", "SingleLog.BallotUpdate", "SingleLog.BlockScale", "SingleLog.BlockStage", "SingleLog.BlockStopped", "SingleLog.CumulativeBounds", "SingleLog.CumulativeOutput", "SingleLog.CumulativeScan", "SingleLog.DriftBridgeReview", "SingleLog.ExactBranch", "SingleLog.FirstHit", "SingleLog.FloorExpectation", "SingleLog.FloorPairUpdate", "SingleLog.GroupedTickets", "SingleLog.HeldPairSum", "SingleLog.HeldSlots", "SingleLog.IndexedTape", "SingleLog.MeasureProtocol", "SingleLog.PairCover", "SingleLog.Parameters", "SingleLog.PermTicketLaw", "SingleLog.PermutationSampler", "SingleLog.PrefixLogWeight", "SingleLog.PrivateTape", "SingleLog.Protocol", "SingleLog.RawAffordable", "SingleLog.RawDecoder", "SingleLog.RawMean", "SingleLog.RawWeightBounds", "SingleLog.RectangleMean", "SingleLog.RectangleRun", "SingleLog.RoundedTrajectory", "SingleLog.ScanCostMeasure", "SingleLog.ScanCounting", "SingleLog.ScanDecoder", "SingleLog.ScanDeletion", "SingleLog.ScanWitness", "SingleLog.ScannerCrossTest", "SingleLog.ScannerDeletion", "SingleLog.ScannerJointMoment", "SingleLog.ScannerMain", "SingleLog.ScannerMicroGain", "SingleLog.ScannerOverflow", "SingleLog.ScannerPrefixAccum", "SingleLog.ScannerProtocol", "SingleLog.ScannerQuietBounds", "SingleLog.ScannerRawTape", "SingleLog.ScannerSampleCounting", "SingleLog.ScannerSampleMoment", "SingleLog.ScannerSeedSets", "SingleLog.ScannerSpecialists", "SingleLog.SpecialistPrefix", "SingleLog.SpecialistRates", "SingleLog.StagePayoffSum", "StageBudget", "ZeroError"]
  for mod in mods do
    let some idx := env.getModuleIdx? mod.toName | throwError "missing {mod}"
    let data := env.header.moduleData[idx.toNat]!
    IO.println s!"MODULE\t{mod}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing {n}"
      if ci.isAxiom then throwError "new axiom {n}"
      unless ci.isTheorem do continue
      let axs ← Lean.collectAxioms n
      let names := String.intercalate "," (axs.toList.map toString)
      IO.println s!"THEOREM\t{mod}\t{n}\t{names}"
