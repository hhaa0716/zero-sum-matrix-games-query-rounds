import SingleLog
import Lean
open Lean
run_cmd
  let mods : List String := ["SingleLog.AdaptiveBallotBlocks", "SingleLog.Area", "SingleLog.BallotDeletion", "SingleLog.BallotUpdate", "SingleLog.BatchPadding", "SingleLog.BlockScale", "SingleLog.BlockStage", "SingleLog.BlockStopped", "SingleLog.CorrectedZeroOutput", "SingleLog.CumulativeBounds", "SingleLog.CumulativeOutput", "SingleLog.CumulativeScan", "SingleLog.DriftBridgeReview", "SingleLog.ExactBranch", "SingleLog.FallbackPair", "SingleLog.FirstHit", "SingleLog.FloorExpectation", "SingleLog.FloorPairUpdate", "SingleLog.GroupedTickets", "SingleLog.GuardBallot", "SingleLog.GuardedMain", "SingleLog.GuardedReplay", "SingleLog.GuardedScanner", "SingleLog.HeldPairSum", "SingleLog.HeldSlots", "SingleLog.IndexedTape", "SingleLog.MeasureProtocol", "SingleLog.PairCover", "SingleLog.Parameters", "SingleLog.PermTicketLaw", "SingleLog.PermutationSampler", "SingleLog.PrefixLogWeight", "SingleLog.PrivateTape", "SingleLog.Protocol", "SingleLog.RawAffordable", "SingleLog.RawDecoder", "SingleLog.RawMean", "SingleLog.RawWeightBounds", "SingleLog.RectangleMean", "SingleLog.RectangleRun", "SingleLog.RoundedTrajectory", "SingleLog.ScanCostMeasure", "SingleLog.ScanCounting", "SingleLog.ScanDecoder", "SingleLog.ScanDeletion", "SingleLog.ScanWealthGate", "SingleLog.ScanWitness", "SingleLog.ScannerCrossTest", "SingleLog.ScannerDeletion", "SingleLog.ScannerJointMoment", "SingleLog.ScannerMain", "SingleLog.ScannerMicroGain", "SingleLog.ScannerOverflow", "SingleLog.ScannerPrefixAccum", "SingleLog.ScannerProtocol", "SingleLog.ScannerQuietBounds", "SingleLog.ScannerRawTape", "SingleLog.ScannerSampleCounting", "SingleLog.ScannerSampleMoment", "SingleLog.ScannerSeedSets", "SingleLog.ScannerSpecialists", "SingleLog.SingleLogCap", "SingleLog.SpecialistPrefix", "SingleLog.SpecialistRates", "SingleLog.StagePayoffSum", "SingleLog.ZeroBranchPublic", "SingleLog.ZeroModel"]
  let env ← getEnv
  for mod in mods do
    let some idx := env.getModuleIdx? mod.toName | throwError "Unknown extension module {mod}"
    for ci in env.header.moduleData[idx]!.constants do
      unless ci.isTheorem do continue
      let nm := ci.name
      unless !nm.isInternal && !isPrivateName nm do continue
      let axioms ← Lean.collectAxioms nm
      IO.println s!"AUDIT {mod} {nm} {String.intercalate "," (axioms.toList.map toString)}"
