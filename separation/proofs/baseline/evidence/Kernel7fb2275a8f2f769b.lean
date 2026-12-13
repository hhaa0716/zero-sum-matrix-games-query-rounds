import LeanChecker
open Lean
#eval do
  replayFromImports `S3Base
  IO.println "replayed S3Base"
  replayFromImports `S3Cancel
  IO.println "replayed S3Cancel"
  replayFromImports `S3Decode
  IO.println "replayed S3Decode"
  replayFromImports `S3End
  IO.println "replayed S3End"
  replayFromImports `S3History
  IO.println "replayed S3History"
  replayFromImports `S3Sampling
  IO.println "replayed S3Sampling"
  replayFromImports `S3Script
  IO.println "replayed S3Script"
  replayFromImports `S3SeedBounds
  IO.println "replayed S3SeedBounds"
  replayFromImports `S3Truncate
  IO.println "replayed S3Truncate"
  replayFromImports `S4Base
  IO.println "replayed S4Base"
