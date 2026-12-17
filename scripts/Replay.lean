import LeanChecker
open Lean
#eval! show IO Unit from do
  let mod ← IO.getEnv "DAR_REPLAY_MODULE"
  let some m := mod | throw <| IO.userError "missing module name"
  replayFromImports m.toName
  IO.println s!"Replayed {m}"
