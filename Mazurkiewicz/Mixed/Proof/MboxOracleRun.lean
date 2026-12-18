import Mazurkiewicz.Mixed.Proof.MboxOracle

open Mixed.Pf.MboxOracle

/-- `MboxOracleRun which [names]`: one row per witness of `mboxW` (all if no name is given), with
the time of each row; `which` is `all`, `least` or `none` (explorer runs). -/
def main (args : List String) : IO UInt32 := do
  let which := args.headD "all"
  let names := args.drop 1
  let mut bad := 0
  for (n, P, h, ex) in mboxW do
    if names.isEmpty || names.contains n then
      let t0 ← IO.monoMsNow
      let r := rowM which n P h ex
      IO.println r
      IO.println s!"  {n}: {(← IO.monoMsNow) - t0} ms"
      (← IO.getStdout).flush
      if r.endsWith "DIFFERENT" then bad := bad + 1
  IO.println s!"different {bad}"
  return (if bad == 0 then 0 else 1)
