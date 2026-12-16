import Mazurkiewicz.Mixed.Proof.CrossX

/-- `CrossXRun <smoke|accept> k m`, or `CrossXRun k m` (smoke). Exit 0 iff no difference. -/
def main (args : List String) : IO UInt32 := do
  let run (b : String) (ks ms : String) : IO UInt32 :=
    match Mixed.Corr.boundOf b, ks.toNat?, ms.toNat? with
    | some (T, L, N, cap), some k, some m => do
      let a ← Mixed.Corr.crossSliceB T L N cap k m
      return (if a.bad == 0 then 0 else 1)
    | _, _, _ => return 3
  match args with
  | [b, ks, ms] => run b ks ms
  | [ks, ms] => run "smoke" ks ms
  | _ => return 3
