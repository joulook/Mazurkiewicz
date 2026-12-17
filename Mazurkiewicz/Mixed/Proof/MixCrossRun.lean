import Mazurkiewicz.Mixed.Proof.MixCross

/-- `MixCrossRun V T L N cap k m maxP`: variant `V` (`ok`, `brokenX`, `brokenO`), bound, slice
`k` of `m`, at most `maxP` programs (`0`: all). `MixCrossRun known`: the counts on `knownP`; `MixCrossRun V T L N cap k m maxP [all|uniform] [shape]`: with the assignments `A` and the
filter `cdShape`. `MixCrossRun count T L N cap [shape]`: the size of the bound;
`MixCrossRun knownCD V`: variant `V` on
`knownCD`.
Exit 0 iff no difference. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["known"] =>
    for k in ([.asyn, .p2p, .cd] : List Mixed.Pf.Comm) do
      IO.println s!"knownP {Mixed.Corr.commS k}: (explorer, oracle) = {Mixed.Corr.knownCounts k}"
    return 0
  | ["count", T, L, N, cap] | ["count", T, L, N, cap, _] =>
    let shape := args.length == 6
    match T.toNat?, L.toNat?, N.toNat?, cap.toNat? with
    | some T, some L, some N, some cap =>
      let c ← IO.mkRef (0, 0, 0)
      let _ ← Mixed.forGen T L N cap fun P => do
        if shape && !Mixed.Corr.cdShape P then return true
        c.modify fun (p, v, u) => (p + 1, v + 3 ^ (Mixed.Corr.msgPos P).length, u + 3)
        return true
      let (p, v, u) ← c.get
      IO.println s!"bound ({T},{L},{N},{cap}) shape {shape}: programs {p}, model assignments {v}, uniform assignments {u}"
      return 0
    | _, _, _, _ => return 3
  | ["knownCD", V] =>
    let a := Mixed.Corr.mixProg V 100000 Mixed.Corr.knownCD {}
    IO.println s!"knownCD in cdShape: {Mixed.Corr.cdShape Mixed.Corr.knownCD}"
    IO.println s!"knownCD variant {V}: {repr a}"
    return (if a.bad == 0 then 0 else 1)
  | [V, T, L, N, cap, k, m, maxP] | [V, T, L, N, cap, k, m, maxP, _] | [V, T, L, N, cap, k, m, maxP, _, _] =>
    let A := args.getD 8 "all"
    let shape := args.getD 9 "" == "shape"
    match T.toNat?, L.toNat?, N.toNat?, cap.toNat?, k.toNat?, m.toNat?, maxP.toNat? with
    | some T, some L, some N, some cap, some k, some m, some maxP =>
      let a ← Mixed.Corr.mixSlice V T L N cap k m maxP A shape
      return (if a.bad == 0 then 0 else 1)
    | _, _, _, _, _, _, _ => return 3
  | _ => return 3
