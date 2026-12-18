import Mazurkiewicz.Mixed.Proof.MboxCross

/-- `MboxCrossRun V T L N cap k m maxP`: variant `V` (`ok`, `noMbox`, `porfO`), bound, slice `k`
of `m`, at most `maxP` programs (`0`: all). `MboxCrossRun witnesses V [names]`: the
witnesses of `MboxOracle.lean`. `MboxCrossRun count T L N cap`: the size of the bound. Exit 0 iff no
difference; 2 on empty coverage; 3 on bad arguments. A mutant is detected only by signature
differences (the `diff` counter), not by exhaustion or oracle cuts. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["count", T, L, N, cap] =>
    match T.toNat?, L.toNat?, N.toNat?, cap.toNat? with
    | some T, some L, some N, some cap =>
      let c ← IO.mkRef (0, 0)
      let _ ← Mixed.forGen T L N cap fun P => do
        c.modify fun (p, v) => (p + 1, v + 4 ^ (Mixed.Corr.msgPos P).length)
        return true
      let (p, v) ← c.get
      IO.println s!"bound ({T},{L},{N},{cap}): programs {p}, assignments of four models {v}"
      return 0
    | _, _, _, _ => return 3
  | "witnesses" :: V :: names =>
    if !Mixed.Corr.mboxVariants.contains V then
      IO.println s!"unknown variant {V}"; return 3
    let a := Mixed.Corr.mboxWitnesses V names
    IO.println s!"witnesses variant {V}: {repr a}"
    IO.println s!"signature differences {a.diff}, exhausted {a.exhausted}, duplicates {a.dup}, oracle cuts {a.oracleCut}"
    if a.variants == 0 then
      IO.println "EMPTY COVERAGE"; return 2
    return (if a.bad == 0 then 0 else 1)
  | [V, T, L, N, cap, k, m, maxP] =>
    match T.toNat?, L.toNat?, N.toNat?, cap.toNat?, k.toNat?, m.toNat?, maxP.toNat? with
    | some T, some L, some N, some cap, some k, some m, some maxP =>
      if !Mixed.Corr.mboxVariants.contains V then
        IO.println s!"unknown variant {V}"; return 3
      if m == 0 || k ≥ m then
        IO.println s!"slice {k} of {m}: need 0 ≤ k < m"; return 3
      let a ← Mixed.Corr.mboxSlice V T L N cap k m maxP
      if a.programs == 0 then return 2
      return (if a.bad == 0 then 0 else 1)
    | _, _, _, _, _, _, _ => return 3
  | _ => return 3
