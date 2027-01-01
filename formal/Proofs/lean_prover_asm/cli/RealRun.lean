import ProverX64V3Clmul.Runtime.RealRun.Rows

/-!
# `realrun`

The real-run check of the pinned prover's records (`scripts/realrun/FORMAT.md`), compiled. Evidence on one run, not a
proof.

- `realrun --stops [--rows a,b]`: the stops the rows need, one JSON object a line, each id once; exit status 2 if two
  rows ask for different stops under one id.
- `realrun --defs`: each definition of rows, and the ids of its rows.
- `realrun --keys [--rows a,b]`: the premises that the rows name, and the traces of each row (`Row.keys`).
- `realrun --check DIR [--rows a,b]`: one TSV line per premise (row id, trace, premise, verdict, reason or values, the
  chosen ghosts). Exit status 1 if a line `FAILS`, 2 if the record cannot be read.
- `realrun --tls DIR`: the thread-local pairs that the linker relaxed, at the record's first stop: one TSV line each (the
  function, the pair's byte offset in it, its address).
-/

open ProverX64V3Clmul.Runtime.RealRun

/-- The rows named by `--rows`, all without it. -/
def pick (args : List String) : List Row :=
  match args.dropWhile (· != "--rows") with
  | _ :: names :: _ => let ns := names.splitOn ","; rows.filter fun r ↦ ns.contains r.id
  | _ => rows

def main (args : List String) : IO UInt32 := do
  match args with
  | "--stops" :: rest =>
    let reqs := (pick rest).flatMap (·.stops)
    let mut seen : List (String × String) := []
    for q in reqs do
      match seen.lookup q.id with
      | none =>
        IO.println q.json
        seen := (q.id, q.json) :: seen
      | some j => unless j == q.json do
        IO.eprintln s!"realrun: two requests with one id: {j} and {q.json}"
        return 2
    return 0
  | "--defs" :: _ =>
    for (d, rs) in rowDefs do IO.println s!"{d}\t{",".intercalate (rs.map (·.id))}"
    return 0
  | "--keys" :: rest =>
    for r in pick rest do
      for l in r.keys do IO.println l
    return 0
  | "--check" :: dir :: rest =>
    let L : Option Loaded ← try
        pure (some (← load dir))
      catch e =>
        IO.eprintln s!"realrun: unreadable record {dir}: {e}"
        pure none
    match L with
    | none => return 2
    | some L =>
      let c := L.ctx
      let mut failed := false
      for r in pick rest do
        for line in r.lines L.rcd.trace c do
          IO.println line
          if (line.splitOn "\t")[3]? == some "FAILS" then failed := true
      return if failed then 1 else 0
  | "--stage" :: dir :: _ =>
    let t0 ← IO.monoMsNow
    let L ← load dir
    let say := fun (w : String) ↦ do IO.println s!"{(← IO.monoMsNow) - t0} ms {w}"
    say "loaded"
    say s!"fns {L.rcd.fns.length}"
    say s!"extra {L.rcd.extra.length}"
    say s!"labelTab {L.rcd.labelTab.length}"
    say s!"structuralOkExt {L.rcd.layout.structuralOkExt L.rcd.spec L.rcd.extra}"
    match L.rcd.stops[0]? with
    | none => return 2
    | some s => do
      say s!"codeB {(codeB L.rcd s).length}"
      return 0
  | "--code" :: dir :: _ =>
    let L ← load dir
    match L.rcd.stops[0]? with
    | none => IO.eprintln "no stop"; return 2
    | some s => do
      for (f, r) in codeB L.rcd s do
        match r with
        | .bad e => IO.println s!"bad {e}"
        | .pairs n => IO.println s!"pairs {n} {f}"
        | .ok => pure ()
      return 0
  | ["--tls", dir] =>
    let L ← load dir
    match L.rcd.stops[0]? with
    | none => IO.eprintln "realrun: the record has no stop"; return 2
    | some s =>
      let fns := L.rcd.fns
      for (sym, off) in tlsPairs L.rcd s do
        let va := (fns.find? (·.1.1 == sym)).map (·.2.1) |>.getD 0
        IO.println s!"{sym}\t{off}\t{L.rcd.base + va + off}"
      return 0
  | _ =>
    IO.eprintln "usage: realrun --stops [--rows a,b] | realrun --keys [--rows a,b] | realrun --check DIR [--rows a,b] | realrun --tls DIR"
    return 2
