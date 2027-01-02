module

public import ProverX64V3Clmul.Runtime.RealRun.SpecFast
public import ProverX64V3Clmul.Runtime.RealRun.Commit
public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverX64V3Clmul.Runtime.RealRun.Rows.AppendState
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import Spec.Prover.Run
public import Spec.Prover.Ntt

/-!
# The commitment's end and the root's observation (C1.07, C5.06, C5.07)

`CommitPost`, `CommitEnd` and `AtOodHeld` compare the state at `commit_keeping`'s start (3267) with a later one of the same call (3673, 3677). Their ghosts: the runtime's states are `Stop.σP` of each stop with the other threads' stacks as the
runtime's (`Stop.quiet`), the lines those of each stop, `ev`, `tb`, `np` the buffers' addresses in the `ProverData` at `2720(%rsp)`. Where the kernel's own writes since the start make a premise false, the answer says so (`Stop.offRseq`).

- `endParts`: the runtime and the pool after the calls, the memory that is kept, the result's words, the table, the blocks.
- `hashParts`, `codewordParts`: the root, the tree's nodes and the kept codeword, as the specification's encode and tree give them from the message's words at the start. They are computed for at most `2 ^ hashBound` rows: for more the premise stays `not checked`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.End

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk liveL goneB ownB newsB keptB' sameB threadsB)

@[expose] public section

def hashBound : Nat := 13

/-- The commitment's numbers at the start: `log_n`, `ρ`, the message's words, the lanes, the rows' logarithm. -/
def logN (s : Stop) : Nat := s.frameWord 1992
def rho (s : Stop) : Nat := s.frameWord 136
def rowsLog (s : Stop) : Nat := logN s - 6 + rho s
def lanes (s : Stop) : Nat := s.frameWord 1840 / 2 ^ (logN s - 6)

/-- The root and the nodes that the tree keeps, from the message at `s`. -/
def hashParts (s t : Stop) : List (String × Bool) :=
  let N := rowsLog s; let msg := (ksOf s (commitMsg s).1 (s.frameWord 1840)).toArray
  let word := stackWordFast (logN s) (rho s) msg
  let tree : Tree := Id.run (buildTreeM (m := Id) LeanVM.Semantics.keccakF1600 N word)
  let p := s.frameAt 2840
  [("the root", bytesB t (s.frameAt 2688) (digestBytes tree.root)),
    ("the tree's nodes", bytesB t (vecPtr t p) ((tree.levels.toList.drop (ProverAsm.Statement.Commit.cutOf N)).flatMap fun l ↦ l.toList.flatMap digestBytes))]

/-- **`CodewordAt`**'s values at `p`: the buffer holds the whole codeword (tag 0), or the lanes before the layers from `deep` on, repeated (tag 1), or there is none (tag 2, the message's). `laneMsg`'s lanes, from an array. -/
def codewordParts (s t : Stop) (p : BitVec 64) : List (String × Bool) :=
  let N := rowsLog s; let start := rho s; let nL := lanes s; let rw := rowWordsOf nL; let rows := 2 ^ (logN s - 6); let msg := (ksOf s (commitMsg s).1 (s.frameWord 1840)).toArray
  let lane : Nat → Array K := fun u ↦ Array.ofFn (n := rows) fun r ↦ if u < rw - nL then 0 else msg.getD ((rw - 1 - u) * rows + r.val) 0
  let tag := usizeOf t p; let deep := usizeOf t (off p 32); let w := vecPtr t (off p 48); let len := usizeOf t (off p 64)
  let col : Nat → Array K := fun l ↦ if tag = 0 then ntt (nttTwiddles N (N - start)) (N - start) start (lane l) else stagesBetween N (N - deep) (N - start) (replicated N start (lane l))
  if tag = 2 then [] else
  [(s!"the codeword (tag {tag})", decide (0 < len) && (tag != 0 || decide (len = 2 ^ N * rw)) && match Append.getB t w (8 * len) with
    | none => false
    | some f => (List.range rw).all fun l ↦ let c := col l; allBelow (fun r ↦
        let i := 8 * ((r * rw + l) % len); let v := (c.getD r 0).lane.toNat
        (List.range 8).all fun b ↦ (f (i + b)).toNat == v / 256 ^ b % 256) (2 ^ N))]

section
variable [Host]

/-- The blocks of the `ProverData` at `p`, with their capacities. -/
def dataR (t : Stop) (p : BitVec 64) : List Blk :=
  [(vecPtr t (off p 72), 8 * usizeOf t (off p 72)), (vecPtr t (off p 96), tableBytes * usizeOf t (off p 96)), (vecPtr t (off p 120), 32 * usizeOf t (off p 120))] ++
    (if usizeOf t p = 2 then [] else [(vecPtr t (off p 48), 8 * usizeOf t (off p 48))])

/-- **`CommitEnd`** but the root and the nodes: `freed` the blocks that the calls may free, `free` the regions that they may write besides what a dispatch writes, `os` blocks that the `ProverData` does not own. -/
def endParts (R : Rec) (s t : Stop) (S : Nat) (freed free os : List Blk) : List (String × Bool) :=
  let T := s.threadCount; let lines0 := lineRanges s; let p := s.frameAt 2720; let N := rowsLog s; let nL := lanes s; let bs := (dataR t p).filter fun b ↦ decide (0 < b.2)
  let live0 := setOf (liveL s); let live := setOf (liveL t); let late := if 2 ≤ T then poolRanges s ++ lateRanges R s else []
  let new := goneOf (liveL t) (liveL s); let back := fun (b : Blk) ↦ freed.any fun f ↦ decide (f.1.toNat ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ f.1.toNat + f.2)
  [("rsp", decide (t.reg .rsp = s.reg .rsp)), ("rt: RtAt", rtPreB R t 8), ("rt: the live blocks stay", (goneB s t).all fun b ↦ lines0.contains b || freed.contains b), ("rt: PoolReady", poolReadyB R t), ("rt: the pool and the threads", threadsB s t),
    ("rt: the lines", (lineRanges t).all fun l ↦ decide (l.2 = 0) || lines0.contains l || !live0.contains (keyOf l)), ("rt: the new blocks", new.all (fun b ↦ runtimeOrFreshB R s b || back b) && sepB new s.tlsRanges), ("rt: what the runtime owns", ownB R s t),
    ("kept", keptB' R s t), ("the same bytes", sameB R s s t ((s.reg .rsp - BitVec.ofNat 64 S, S) :: free ++ late ++ cellRanges s T) (lines0 ++ freed)),
    ("the table", nttAtB t (off p 72) N), ("the codeword's words", usizeAtB t (off p 8) N && usizeAtB t (off p 16) (rowWordsOf nL) && usizeAtB t (off p 24) (rho s) && mappedAtB t (off p 32) 16 && decide (rho s ≤ usizeOf t (off p 32) ∧ usizeOf t (off p 32) ≤ N)),
    ("the codeword's tag and buffer", (usizeAtB t p 2 && usizeAtB t (off p 48) nL) || ((usizeAtB t p 0 || usizeAtB t p 1) && vecAtB t (off p 48) (vecPtr t (off p 48)) (usizeOf t (off p 64)) && decide (0 < usizeOf t (off p 64)) && noWrapB (vecPtr t (off p 48)) (8 * usizeOf t (off p 64)))), ("row_words", usizeAtB t (off p 160) (rowWordsOf nL)),
    ("the tree's words", vecAtB t (off p 120) (vecPtr t (off p 120)) (((List.range (N + 1 - ProverAsm.Statement.Commit.cutOf N)).map fun l ↦ 2 ^ (N - (ProverAsm.Statement.Commit.cutOf N + l))).sum) && usizeAtB t (off p 144) (ProverAsm.Statement.Commit.cutOf N) && usizeAtB t (off p 152) (2 ^ N)),
    ("the table's blocks have no spare capacity", usizeAtB t (off p 72) (nttEvals N).length && usizeAtB t (off p 96) N),
    ("the data's blocks: live, new, no line", bs.all fun b ↦ live.contains (keyOf b) && !live0.contains (keyOf b) && !(lineRanges t).contains b && !os.contains b), ("the data's blocks are apart", sepSelfB bs), ("the hole", holeB s && holeB t)]

end

/-- The premise `p` on the stops with the other threads' stacks as the runtime's: the same state of the machine (`quiet_data`), and the `σ` of `endP`, for the theorem has one. -/
def onQuiet (p : Premise) : Premise := { p with check := fun c ↦ p.check { c with stop := fun id ↦ (c.stop id).map Stop.quiet } }

/-- The premise of two states, with the root and the tree's nodes where the rows are few. -/
def endP (e x key : String) (f : ∀ [Host], Rec → Stop → Stop → List (String × Bool)) : Premise :=
  { name := key, stops := [e, x], proved := false, check := fun c ↦ c.at e fun s0 ↦ c.at x fun t0 ↦ c.onHost fun h ↦ letI : Host := h
      let s := s0.quiet; t0.quiet.offRseq s fun t ↦
      let g := s!"log_n = {logN s}, ρ = {rho s}, {lanes s} lanes, 2^{rowsLog s} rows; σ, lines: Stop.σP of each stop, the other threads' stacks the runtime's; {t.poolText c.rcd}"
      if !(fits s.dataRegions && fits t.dataRegions && decide (logN s ≤ 30 ∧ rho s ≤ 4 ∧ s.frameWord 1840 ≤ 2 ^ 36)) then (.fails "the regions or the sizes", g) else
      let small := decide (rowsLog s ≤ hashBound)
      let bad := (f c.rcd s t ++ if small then hashParts s t ++ codewordParts s t (s.frameAt 2720) else []).filterMap fun p ↦ if p.2 then none else some p.1
      if !bad.isEmpty then (.fails (", ".intercalate bad), g) else
      if small then (.holds, g) else (.notChecked s!"open: that the root, the kept codeword and the tree's nodes are the specification's (2^{rowsLog s} rows are not hashed here); the rest holds", g) }

def commitEnd (e x key : String) (S : Nat) : Premise := (endP e x key fun R s t ↦ endParts R s t S [] (commitResults s ++ commitFrame s) []).onRecords

/-- `AtOodHeld`: the proof's block may have been freed and the whole frame written; the proof's new block is live. `OodPre`'s clauses are in `pre`. -/
def atOodHeld (e x : String) (S : Nat) (pre : List Premise) : Premise :=
  let p := endP e x "AtOodHeld" fun R s t ↦
    let freed := (proofHdr s).block 1; let buf := (proofHdr t).block 1
    endParts R s t S freed ((s.reg .rsp - 8#64, 2896) :: freed) buf ++
      [("the proof's block", buf.all fun b ↦ (liveL t).contains b && !(lineRanges t).contains b), ("the slots of log_n and the rate", decide (t.frameWord 120 = logN s ∧ t.frameWord 136 = rho s)),
        ("the sponge has observed the root", let root : Digest256 := Vector.ofFn fun i : Fin 4 ↦ UInt64.ofNat (wordVal t (s.frameAt 2688 + BitVec.ofNat 64 (8 * i.val)) 8)
          let y := ProverAsm.Statement.TranscriptTier.rootObserved (fsOf s (s.frameAt 960)) root
          fsAtB t (s.frameAt 960) && bytesB t (s.frameAt 960) (fsBytes y (spareOf t (s.frameAt 960))) && y.ground.isNone),
        ("the proof", match bytesVecOf s (s.frameAt 960 + BitVec.ofNat 64 TranscriptTier.proofOff), bytesVecOf t (s.frameAt 960 + BitVec.ofNat 64 TranscriptTier.proofOff) with
          | some (_, a), some (_, b) => decide (b.length = a.length + 32) && decide (b.take a.length = a) && bytesB t (s.frameAt 2688) (b.drop a.length)
          | _, _ => false)]
  { p with check := fun c ↦ match (pre.map fun q ↦ (q.name, q.check c)).find? fun r ↦ match r.2.1 with | .holds => false | _ => true with
      | some r => match r.2.1 with
        | .fails w => (.fails s!"{r.1}: {w}", r.2.2)
        | _ => (r.2.1, r.2.2)
      | none => p.onRecords.check c }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.End
