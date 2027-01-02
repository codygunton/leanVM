module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C10Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2L0
public import ProverX64V3Clmul.Runtime.RealRun.Commit
public import ProverX64V3Clmul.Runtime.RealRun.TopoImage
public import ProverX64V3Clmul.Runtime.RealRun.Rows.COnce

/-!
# C10 on a record: the opening

The rows of the draft `C10.lean` (`DeploymentTargets.C10`), one definition each, with the premises of their statements by key (`run.py premises CONSTANT`). A block `N` is the label `.LWhirRecursiveProverWithPreparedBasis_N`, its directive the index of the label in the code (`labelIdx`); a call is the `n`-th direct call of the callee (`callIdx`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.RealRun.Rows.W3
open ProverAsm.Statement.Commit (off)

@[expose] public section

/-- μ at the call of `pcs::open`: the word at rsi + 224. -/
def muAtCall (s : Stop) : Nat := wAt s (s.reg .rsi) 224
/-- The stack's lanes at the call of `pcs::open`. -/
def lanesAtCall (s : Stop) : Nat := lanesOf (vLen s (s.reg .rdx)) (muAtCall s)
def lanesText (s : Stop) : String := s!"stack length {vLen s (s.reg .rdx)}, μ {muAtCall s}, nLanes {lanesAtCall s}"

/-- `openRingLoc`: the `ProverState` at the frame word `280`, the `RingSwitchOpen` at the frame word `18072`. -/
def ringPs (s : Stop) : BitVec 64 := pAt s (s.reg .rsp) 280
def ringOpen (s : Stop) : BitVec 64 := pAt s (s.reg .rsp) 18072

/-- `openRingLoc.regions`: the arguments, the states' `Vec` at `232(%rsp)`, the weights at `5248(%rsp)`. -/
def ringRegions (s : Stop) : List (BitVec 64 × Nat) :=
  ringArgs s (ringPs s) (ringOpen s) ++ [(rspAt s 232, 24), (rspAt s 5248, 4608)]

/-- `ringRodata`: the tables of `openTables` and the round constants. -/
def ringRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions ProverAsm.Statement.Whir.X64.openTables ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]

/-- The sponge after the ring switch's sixteen samples of the sponge at `ps` at the stop `s0` is at `ps` at `s`. -/
def sampledAtB (s0 s : Stop) (ps : BitVec 64) : Bool :=
  let sp := (ProverAsm.Statement.Commit.X64.sampledN (fsOf s0 ps) 16).2
  decide (sp.pending.length ≤ LeanVM.Protocol.Compile.rateScalars) && bytesB s ps (fsBytes sp (spareOf s ps))

/-- `openRingLoc.frame` (`Contract/Whir/X64.lean`): the frame's slots the ring switch clobbers, from RSP. -/
def ringFrame (s : Stop) : List (BitVec 64 × Nat) :=
  [(24, 16), (56, 16), (96, 8), (152, 24), (192, 8), (640, 24), (9888, 384), (10280, 1536)].map fun r ↦ (rspAt s r.1, r.2)

/-- What `RingPost`'s `SameOutside` leaves out, at the ring switch's start `s0`: the runtime's memory, the 2048 bytes of stack, unmapped bytes,
the sponge, the states' `Vec`, the weights and the frame's clobbered slots. -/
def ringPostEx [Host] (R : Rec) (s0 : Stop) : Nat → Bool :=
  let own := ownPF R s0
  let rs := [(s0.reg .rsp - 2048#64, 2048), (ringPs s0, ProverAsm.Statement.Transcript.stateSize), (rspAt s0 232, 24), (rspAt s0 5248, 4608)] ++
    ringFrame s0
  fun p ↦ inRegionsB rs p || unmappedB s0 p || own p

/-- **`RingPost rt 2048 (s0.σP R) openRingLoc sponge point sHat s0.data s.data`** by its parts, but `rt.Inv σ'`: `σ' := s.σP R`, the sponge,
the point and the slices as `RingPre` reads them at `s0`, `sp` and `pp` the states' and the point's buffers at `s`. -/
def ringPostParts [Host] (R : Rec) (s0 s : Stop) : List (String × (Unit → Bool)) :=
  let ps := ringPs s0; let c := vecPtr s0 (ringOpen s0)
  let point := esOf s0 (vecPtr s0 c) (vLen s0 c); let sHat := esOf s0 (vecPtr s0 (c + 24#64)) (vLen s0 (c + 24#64))
  let ch := (ProverAsm.Statement.Commit.X64.sampledN (fsOf s0 ps) 16).1
  let st := rspAt s0 232; let wt := rspAt s0 5248; let sp := vecPtr s st; let pp := vecPtr s sp; let pcap := wAt s sp 0
  [("rsp", fun _ ↦ s.reg .rsp == s0.reg .rsp), ("df", fun _ ↦ dfB s),
   ("LiveApart, GotSlots (rtPreB at batch)", fun _ ↦ rtPreB R s 0),
   ("KeepsLive", fun _ ↦ keepsLiveB s0 s),
   ("KeptOff", fun _ ↦ keptOffF s0 s (ownPF R s0)),
   ("SameOutside", fun _ ↦ sameOffB s0 s (ringPostEx R s0)),
   ("StateAt", fun _ ↦ sampledAtB s0 s ps),
   ("VecAt states", fun _ ↦ vecAtB s st sp 1),
   ("Fresh states", fun _ ↦ freshB R s0 s 2048 sp (1560 * wAt s st 0)),
   ("VecEAt point", fun _ ↦ vecEAtR s sp && esOf s pp (vLen s sp) == point),
   ("Fresh point", fun _ ↦ pcap == 0 || freshB R s0 s 2048 pp (24 * pcap)),
   ("EsAt slices", fun _ ↦ noWrapB (off sp 24) (24 * sHat.length) && esAtB s (off sp 24) sHat),
   ("EsAt weights", fun _ ↦ let w := ProverAsm.Statement.Whir.coordinateWeights ch; noWrapB wt (24 * w.length) && esAtB s wt w)]

/-- The premise `RingPost` of C10.04 on the states `ring` (`m0`) and `batch` (`m`), `batch` with the threads' `rseq` blocks as at `ring`
(`Stop.keepRseq`: the kernel writes them, no code does). -/
def ringPostPremise : Premise :=
  { name := "RingPost", stops := ["ring", "batch"], check := fun c ↦ c.at "ring" fun s0 ↦ c.at "batch" fun s1 ↦ c.onHost fun h ↦ letI : Host := h
      let s := s1.keepRseq s0
      let R := c.rcd; let bad := ((ringPostParts R s0 s).filter fun p ↦ !p.2 ()).map (·.1)
      let st := rspAt s0 232
      (if bad.isEmpty then .holds else
        .fails s!"{", ".intercalate bad}; states {(vecPtr s st).toNat} cap {wAt s st 0}, rsp {s0.reg .rsp} and {s.reg .rsp}{if bad.contains "SameOutside" then s!"; differ: {sameOffText s0 s (ringPostEx R s0)}" else ""}",
       "partly: rt.Inv σ' (free) not checked; SameOutside and the rest are decided on batch with the threads' rseq blocks set back to ring's (batch.keepRseq ring), which amounts to SameOutside with the rseq blocks also excluded; σ := σP at ring, σ' := σP at batch, S = 2048; sponge, point, slices as RingPre reads them at ring") }

/-- `open_batch_mixed_whir_stacked`'s arguments at its entry: the claims at R9, their count the stack word `1`, the stack's `Vec` at RDX,
μ in RSI, the `RingSwitchOpen` the stack word `2`. -/
def openClaims (e : Stop) : BitVec 64 := e.reg .r9
def openCount (e : Stop) : Nat := wAt e (e.reg .rsp) 8
def openRingArg (e : Stop) : BitVec 64 := pAt e (e.reg .rsp) 16
def openMu (e : Stop) : Nat := (e.reg .rsi).toNat

/-- The L0 rounds' `RoundsLoc` as the rows choose it: the `LaneRounds` at `2176(%rsp)`, the `ProverState` at the frame word `7824`,
`p` and `w` the folded tables' slots at `496(%rsp)` and `464(%rsp)`. -/
def rLanes (s : Stop) : BitVec 64 := rspAt s 2176
def rPs (s : Stop) : BitVec 64 := pAt s (s.reg .rsp) 7824
def rLen (s : Stop) : Nat := vLen s (rLanes s)
def rBlock (s : Stop) : Nat := wAt s (rLanes s) 232
def rTerms (s : Stop) : Nat := wAt s (rLanes s) 240
def rText (s : Stop) : String :=
  s!"lanes {(rLanes s).toNat}: stack {rLen s}, a {vLen s (off (rLanes s) 160)}, p {vLen s (off (rLanes s) 184)}, rs {vLen s (off (rLanes s) 208)}, laneBlock {rBlock s}, nTerms {rTerms s}, laneVars {wAt s (rLanes s) 144}"

/-- `RoundsLoc.regions bufs m`, `bufs` the `ProverState`'s blocks. -/
def roundsRegions (s : Stop) : List (BitVec 64 × Nat) :=
  [(rLanes s, 248), (rPs s, 288), (rspAt s 496, 24), (rspAt s 464, 24)] ++ psBlocks s (rPs s)

def roundsGhosts : String := "loc.lanes := rsp + 2176, loc.ps := the frame word 7824, loc.p := rsp + 496, loc.w := rsp + 464; lr read at loc.lanes"

/-- The premise `key` of the L0 rounds at the stop `stop` (C10.05, C10.05:L0SixRounds), the ghosts read at `RoundsLoc`. -/
def roundsP (stop key : String) : Premise :=
  let lane := fun (o : Nat) (s : Stop) ↦ off (rLanes s) o
  let at_ := fun (f : Stop → Bool) ↦ atStop stop key f rText roundsGhosts
  let framed := fun (p : Premise) ↦ ({ p with check := fun c ↦ let r := p.check c
    (r.1, s!"{r.2}; loc.frame (free) within the stack from RSP to its top, as in CalleesPre: the check passes that whole stack, so the clause holds for each such frame; {roundsGhosts}") } : Premise)
  match key with
  | "FragmentPre.Regions" => onPool key stop false (fun h R s ↦ letI : Host := h; regionsB R s 2048 (roundsRegions s))
      (fun h R s ↦ letI : Host := h; eachArea (fun r ↦ regionsB R s 2048 [r]) (roundsRegions s) ++ [("pairwise apart", false)])
  | "FragmentPre.ScratchPre" => framed <| scratchPremise key stop fun h s ↦ letI : Host := h
      roundsRegions s ++ [frameAbove s] ++
        ProverAsm.Statement.tableRegions (ProverAsm.Statement.Whir.X64.openTables ++ ProverAsm.Statement.Whir.X64.calleeTables)
  | "FragmentPre.SharedApart" => framed <| sharedPremise key stop 2048 (fun _ s ↦ roundsRegions s ++ [frameAbove s]) (fun _ _ ↦ [])
  | "lanes" => chosen key "loc.lanes := rsp + 2176"
  | "toNat" => chosen key "loc.ps := the frame word 7824"
  | "rounds" => chosen key "loc.rounds := 6"
  | "ProverStateAt" => psPremise key stop rPs "loc.ps, the frame word 7824"
  | "LaneRoundsAt.exists" => at_ fun s ↦ vecKAtR s (rLanes s)
  | "LaneRoundsAt.VecEOf" => at_ fun s ↦ vecEAtR s (lane 160 s)
  | "LaneRoundsAt.VecEOf#2" => at_ fun s ↦ vecEAtR s (lane 184 s)
  | "LaneRoundsAt.VecEOf#3" => at_ fun s ↦ vecEAtR s (lane 208 s)
  | "LaneRoundsAt.UsizeAt" => at_ fun s ↦ mappedAtB s (lane 232 s) 8
  | "LaneRoundsAt.UsizeAt#2" => at_ fun s ↦ mappedAtB s (lane 240 s) 8
  | "LaneRoundsAt.laneBlock" => at_ fun s ↦ mappedAtB s (lane 144 s) 8 && decide (wAt s (rLanes s) 144 < 64) && decide (rBlock s = 2 ^ wAt s (rLanes s) 144)
  | "EAt" => at_ fun s ↦ esAtR s (rspAt s 2128) 1
  | "rs" => at_ fun s ↦ vLen s (lane 208 s) == 0
  | "size" => at_ fun s ↦ vLen s (lane 160 s) == 64 * rTerms s
  | "eq_hMod" => at_ fun s ↦ decide (0 < rBlock s) && rLen s % rBlock s == 0
  | "le" => at_ fun s ↦ decide (0 < rBlock s) && decide (1 ≤ rLen s / rBlock s)
  | "le#2" => at_ fun s ↦ decide (0 < rBlock s) && decide (rLen s / rBlock s ≤ 64)
  | "size#2" => at_ fun s ↦ decide (0 < rBlock s) && vLen s (lane 184 s) == rLen s / rBlock s * rTerms s
  | "KsAt.NoWrap & KsAt.BytesAt" => atStop stop key (fun s ↦ let p := vecPtr s (rLanes s); ksAtB s p (ksOf s p (rLen s))) rText
      s!"stackPtr := the buffer of the stack's Vec at loc.lanes; {roundsGhosts}"
  | "FragmentPre.CalleesPre" => calleesPremise key stop 2048 (fun h ↦ letI : Host := h; ProverAsm.Statement.Whir.X64.openTables)
      (fun h s ↦ letI : Host := h; roundsRegions s ++ [frameAbove s] ++ s.scratches.regions s.threadCount)
      s!"rs := loc.regions bufs m ++ loc.frame m ++ sc.regions T, loc.frame (free) within the stack from RSP to its top; {roundsGhosts}"
  | "LaneRoundsAt.TermsAt" => atStop stop key (fun s ↦ (termsParts s (lane 24 s)).all (·.2))
      (fun s ↦ s!"{termsText s (lane 24 s)}; fails: {((termsParts s (lane 24 s)).filter (!·.2)).map (·.1)}")
      s!"terms read at loc.lanes + 24: Pattern.low, BitFold's weights decoded from their tables and packed again; {roundsGhosts}"
  | "LaneRoundsAt.nTerms" => atStop stop key (fun s ↦ rTerms s == nTermsOf s (lane 24 s)) (fun s ↦ s!"nTerms {rTerms s}; {termsText s (lane 24 s)}")
      s!"terms read at loc.lanes + 24; {roundsGhosts}"
  | _ => .todo key

/-- `fold_lsb`'s arguments at its entry: the result at RDI, the `xs.length = rdx` scalars at RSI, `r` at RCX. -/
def foldRegions (s : Stop) : List (BitVec 64 × Nat) :=
  [(s.reg .rdi, 24), (s.reg .rsi, 24 * (s.reg .rdx).toNat), (s.reg .rcx, 24)]

/-- The deeper fold's tables: `p` the `Vec` at `496(%rsp)`, `w` its length of scalars at the frame word `464`. -/
def pLen (s : Stop) : Nat := vLen s (rspAt s 496)
def wPtr (s : Stop) : BitVec 64 := pAt s (s.reg .rsp) 464
def pwText (s : Stop) : String := s!"p: Vec at rsp + 496 of length {pLen s}; w at {(wPtr s).toNat}"

/-- The premise `key` of C10.06 (`c1` at `fold_lsb`'s entry `entry`, `c2` at the stop `stop`), the ghosts read off the state. -/
def foldP (stop key : String) : Premise :=
  let c1 := fun (f : Stop → Bool) ↦ atStop "entry" key f (fun s ↦ s!"rdi {s.reg .rdi}, rsi {s.reg .rsi}, rdx {s.reg .rdx}, rcx {s.reg .rcx}")
    "xs := the rdx scalars at rsi, r := the scalar at rcx"
  let c2 := fun (f : Stop → Bool) ↦ atStop stop key f pwText "p := the Vec at rsp + 496, w := its length of scalars at the frame word 464"
  match key with
  | "c1:pre.EsAt.NoWrap" => c1 fun s ↦ noWrapB (s.reg .rsi) (24 * (s.reg .rdx).toNat)
  | "c1:pre.EsAt.BytesAt" => c1 fun s ↦ esAtR s (s.reg .rsi) (s.reg .rdx).toNat
  | "c1:pre.EAt" => c1 fun s ↦ esAtR s (s.reg .rcx) 1
  | "c1:pre.lt" => c1 fun s ↦ decide (0 < (s.reg .rdx).toNat)
  | "c1:pre.eq_hMod#2" => c1 fun s ↦ (s.reg .rdx).toNat % 2 == 0
  | "c1:pre.Regions.forall" => onPool key "entry" false (fun h R s ↦ letI : Host := h; regionsB R s 2048 (foldRegions s))
      (fun h R s ↦ letI : Host := h; eachArea (fun r ↦ regionsB R s 2048 [r]) (foldRegions s))
  | "c1:pre.Regions.Pairwise" => c1 fun s ↦ decide ((foldRegions s).Pairwise fun a b ↦ apartB a.1 a.2 b.1 b.2 = true)
  | "c2:StateBuffers" => psPremise key stop rPs "the frame word 7824 (c2:toNat)"
  | "c2:VecEOf" => c2 fun s ↦ vecEAtR s (rspAt s 496)
  | "c2:EsAt.NoWrap" => c2 fun s ↦ noWrapB (wPtr s) (24 * pLen s)
  | "c2:EsAt.BytesAt" => c2 fun s ↦ esAtR s (wPtr s) (pLen s)
  | "c2:size" => c2 fun s ↦ isPow2 (pLen s)
  | "c2:size#2" => chosen key "w := the p.size scalars at the frame word 464"
  | "c2:ite" => .notChecked key "free: current, next, Whir levels that the statement leaves free (not tied to level or to the config)"
  | "c2:CutTreeAt.VecAt" | "c2:CutTreeAt.DigestsAt" | "c2:CutTreeAt.UsizeAt" | "c2:CutTreeAt.UsizeAt#2" =>
      .notChecked key "free: oldTree, oldNodes, oldHeight, oldCut, oldWord (the previous tree, which the statement does not tie to the state; DigestsAt would also need the tree evaluated)"
  | _ => .todo key

/-- The query grind's `WhirConfig` (the frame word `2072`), the level's index and the query count's address. -/
def gConfig (s : Stop) : BitVec 64 := pAt s (s.reg .rsp) 2072
def gIndex (t : Bool) (s : Stop) : Nat := if t then wAt s (s.reg .rsp) 928 - 1 else wAt s (s.reg .rsp) 48
def gCountAt (t : Bool) (s : Stop) : BitVec 64 :=
  (if t then pAt s (gConfig s) 48 else pAt s (s.reg .rsp) 2616) + BitVec.ofNat 64 (8 * gIndex t s)
def gHeightWord (t : Bool) (s : Stop) : Nat := if t then (s.reg .r13).toNat else wAt s (s.reg .rsp) 656
def gText (t : Bool) (s : Stop) : String :=
  s!"config {(gConfig s).toNat} with {wAt s (gConfig s) 56} levels, index {gIndex t s}, count at {(gCountAt t s).toNat} = {wordVal s (gCountAt t s) 8}, 2^height {gHeightWord t s}"

/-- The premise `key` of C10.07 at the grind's call `grind` (`t`: terminal). -/
def grindP (t : Bool) (key : String) : Premise :=
  let g := fun (f : Stop → Bool) ↦ atStop "grind" key f (gText t) "count := the word at the query count's address; height := log2 of the height word"
  match key with
  | "StateBuffers" => psPremise key "grind" (fun s ↦ s.reg .rdi) "rdi"
  | "lt" => g fun s ↦ decide (gIndex t s < wAt s (gConfig s) 56)
  | "UsizeAt.lt" | "UsizeAt.BytesAt" => g fun s ↦ mappedAtB s (gCountAt t s) 8
  | "lt#2" => g fun s ↦ decide (2 ≤ gHeightWord t s)
  | "le" => g fun s ↦ decide (gHeightWord t s < 2 ^ 64) && decide ((gHeightWord t s).log2 ≤ 63)
  | "lt#3" => g fun s ↦ decide (0 < wordVal s (gCountAt t s) 8)
  | _ => .todo key

/-- The query positions: the `Vec<usize>` at `1856(%rsp)` (its buffer the frame word `1864`, its length the word at `1872`). -/
def qsPtr (s : Stop) : BitVec 64 := pAt s (s.reg .rsp) 1864
def qsLen (s : Stop) : Nat := wAt s (s.reg .rsp) 1872
def qsText (s : Stop) : String := s!"qs: {qsLen s} words at {(qsPtr s).toNat}: {(usizesOf s (qsPtr s) (min (qsLen s) 8))}"
def qsGhost : String := "qs := the Vec<usize> at rsp + 1856 (its buffer the frame word 1864)"
def freeData : String :=
  "needs a.data, the ProverData's address: a free ghost that the statement does not tie to the state at this stop (and CodewordAt, CutTreeAt need the encoder and the tree evaluated)"

/-- The premise `key` of C10.08 at the query powers' return `powers`. -/
def authP (key : String) : Premise :=
  let q := fun (f : Stop → Bool) ↦ atStop "powers" key f qsText qsGhost
  match key with
  | "StateBuffers" => psPremise key "powers" rPs "a.ps := the frame word 7824"
  | "toNat" => chosen key "a.ps := the frame word 7824"
  | "UsizesAt.NoWrap" => q fun s ↦ noWrapB (qsPtr s) (8 * qsLen s)
  | "UsizesAt.forall" => q fun s ↦ usizesAtR s (qsPtr s) (qsLen s)
  | "forall#2" => .notChecked key "needs a.μ, a.ρ and the stack (stackTree's height), ghosts of the ProverData at a.data, which the statement does not tie to this state"
  | "forall#3" => .notChecked key "free: a.owned, the heap blocks the opening owns (not tied to this state)"
  | _ => .notChecked key freeData

/-- `LigeroWitness::open`'s arguments: the codeword at RSI, its `2^(cols + rate)` at `160` and `2^k` at `168`; the `rcx` queries at RDX. -/
def lN (s : Stop) : Nat := wAt s (s.reg .rsi) 160
def lText (s : Stop) : String :=
  s!"codeword {s.reg .rsi}: tag {wAt s (s.reg .rsi) 0}, 2^(cols+rate) {lN s}, 2^k {wAt s (s.reg .rsi) 168}; {(s.reg .rcx).toNat} queries at {s.reg .rdx}: {usizesOf s (s.reg .rdx) (min (s.reg .rcx).toNat 8)}"

/-- The premise `key` of C10.09 at the call `open`. -/
def ligP (key : String) : Premise :=
  let g := fun (f : Stop → Bool) ↦ atStop "open" key f lText "cols + rate := log2 of the word at rsi + 160, k := log2 of the word at rsi + 168, qs := the rcx words at rdx"
  match key with
  | "ExtBacking.lt" => g fun s ↦ decide (wAt s (s.reg .rsi) 0 < 2)
  | "ExtBacking.NttAt" => atStop "open" key (fun s ↦ isPow2 (lN s) && nttAtB s (off (s.reg .rsi) 72) (lN s).log2) lText
      "partly: b.ev, b.tb the pointers at rsi + 80, rsi + 104; cols + rate := log2 of the word at rsi + 160 (p, cols, k, rate as the codeword's are not read)"
  | "UsizeAt.lt" | "UsizeAt.BytesAt" => g fun s ↦ mappedAtB s (off (s.reg .rsi) 160) 8 && isPow2 (lN s) && decide (lN s < 2 ^ 64)
  | "UsizeAt#2.lt" | "UsizeAt#2.BytesAt" => g fun s ↦ mappedAtB s (off (s.reg .rsi) 168) 8 && isPow2 (wAt s (s.reg .rsi) 168)
  | "UsizesAt.NoWrap" => g fun s ↦ noWrapB (s.reg .rdx) (8 * (s.reg .rcx).toNat)
  | "UsizesAt.forall" => g fun s ↦ usizesAtR s (s.reg .rdx) (s.reg .rcx).toNat
  | "forall" => g fun s ↦ decide ((s.reg .rcx).toNat ≤ lenCap) && (usizesOf s (s.reg .rdx) (s.reg .rcx).toNat).all (· < lN s)
  | "Mapped" => g fun s ↦ mappedAtB s (s.reg .rdi) 48
  | "ExtBacking.CodewordAt" => .notChecked key "needs the codeword of p (ligeroCommitExt's rows) evaluated from p, a free ghost the state holds only encoded"
  | "ExtBacking.CutTreeAt" => .notChecked key "needs the tree's digests of ligeroCommitExt p (Keccak over the codeword's rows); no check evaluates the tree"
  | _ => .todo key

/-- The `ExtBacking` at `rsp + o` (the codeword, its NTT at `+ 72`): its tag below `2`, its NTT of the codeword's `log_d` at `+ 8`. -/
def extLt (stop key : String) (o : Nat) : Premise :=
  atStop stop key (fun s ↦ decide (wAt s (rspAt s o) 0 < 2)) (fun s ↦ s!"tag at rsp + {o}: {wAt s (rspAt s o) 0}")
def extNtt (stop key : String) (o : Nat) : Premise :=
  atStop stop key (fun s ↦ nttAtB s (rspAt s (o + 72)) (wAt s (rspAt s o) 8)) (fun s ↦ s!"log_d at rsp + {o + 8}: {wAt s (rspAt s o) 8}")
    s!"partly: the NTT's dimension := the codeword's log_d at rsp + {o + 8} (cols + rate of the model's p, next not read)"

/-- The premises on the tables `p` (`496(%rsp)`) and `w` (the frame word `464`) at the stop `stop`, under the keys' prefix `pre`. -/
def pwP (stop key : String) : Option Premise :=
  let c := fun (f : Stop → Bool) ↦ some (atStop stop key f pwText "p := the Vec at rsp + 496, w := its length of scalars at the frame word 464")
  if key.endsWith "VecEOf" then c fun s ↦ vecEAtR s (rspAt s 496)
  else if key.endsWith "EsAt.NoWrap" || key.endsWith "EsAt#2.NoWrap" then c fun s ↦ noWrapB (wPtr s) (24 * pLen s)
  else if key.endsWith "EsAt.BytesAt" || key.endsWith "EsAt#2.BytesAt" then c fun s ↦ esAtR s (wPtr s) (pLen s)
  else none

/-- The premise `key` of C10.10 at block 712. -/
def induceP (key : String) : Premise :=
  if key == "c2:EsAt.NoWrap" || key == "c2:EsAt.BytesAt" then
    .notChecked key "free: level (a Whir level the statement leaves free), which fixes rows' length qs.length * 2^level.fold"
  else
  match pwP "b712" key with
  | some p => p
  | none =>
  let q := fun (f : Stop → Bool) ↦ atStop "b712" key f qsText qsGhost
  match key with
  | "c2:UsizesAt.NoWrap" => q fun s ↦ noWrapB (qsPtr s) (8 * qsLen s)
  | "c2:UsizesAt.forall" => q fun s ↦ usizesAtR s (qsPtr s) (qsLen s)
  | "c2:EAt" => atStop "b712" key (fun s ↦ esAtR s (rspAt s 2656) 1) (fun s ↦ s!"rsp {s.reg .rsp}") "lam := the scalar at rsp + 2656"
  | "c2:size" => atStop "b712" key (fun s ↦ isPow2 (pLen s)) pwText
  | "c2:size#2" => chosen key "w := the p.size scalars at the frame word 464"
  | "c2:ExtBacking.lt" => extLt "b712" key 2688
  | "c2:ExtBacking.NttAt" => extNtt "b712" key 2688
  | "c2:ExtBacking.CodewordAt" => .notChecked key "needs the codeword of p (ligeroCommitExt's rows) evaluated; no check evaluates the encoder"
  | "c2:ExtBacking.CutTreeAt" => .notChecked key "needs the tree's digests of ligeroCommitExt p; no check evaluates the tree"
  | "c2:EsAt#3.NoWrap" | "c2:EsAt#3.BytesAt" | "c2:size#3" => .notChecked key "free: eqPtr, eq (the statement does not tie them to the state)"
  | "c1:lt" | "c1:size" | "c1:size#2" => .notChecked key "free: chunk, w, eq: a hypothesis of the glue conjunct, which is on the model (no state)"
  | _ => .notChecked key "free: level, next, rs (Whir levels and challenges that the statement leaves free)"

/-- The premise `key` of C10.11 at block 1292. -/
def termP (key : String) : Premise :=
  match pwP "b1292" key with
  | some p => p
  | none =>
  match key with
  | "StateBuffers" => psPremise key "b1292" rPs "ps := the frame word 7824 (toNat)"
  | "ExtBacking.lt" => extLt "b1292" key 1680
  | "ExtBacking.NttAt" => extNtt "b1292" key 1680
  | "le" => atStop "b1292" key (fun s ↦ isPow2 (pLen s) && decide ((pLen s).log2 ≤ LeanVM.Parameters.Whir.residualMaxLog)) pwText
  | "size#2" => atStop "b1292" key (fun s ↦ isPow2 (pLen s)) pwText
  | "size#3" => chosen key "w := the p.size scalars at the frame word 464"
  | "size" => .notChecked key "free: oracleMsg, the message the terminal tree commits (not in the state at this stop)"
  | "lt" => .notChecked key "free: terminal, a Whir level the statement leaves free"
  | "ExtBacking.CodewordAt" => .notChecked key "needs the codeword of oracleMsg (free, not in the state) evaluated"
  | "ExtBacking.CutTreeAt" => .notChecked key "needs the tree's digests of ligeroCommitExt oracleMsg (free); no check evaluates the tree"
  | _ => .todo key

/-- `OpenArgs` at `open_batch_mixed_whir_stacked`'s entry: RDI the `ProverState`, RSI μ, RDX the stack's `Vec`, RCX the `ProverData` (ρ its
word at `24`), R8 the `WhirConfig`, R9 the claims (as many as the stack word `1`), the stack word `2` the `RingSwitchOpen`. -/
def oRho (s : Stop) : Nat := dataRho s (s.reg .rcx)
def oLanes (s : Stop) : Nat := lanesOf (vLen s (s.reg .rdx)) (openMu s)
def oText (s : Stop) : String :=
  s!"μ {openMu s}, ρ {oRho s}, stack length {vLen s (s.reg .rdx)}, nLanes {oLanes s}, claims {openCount s}, levels {wAt s (s.reg .r8) 56}, {ringText s (openRingArg s)}"
def oGhosts : String := "a read off the entry's registers and stack words (OpenPre's reg premises); a.ρ := the ProverData's word at 24"

/-- `a.regions`, as the entry's memory holds the arguments. -/
def openRegions (s : Stop) : List (BitVec 64 × Nat) :=
  let r := openRingArg s; let c := vecPtr s r; let n := openCount s
  [(s.reg .rdi, 288), (s.reg .rdx, 24), (s.reg .rcx, 168), (s.reg .r8, 64), (s.reg .r9, 56 * n), (r, 32), (c, 48),
    (vecPtr s c, 24 * vLen s c), (vecPtr s (c + 24#64), 24 * vLen s (c + 24#64))] ++ configRegions s (s.reg .r8) ++
    (List.range (min n lenCap)).map fun i ↦ let a := claimAddr (s.reg .r9) i; (vecPtr s a, 24 * vLen s a)

/-- `a.regions ++ a.owned ++ a.psBufs.blocks`, `a.owned := a.taken m.dmem`. -/
def openAll (s : Stop) : List (BitVec 64 × Nat) :=
  openRegions s ++ openTaken s (s.reg .rdx) (s.reg .rcx) ++ psBlocks s (s.reg .rdi)

/-- The premise `key` of C10.12 at the entry `entry`. -/
def openP (key : String) : Premise :=
  let g := fun (f : Stop → Bool) ↦ atStop "entry" key f oText oGhosts
  let withRec := fun (f : Rec → Stop → Bool) ↦
    ({ name := key, stops := ["entry"], check := fun c ↦ c.at "entry" fun s ↦ (verdictOf (f c.rcd s) (oText s), oGhosts) } : Premise)
  let layout := "needs a.layout (a Verifier.Layout), which no check reads at this stop"
  match key with
  | "OpenPre.VtablesAt" => atHost "entry" key (fun h s ↦ letI : Host := h; vtablesAtB s ProverAsm.Statement.Whir.X64.openVtables) (fun _ _ ↦ "openVtables")
  | "OpenPre.ProverStateAt" => psPremise key "entry" (fun s ↦ s.reg .rdi) "rdi"
  | "OpenPre.ladder" => g fun s ↦ configAtR s (s.reg .r8) && decide (LeanVM.Parameters.Whir.ladder (openMu s) (oRho s) = some (levelsOf s (s.reg .r8)))
  | "OpenPre.VecKAt" => g fun s ↦ vecKAtR s (s.reg .rdx)
  | "OpenPre.length" => g fun s ↦ decide (openMu s ≤ 64) && vLen s (s.reg .rdx) % 2 ^ (openMu s - 6) == 0
  | "OpenPre.le" => g fun s ↦ decide (1 ≤ oLanes s)
  | "OpenPre.le#2" => g fun s ↦ decide (oLanes s ≤ 64)
  | "OpenPre.WhirConfigAt" => g fun s ↦ configAtR s (s.reg .r8)
  | "OpenPre.le#4" => g fun s ↦ decide (openCount s + 1 ≤ LeanVM.Protocol.Verifier.maxStackedClaims)
  | "OpenPre.stackArg" => chosen key "a.rest.length := stackArg 1 (a.rest: the claims at r9)"
  | "OpenPre.stackArg#2" => chosen key "a.ring := stackArg 2"
  | "OpenPre.StackClaimsAt" => atStop "entry" key (fun s ↦ stackClaimsAtR s (s.reg .r9) (openCount s)) (fun s ↦ claimsText s (s.reg .r9) (openCount s))
      "partly: the claims as the memory holds them (a.rest's ClaimDescs, a column claim's layout, not read)"
  | "OpenPre.forall" => atStop "entry" key (fun s ↦ (List.range (openCount s)).all fun i ↦ decide (vLen s (claimAddr (s.reg .r9) i) ≤ openMu s))
      (fun s ↦ s!"μ {openMu s}: {claimsText s (s.reg .r9) (openCount s)}")
      "partly: each claim's point at most μ long (Sliced's variableCount and stackLog need the layout, not read)"
  | "OpenPre.RingOpenAt" => atStop "entry" key (fun s ↦ ringOpenAtR s (openRingArg s)) (fun s ↦ ringText s (openRingArg s))
      "partly: the RingSwitchOpen at stackArg 2 read; that its offset is ringBlock a.μ a.layout is not checked (the layout is not read)"
  | "OpenPre.length#3" => g fun s ↦ ringSlicesLen s (openRingArg s) == 64
  | "OpenPre.forall#2" => withRec fun R s ↦ blocksLiveB R s (openTaken s (s.reg .rdx) (s.reg .rcx))
  | "OpenPre.forall#3" => chosen key "a.owned := a.taken m.dmem"
  | "OpenPre.forall#4" => withRec fun R s ↦ blocksLiveB R s (psBlocks s (s.reg .rdi))
  | "OpenPre.RegionsRo" => regionsRoPremise key "entry" 2048 (fun _ s ↦ openAll s)
      (fun h _ ↦ letI : Host := h; ProverAsm.Statement.Whir.X64.openRo)
  | "OpenPre.TablesAt" => atHost "entry" key (fun h s ↦ letI : Host := h
      tablesAtB s 2048 ProverAsm.Statement.Whir.X64.openJobTables) fun _ _ ↦ "openJobTables"
  | "OpenPre.forall#5" => atHost "entry" key (fun h s ↦ letI : Host := h
      ProverAsm.Statement.Whir.X64.openJumps.all fun j ↦ jumpTabB s j.1 j.2.length fun i ↦ j.2.getD i "")
      fun _ _ ↦ "openJumps"
  | "OpenPre.TlsIndexAt" => onIndex key "entry" scratchTlsIndexLabel fun h s ↦ letI : Host := h
      tlsIndexAtB s (addrOf scratchTlsIndexLabel)
  | "OpenPre.TlsIndexAt#2" => onIndex key "entry" workerIdTlsIndexLabel fun h s ↦ letI : Host := h
      tlsIndexAtB s (addrOf workerIdTlsIndexLabel)
  | "OpenPre.RodataSafe" => rodataPremise key "entry" fun h _ ↦ letI : Host := h; ProverAsm.Statement.Whir.X64.openRo
  | "OpenPre.ScratchPre#2" => scratchPremise key "entry" fun h _ ↦ letI : Host := h; ProverAsm.Statement.Whir.X64.openRo
  | "OpenPre.forall#6" => scratchStackPremise key "entry" 2048
  | "OpenPre.ClaimOnceVtableAt" => atHost "entry" key (fun h s ↦ letI : Host := h; claimOnceVtableAtB s)
      fun _ _ ↦ "claim vtable"
  | "OpenPre.OnceErrnoSlot" => atHost "entry" key (fun h s ↦ letI : Host := h; onceErrnoB s 2048)
      fun _ _ ↦ "__errno_location's GOT slot is not mapped, wraps or is on the stack"
  | "OpenPre.ScratchDtpoff" => chosen key
      "sc.off := scratchOff, the record image's SCRATCH@DTPOFF (the host's labels take it from the image's dtpoff list, Record.lean); the contract's off, F.scratchOff, is to be that value, which the end statement fixes from the image"
  | "OpenPre.CxaThreadAtexitLinked" => atHost "entry" key
      (fun h _ ↦ letI : Host := h; decide ((Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0))
      fun _ _ ↦ "__cxa_thread_atexit_impl is at 0"
  | "OpenPre.ScratchPre" => scratchPremise key "entry" fun h s ↦ letI : Host := h
      openAll s ++ ProverAsm.Statement.tableRegions (ProverAsm.Statement.Whir.X64.openTables ++ ProverAsm.Statement.Whir.X64.calleeTables)
  | "OpenPre.SharedApart" => sharedPremise key "entry" 2048 (fun _ s ↦ openAll s) (fun _ _ ↦ [])
  | "OpenPre.length#2" | "OpenPre.le#3" | "OpenPre.stackLog" | "OpenPre.stackLanes" => .notChecked key layout
  | "OpenPre.ProverDataAt" => .notChecked key "partly: the + line checks its NttAt and UsizeAt; CodewordAt and CutTreeAt need the stack's codeword and the tree's digests evaluated, which no check does"
  | "OpenPre.CalleesPre" => calleesPremise key "entry" 2048 (fun h ↦ letI : Host := h; ProverAsm.Statement.Whir.X64.openTables)
      (fun h s ↦ letI : Host := h; openAll s ++ s.scratches.regions s.threadCount) s!"rs := a.regions ++ a.owned ++ a.psBufs.blocks ++ sc.regions T; {oGhosts}"
  | _ => .todo key

/-- `+` the parts of `OpenPre.ProverDataAt` that the record decides: `NttAt` and the row words at `160`. -/
def openDataPart : Premise :=
  atStop "entry" "+ OpenPre.ProverDataAt: NttAt (rcx + 72) and UsizeAt (rcx + 160) (rowWordsOf nLanes)"
    (fun s ↦ let p := s.reg .rcx
      nttAtB s (off p 72) (openMu s - 6 + oRho s) && usizeAtB s (off p 160) (ProverAsm.Statement.Commit.X64.rowWordsOf (oLanes s))) oText oGhosts

/-- `OpeningCalls rt S0 Sw tb cell offS` (`Bundles.lean`) at `fold_lsb`'s entry, under `c1:`: its parts are `RowsCalls`' (`CodeAndRuntime`, `CxaThreadAtexitLinked`). -/
def openingCallsK : List Premise :=
  (rowsCallsPremises "entry").map fun p ↦ { p with name := p.name.replace "RowsCalls" "c1:OpeningCalls" }

/-- A check on the entry `entry` and the state `batch`. -/
def twoStops (key : String) (f : Stop → Stop → Bool) (vals : Stop → Stop → String) (ghosts : String) : Premise :=
  { name := key, stops := ["entry", "batch"], check := fun c ↦ c.at "entry" fun e ↦ c.at "batch" fun s ↦ (verdictOf (f e s) (vals e s), ghosts) }

/-!
# C10.01

`DeploymentTargets.C10.AssembleActualClaims`. `pcs::open`'s entry: the claims' vectors that the wrapper assembles.

The variables, and how each is read from the record:

- `ty : Types`: a ghost: read from the record where a premise names its words, else chosen.
- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `l : Layout ty`: a ghost: read from the record where a premise names its words, else chosen.
- `bus : List ColumnClaim`: a ghost: read from the record where a premise names its words, else chosen.
- `tables : List TableClaims`: a ghost: read from the record where a premise names its words, else chosen.
- `rPi : E`: a ghost: read from the record where a premise names its words, else chosen.
- `pi : E × E`: a ghost: read from the record where a premise names its words, else chosen.
- `ood : StackClaim`: a ghost: read from the record where a premise names its words, else chosen.
- `ring : Opening`: a ghost: read from the record where a premise names its words, else chosen.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `pointPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oodPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `ringPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `pointPtrs : List (BitVec 64)`: a ghost: read from the record where a premise names its words, else chosen.
- `ringBufs : RingBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => (st.pc = label! openLabel ∧ reg st.data rdi = ps ∧ ∃ σ' ptrs rb, StateBuffers σ' st.data ps sp proof openings ∧ stackArg st.data 1 = (finishClaims l bus tables rPi pi ++ [ood]).length ∧ StackClaim
-/

def w3C1001 : Row := Row.gid {
  id := "C10.01"
  thm := "DeploymentTargets.C10.AssembleActualClaims"
  draft := true
  work := ["C10.01"]
  stops := [entryStop pcsOpenCode]
  premises := [
    codeAt (symOf pcsOpenCode) "entry",
    rtPrePremise "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack" "entry" 2048,
    .notChecked "RtPre.Inv" "a free predicate",
    psPremise "StateBuffers" "entry" (fun s ↦ s.reg .rdi) "rdi",
    atStop "entry" "length" (fun s ↦ ringSlicesLen s (s.reg .r9) == 64) (fun s ↦ ringText s (s.reg .r9)) "ring: the RingSwitchOpen at r9",
    .notChecked "reg" "the ghost ps is read from register rdi: it has no value to compare with",
    .notChecked "reg#2" "the ghost pointPtr is read from register rcx: it has no value to compare with",
    .notChecked "toNat" "needs the upstream stages' model values l, bus, tables, rPi, pi (finishClaims), which no record holds: only their count r8 is in the state",
    .notChecked "reg#3" "the ghost ringPtr is read from register r9: it has no value to compare with",
    chosen "eq_oodPtr" "oodPtr := rsi + 168",
    atStop "entry" "StackClaimsAt.NoWrap" (fun s ↦ noWrapB (s.reg .rcx) (56 * (s.reg .r8).toNat)) (fun s ↦ s!"rcx {s.reg .rcx}, r8 {s.reg .r8}")
      "the claims' count: r8 (the premise toNat)",
    chosen "StackClaimsAt.length" "pointPtrs := the points' buffers of the r8 claims from rcx",
    atStop "entry" "StackClaimsAt.forall" (fun s ↦ stackClaimsAtR s (s.reg .rcx) (s.reg .r8).toNat)
      (fun s ↦ s!"rcx {s.reg .rcx}, r8 {s.reg .r8}: {claimsText s (s.reg .rcx) (s.reg .r8).toNat}")
      "partly: the r8 claims as the memory holds them (that they are finishClaims of the model's l, bus, tables, rPi, pi is not checked)",
    atStop "entry" "exists" (fun s ↦ stackClaimAtR s (s.reg .rsi + 168#64)) (fun s ↦ s!"rsi {s.reg .rsi}") "ood: the StackClaim at rsi + 168",
    atStop "entry" "RingOpenAt.VecAt" (fun s ↦ vecAtB s (s.reg .r9) (vecPtr s (s.reg .r9)) 1) (fun s ↦ ringText s (s.reg .r9)) "ringBufs.claims: the Vec at r9",
    atStop "entry" "RingOpenAt.UsizeAt" (fun s ↦ mappedAtB s (s.reg .r9 + 24#64) 8) (fun s ↦ ringText s (s.reg .r9))
      "partly: the offset at r9 + 24 read (that it is (l.window qkeccak).1 of the model's layout l is not checked)",
    atStop "entry" "RingOpenAt.VecEAt" (fun s ↦ vecEAtR s (vecPtr s (s.reg .r9))) (fun s ↦ ringText s (s.reg .r9)) "ring.point: read",
    atStop "entry" "RingOpenAt.VecEAt#2" (fun s ↦ vecEAtR s (vecPtr s (s.reg .r9) + 24#64)) (fun s ↦ ringText s (s.reg .r9)) "ring.slices: read"] }

/-!
# C10.02

`DeploymentTargets.C10.OpeningEntry`. The call of `pcs::open` in `prove_execution` (directive 6456 in the pinned code). The premises are on the state at the call.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `commitStackVec : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `commitData : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oodPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `commitBufs : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `oodPoint : List E`: a ghost: read from the record where a premise names its words, else chosen.
- `oodValue : E`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => (st.pc = label! openLabel ∧ ∃ σ' args, OpenPre rt S σ' threads pool wp tb cell sc args st.data ∧ args.ps = a.ps ∧ args.sponge = a.sponge ∧ args.proof = a.proof ∧ args.openings = a.openings ∧ args.
-/

def w3C1002 : Row := Row.gid {
  id := "C10.02"
  thm := "DeploymentTargets.C10.OpeningEntry"
  draft := true
  work := ["C10.02"]
  stops := [atD "call" proveCode (callIdx proveCode pcsOpenSym 0)]
  premises := [
    codeAt (symOf proveCode) "call",
    rtPrePremise "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack" "call" 2048,
    .notChecked "RtPre.Inv" "a free predicate",
    poolReadyPremise "PoolReady" "call",
    .notChecked "reg" "the ghost a.ps is read from register rdi: it has no value to compare with",
    .notChecked "reg#2" "the ghost commitData is read from register rsi: it has no value to compare with",
    .notChecked "reg#3" "the ghost commitStackVec is read from register rdx: it has no value to compare with",
    .notChecked "reg#4" "the ghost a.claims is read from register rcx: it has no value to compare with",
    .notChecked "toNat" "the ghost a.rest.length is read from register r8: it has no value to compare with",
    .notChecked "reg#5" "the ghost a.ring is read from register r9: it has no value to compare with",
    .notChecked "eq_oodPtr" "the ghost is an address from another ghost: chosen",
    atStop "call" "UsizeAt.lt & UsizeAt.BytesAt" (fun s ↦ mappedAtB s (s.reg .rsi + 224#64) 8) (fun s ↦ s!"rsi {s.reg .rsi}") "a.μ := the word at rsi + 224",
    atStop "call" "UsizeAt#2.lt & UsizeAt#2.BytesAt" (fun s ↦ mappedAtB s (s.reg .rsi + 232#64) 8) (fun s ↦ s!"rsi {s.reg .rsi}") "a.ρ := the word at rsi + 232",
    atStop "call" "VecKAt.VecAt & VecKAt.KsAt" (fun s ↦ vecKAtR s (s.reg .rdx)) (fun s ↦ s!"rdx {s.reg .rdx}, len {vLen s (s.reg .rdx)}")
      "a.stackBuf, a.stack: the Vec at rdx",
    .notChecked "ProverDataAt.CodewordAt" "needs the stack's Reed-Solomon codeword (laneMsg encoded, CodewordAt) evaluated from the stack's words; no check evaluates the encoder",
    atStop "call" "ProverDataAt.NttAt" (fun s ↦ let p := s.reg .rsi; nttAtB s (off p 72) (wAt s p 224 - 6 + wAt s p 232))
      (fun s ↦ s!"μ {wAt s (s.reg .rsi) 224}, ρ {wAt s (s.reg .rsi) 232}") "commitBufs.ev, .tb: the pointers at rsi + 80 and rsi + 104",
    .notChecked "ProverDataAt.CutTreeAt" "needs the tree's digests of the committed word (Keccak over the codeword's rows); no check evaluates the tree",
    atStop "call" "ProverDataAt.UsizeAt" (fun s ↦ let p := s.reg .rsi
        usizeAtB s (off p 160) (ProverAsm.Statement.Commit.X64.rowWordsOf (lanesOf (vLen s (s.reg .rdx)) (wAt s p 224))))
      (fun s ↦ s!"word at rsi + 160 {wAt s (s.reg .rsi) 160}, stack length {vLen s (s.reg .rdx)}, μ {wAt s (s.reg .rsi) 224}"),
    psPremise "StateBuffers" "call" (fun s ↦ s.reg .rdi) "rdi",
    atStop "call" "StackClaimsAt.NoWrap" (fun s ↦ noWrapB (s.reg .rcx) (56 * (s.reg .r8).toNat)) (fun s ↦ s!"rcx {s.reg .rcx}, r8 {s.reg .r8}")
      "a.rest.length := r8",
    chosen "StackClaimsAt.length" "a.claimPtrs := the points' buffers of the r8 claims from rcx",
    atStop "call" "StackClaimsAt.forall" (fun s ↦ stackClaimsAtR s (s.reg .rcx) (s.reg .r8).toNat)
      (fun s ↦ s!"rcx {s.reg .rcx}, r8 {s.reg .r8}: {claimsText s (s.reg .rcx) (s.reg .r8).toNat}")
      "partly: the claims as the memory holds them (a.rest's ClaimDescs, a column claim's layout, are not read)",
    atStop "call" "exists" (fun s ↦ stackClaimAtR s (s.reg .rsi + 168#64) && wAt s (s.reg .rsi + 168#64) 24 == 0)
      (fun s ↦ s!"rsi {s.reg .rsi}, offset {wAt s (s.reg .rsi + 168#64) 24}") "oodPoint, oodValue: the StackClaim at rsi + 168, its offset 0",
    atStop "call" "length" (fun s ↦ vLen s (s.reg .rsi + 168#64) == wAt s (s.reg .rsi) 224)
      (fun s ↦ s!"oodPoint length {vLen s (s.reg .rsi + 168#64)}, μ {wAt s (s.reg .rsi) 224}"),
    atStop "call" "RingOpenAt.VecAt" (fun s ↦ vecAtB s (s.reg .r9) (vecPtr s (s.reg .r9)) 1) (fun s ↦ ringText s (s.reg .r9)) "a.ringBufs.claims: the Vec at r9",
    atStop "call" "RingOpenAt.UsizeAt" (fun s ↦ mappedAtB s (s.reg .r9 + 24#64) 8) (fun s ↦ ringText s (s.reg .r9))
      "partly: (a.layout.placement qkeccak).index := the offset at r9 + 24 (the layout is not read)",
    atStop "call" "RingOpenAt.VecEAt" (fun s ↦ vecEAtR s (vecPtr s (s.reg .r9))) (fun s ↦ ringText s (s.reg .r9)) "a.point: read",
    atStop "call" "RingOpenAt.VecEAt#2" (fun s ↦ vecEAtR s (vecPtr s (s.reg .r9) + 24#64)) (fun s ↦ ringText s (s.reg .r9)) "a.slices: read",
    atStop "call" "le" (fun s ↦ decide (LeanVM.Parameters.Whir.minLogStack ≤ muAtCall s)) (fun s ↦ s!"μ {muAtCall s}"),
    atStop "call" "le#2" (fun s ↦ decide (muAtCall s ≤ LeanVM.Parameters.Whir.maxLogStack)) (fun s ↦ s!"μ {muAtCall s}"),
    atStop "call" "le#3" (fun s ↦ mappedAtB s (reg64 s "rsi" + BitVec.ofNat 64 232) 8 && decide (1 ≤ wordVal s (reg64 s "rsi" + BitVec.ofNat 64 232) 8)) (fun s ↦ s!"rsi = {regNat s "rsi"}") "ρ := the word at rsi + 232",
    atStop "call" "le#4" (fun s ↦ mappedAtB s (reg64 s "rsi" + BitVec.ofNat 64 232) 8 && decide (wordVal s (reg64 s "rsi" + BitVec.ofNat 64 232) 8 ≤ 4)) (fun s ↦ s!"rsi = {regNat s "rsi"}") "ρ := the word at rsi + 232",
    atStop "call" "length#2" (fun s ↦ decide (muAtCall s ≤ 64) && decide (vLen s (s.reg .rdx) % 2 ^ (muAtCall s - 6) = 0)) lanesText,
    atStop "call" "le#5" (fun s ↦ decide (1 ≤ lanesAtCall s)) lanesText,
    atStop "call" "le#6" (fun s ↦ decide (lanesAtCall s ≤ 64)) lanesText,
    .notChecked "stackLog" "needs a.layout (a Verifier.Layout), which no check reads at this stop",
    .notChecked "stackLanes" "needs a.layout (a Verifier.Layout), which no check reads at this stop",
    .notChecked "length#3" "needs a.layout (a Verifier.Layout), which no check reads at this stop: q_keccak's variableCount",
    atStop "call" "length#4" (fun s ↦ ringSlicesLen s (s.reg .r9) == 64) (fun s ↦ ringText s (s.reg .r9))] ++
    ringWindowK "call" "" (fun s ↦ s.reg .r9) muAtCall ++ [
    atStop "call" "forall" (fun s ↦ claimsWindowB s (s.reg .rcx) (s.reg .r8).toNat (muAtCall s))
      (fun s ↦ s!"μ {muAtCall s}: {claimsText s (s.reg .rcx) (s.reg .r8).toNat}")
      "partly: Window of each claim's offset and point length as the memory holds them (Sliced of a column claim needs its layout, not read)",
    atStop "call" "le#7" (fun s ↦ decide ((s.reg .r8).toNat + 2 ≤ LeanVM.Protocol.Verifier.maxStackedClaims)) (fun s ↦ s!"r8 {s.reg .r8}")] }

/-!
# C10.03

`DeploymentTargets.C10.PreparedRingSwitch`. The ring switch of `open_batch_mixed_whir_stacked`, from directive 86.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tlsIndex : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => st.pc = addrOf (cuts.openBase + 1627) ∧ (fun m m' => RingPost rt S σ openRingLoc a.sponge a.point a.slices m m' ∧ ProverStateAt m'.dmem a.ps (sampledN a.sponge 16).2 a.proof a.openings a.psBufs) m
-/

def w3C1003 : Row := Row.gid {
  id := "C10.03"
  thm := "DeploymentTargets.C10.PreparedRingSwitch"
  draft := true
  work := ["C10.03"]
  stops := [atD "ring" openCode 86]
  premises := [
    codeAt (symOf openCode) "ring",
    chosen "ps" "a.ps := openRingLoc.ps, the frame word 280",
    chosen "ring" "a.ring := openRingLoc.ring, the frame word 18072",
    psPremise "ProverStateAt" "ring" ringPs "the frame word 280",
    rtPrePremise "RingPre.RtPre" "ring" 2048,
    keyed (rspModAt "ring" "" 16 0) "RingPre.eq_hMod",
    keyed (dfAt "ring" "") "RingPre.df",
    atHost "ring" "RingPre.RcAt" (fun h s ↦ letI : Host := h; rcAtB s) (fun _ _ ↦ "the round constants are not at their label"),
    atHost "ring" "RingPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s 2048 ProverAsm.Statement.Whir.X64.openTables)
      (fun _ s ↦ s!"rsp {s.reg .rsp}") "S = 2048",
    rodataPremise "RingPre.RodataSafe" "ring" (fun h _ ↦ letI : Host := h; ringRo),
    atStop "ring" "RingPre.StateAt" (fun s ↦ fsAtB s (ringPs s)) (fun s ↦ s!"ps {(ringPs s).toNat}") "a.sponge := fsOf at the frame word 280",
    atStop "ring" "RingPre.RingOpenAt" (fun s ↦ ringOpenAtR s (ringOpen s)) (fun s ↦ ringText s (ringOpen s))
      "a.ringBufs, a.point, a.slices read at the frame word 18072; (a.layout.placement qkeccak).index := its offset (the layout is not read)",
    atStop "ring" "RingPre.length" (fun s ↦ ringSlicesLen s (ringOpen s) == 64) (fun s ↦ ringText s (ringOpen s)),
    atStop "ring" "RingPre.Mapped" (fun s ↦ mappedAtB s (rspAt s 232) 24) (fun s ↦ s!"rsp {s.reg .rsp}"),
    atStop "ring" "RingPre.Mapped#2" (fun s ↦ mappedAtB s (rspAt s 5248) 4608) (fun s ↦ s!"rsp {s.reg .rsp}"),
    onPool "RingPre.Regions" "ring" false (fun h R s ↦ letI : Host := h; regionsB R s 2048 (ringRegions s))
      (fun h R s ↦ letI : Host := h; eachArea (fun r ↦ regionsB R s 2048 [r]) (ringRegions s) ++ [("pairwise apart", regionsB R s 2048 (ringRegions s))]),
    atHost "ring" "RingPre.forall" (fun h s ↦ letI : Host := h; ringRo.all fun r ↦ offStackRangeB s 2048 r.1 r.2 && (ringRegions s).all fun r' ↦ apartB r.1 r.2 r'.1 r'.2)
      (fun _ s ↦ s!"rsp {s.reg .rsp}, regions {ringRegions s}"),
    fragmentFramePremise "RingPre.FragmentFrame" "ring" 2048 18008 (fun h s ↦ letI : Host := h; ringRegions s ++ ringRo) (fun _ _ ↦ []),
    atHost "ring" "RingPre.RegionsApart" (fun h s ↦ letI : Host := h; regionsApartB [(s.reg .rsp, 18008)] (ringArgs s (ringPs s) (ringOpen s) ++ ringRo))
      (fun _ s ↦ s!"rsp {s.reg .rsp}, args {ringArgs s (ringPs s) (ringOpen s)}"),
    atStop "ring" "RingPre.liveIn" (fun s ↦ wAt s (s.reg .rsp) 104 == wAt s (ringOpen s) 8 && (s.reg .rbx).toNat == wAt s (ringOpen s) 16)
      (fun s ↦ s!"frame word 104 {wAt s (s.reg .rsp) 104}, rbx {s.reg .rbx}, {ringText s (ringOpen s)}"),
    onIndex "RingPre.Mapped#3" "ring" inTaskTlsIndexLabel (fun h s ↦ letI : Host := h; mappedAtB s (addrOf inTaskTlsIndexLabel) 16),
    onIndex "RingPre.NoWrap" "ring" inTaskTlsIndexLabel (fun h _ ↦ letI : Host := h; noWrapB (addrOf inTaskTlsIndexLabel) 16),
    onPool "RingPre.forall#2" "ring" false (fun h R s ↦ letI : Host := h; notOwnedB R s (addrOf inTaskTlsIndexLabel) 16)
      (fun h _ _ ↦ letI : Host := h; [(s!"tlsIndex := IN_TASK@TLSLD at {addrOf inTaskTlsIndexLabel}", false)])] }

/-!
# C10.04

`DeploymentTargets.C10.BatchAndBasis`. From the end of the ring switch (directive 1627 of `open_batch_mixed_whir_stacked`, `m`; its start at 86 is `m0`) to `recursive_prover_with_prepared_basis`.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `m0 : MachineData`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => (st.pc = label! recursiveLabel ∧ ∃ σ' args, RecPre rt S σ' threads pool wp tb cell sc args st.data ∧ args.B = initialBasis a.stack.toArray a.μ (a.μ - 6) (map (fun d => have c := pointOf a.μ d; { o
-/

def w3C1004 : Row := Row.gid {
  id := "C10.04"
  thm := "DeploymentTargets.C10.BatchAndBasis"
  draft := true
  work := ["C10.04"]
  stops := [entryStop openCode, atD "ring" openCode 86,
    afterD "batch" openCode 1627 "ring"]
  premises := [
    codeAt (symOf openCode) "batch",
    ringPostPremise,
    { name := "StateBuffers", stops := ["ring", "batch"], check := fun c ↦ c.at "ring" fun s0 ↦ c.at "batch" fun s ↦
        let live0 := (psBlocks s (ringPs s)).all fun b ↦ decide (b ∈ (s0.σ c.rcd).live)
        (verdictOf (whirPsB c.rcd s (ringPs s) && live0 && ringPs s == ringPs s0 && sampledAtB s0 s (ringPs s))
          s!"{psText c.rcd s (ringPs s)}; blocks live at ring {live0}; ps at ring {(ringPs s0).toNat}, sampled sponge's bytes {sampledAtB s0 s (ringPs s)}",
         "a.ps := the frame word 280; a.sponge := fsOf at ring; (sampledN a.sponge 16).2 compared with the bytes at batch; the blocks live in σ, the state at ring (m0)") },
    twoStops "StackClaimsAt.NoWrap" (fun e _ ↦ noWrapB (openClaims e) (56 * openCount e)) (fun e _ ↦ s!"claims {openClaims e}, count {openCount e}")
      "a.claims := r9 at entry, a.rest.length := its stack word 1",
    chosen "StackClaimsAt.length" "a.claimPtrs := the points' buffers of the claims",
    twoStops "StackClaimsAt.forall" (fun e s ↦ stackClaimsAtR s (openClaims e) (openCount e)) (fun e s ↦ claimsText s (openClaims e) (openCount e))
      "partly: the claims at batch as the memory holds them (a.rest's ClaimDescs not read)",
    twoStops "VecKAt.VecAt & VecKAt.KsAt" (fun e s ↦ vecKAtR s (e.reg .rdx)) (fun e s ↦ s!"stackVec {e.reg .rdx}, len {vLen s (e.reg .rdx)}")
      "a.stackVec := rdx at entry; a.stackBuf, a.stack read at batch",
    twoStops "forall" (fun e s ↦ claimsWindowB s (openClaims e) (openCount e) (openMu e)) (fun e s ↦ s!"μ {openMu e}: {claimsText s (openClaims e) (openCount e)}")
      "partly: Window of each claim (Sliced of a column claim needs its layout, not read)"] ++
    ringWindowK "entry" "" openRingArg openMu }

/-!
# C10.05

`DeploymentTargets.C10.L0LaneFold`. One lane fold, from block 122 of `recursive_prover_with_prepared_basis`.

The variables, and how each is read from the record:

- `_cuts : OpeningCuts`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `loc : RoundsLoc`: a ghost: read from the record where a premise names its words, else chosen.
- `lr : LaneRounds`: a ghost: read from the record where a premise names its words, else chosen.
- `terms : Terms`: a ghost: read from the record where a premise names its words, else chosen.
- `r : E`: a ghost: read from the record where a premise names its words, else chosen.
- `rp : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `bufs : PsBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => st.pc = label! ".LWhirRecursiveProverWithPreparedBasis_132" ∧ (fun m m' => ∃ σ', have oldVecs := [off (loc.lanes m) 160, off (loc.lanes m) 184, off (loc.lanes m) 208]; have blocks := filter (fun b
-/

def w3C1005 : Row := Row.gid {
  id := "C10.05"
  thm := "DeploymentTargets.C10.L0LaneFold"
  draft := true
  work := ["C10.05"]
  stops := [atBlock "b122" 122]
  premises := [
    codeAt (symOf recCode) "b122",
    rtPrePremise "FragmentPre.RtPre" "b122" 2048,
    poolReadyPremise "FragmentPre.PoolReady" "b122",
    keyed (rspModAt "b122" "" 16 0) "FragmentPre.eq_hMod",
    keyed (dfAt "b122" "") "FragmentPre.df",
    roundsP "b122" "FragmentPre.CalleesPre",
    roundsP "b122" "FragmentPre.Regions",
    .notChecked "FragmentPre.FramePre" "needs loc.frame, a free ghost (the fragment's frame slots, which the statement does not name): FramePre (loc.frame m) (loc.regions bufs m) m",
    roundsP "b122" "FragmentPre.ScratchPre",
    roundsP "b122" "FragmentPre.SharedApart",
    roundsP "b122" "lanes",
    roundsP "b122" "toNat",
    .notChecked "eq_rp" "the ghost rp is the address rsp + 2128: chosen",
    roundsP "b122" "LaneRoundsAt.exists",
    roundsP "b122" "LaneRoundsAt.TermsAt",
    roundsP "b122" "LaneRoundsAt.VecEOf",
    roundsP "b122" "LaneRoundsAt.VecEOf#2",
    roundsP "b122" "LaneRoundsAt.VecEOf#3",
    roundsP "b122" "LaneRoundsAt.UsizeAt",
    roundsP "b122" "LaneRoundsAt.UsizeAt#2",
    roundsP "b122" "LaneRoundsAt.nTerms",
    roundsP "b122" "LaneRoundsAt.laneBlock",
    atStop "b122" "lt" (fun s ↦ decide (vLen s (off (rLanes s) 208) < 6)) rText roundsGhosts,
    roundsP "b122" "ProverStateAt",
    roundsP "b122" "EAt" ] }

/-!
# C10.05:L0SixRounds

`DeploymentTargets.C10.L0SixRounds`. The six lane rounds, from block 108 to block 343.

The variables, and how each is read from the record:

- `_cuts : OpeningCuts`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `loc : RoundsLoc`: a ghost: read from the record where a premise names its words, else chosen.
- `lr : LaneRounds`: a ghost: read from the record where a premise names its words, else chosen.
- `terms : Terms`: a ghost: read from the record where a premise names its words, else chosen.
- `target : E`: a ghost: read from the record where a premise names its words, else chosen.
- `rsOut : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `stackPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `data : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `bufs : PsBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => st.pc = label! ".LWhirRecursiveProverWithPreparedBasis_343" ∧ (fun m m' => ∃ lr' claim rs sp' proof' σ', driveSS (level0Loop (laneDriver terms) 6 lr target []) sp proof = some ((lr', claim, rs), s
-/

def w3C1005Six : Row := Row.gid {
  id := "C10.05:L0SixRounds"
  thm := "DeploymentTargets.C10.L0SixRounds"
  draft := true
  work := ["C10.05"]
  stops := [atBlock "b108" 108]
  premises := [
    codeAt (symOf recCode) "b108",
    rtPrePremise "FragmentPre.RtPre" "b108" 2048,
    poolReadyPremise "FragmentPre.PoolReady" "b108",
    keyed (rspModAt "b108" "" 16 0) "FragmentPre.eq_hMod",
    keyed (dfAt "b108" "") "FragmentPre.df",
    roundsP "b108" "FragmentPre.CalleesPre",
    roundsP "b108" "FragmentPre.Regions",
    .notChecked "FragmentPre.FramePre" "needs loc.frame, a free ghost (the fragment's frame slots, which the statement does not name): FramePre (loc.frame m) (loc.regions bufs m) m",
    roundsP "b108" "FragmentPre.ScratchPre",
    roundsP "b108" "FragmentPre.SharedApart",
    roundsP "b108" "LaneRoundsAt.exists",
    roundsP "b108" "LaneRoundsAt.TermsAt",
    roundsP "b108" "LaneRoundsAt.VecEOf",
    roundsP "b108" "LaneRoundsAt.VecEOf#2",
    roundsP "b108" "LaneRoundsAt.VecEOf#3",
    roundsP "b108" "LaneRoundsAt.UsizeAt",
    roundsP "b108" "LaneRoundsAt.UsizeAt#2",
    roundsP "b108" "LaneRoundsAt.nTerms",
    roundsP "b108" "LaneRoundsAt.laneBlock",
    roundsP "b108" "rs",
    roundsP "b108" "ProverStateAt",
    roundsP "b108" "lanes",
    roundsP "b108" "toNat",
    .notChecked "eq_rsOut" "the ghost rsOut is the address rsp + 688: chosen",
    roundsP "b108" "rounds",
    atStop "b108" "lt" (fun s ↦ decide (0 < rTerms s)) rText roundsGhosts,
    roundsP "b108" "size",
    roundsP "b108" "eq_hMod",
    roundsP "b108" "le",
    roundsP "b108" "le#2",
    roundsP "b108" "size#2",
    roundsP "b108" "KsAt.NoWrap & KsAt.BytesAt" ] }

/-!
# C10.06

`DeploymentTargets.C10.DeeperFoldAndCommit`. `FoldOnlyAt` at `fold_lsb`'s entry (`c1`) and the deeper fold from block 343 (`level = 0`, `c2`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `level : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `current : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `next : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `w : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `claim : E`: a ghost: read from the record where a premise names its words, else chosen.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oldTree : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oldNodes : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `newBufs : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `oldHeight : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `oldCut : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `oldWord : Word`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `xs : List E`: a ghost: read from the record where a premise names its words, else chosen.
- `r : E`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- c2:Eventually (_root_.step1 exe) (fun st => (st.pc = cuts.nonterminalGrind.pc ∧ reg st.data rdi = ps ∧ ∃ p' w' rs claim' sp' proof' σ' spOut, driveSS (if level = 0 then ret (p, w, [], claim) else foldRounds p w claim current.fold) sp pro
-/

def w3C1006 : Row := Row.gid {
  id := "C10.06"
  thm := "DeploymentTargets.C10.DeeperFoldAndCommit"
  draft := true
  work := ["C10.06"]
  stops := [entryStop foldLsbCode,
    atBlock "b343" 343]
  premises := [
    codeAt (symOf recCode) "b343",
    codeAt (symOf foldLsbCode) "entry",
    rtPrePremise "c1:pre.RtPre.StackOk & c1:pre.RtPre.LiveApart & c1:pre.RtPre.forall & c1:pre.RtPre.GotSlots & c1:pre.RtPre.GotOffStack" "entry" 2048,
    .notChecked "c1:pre.RtPre.Inv" "a free predicate",
    keyed (dfAt "entry" "") "c1:pre.df"] ++ openingCallsK ++ [
    keyed (rspModAt "entry" "" 16 8) "c1:pre.eq_hMod",
    foldP "b343" "c1:pre.EsAt.NoWrap",
    foldP "b343" "c1:pre.EsAt.BytesAt",
    .notChecked "c1:pre.toNat" "the ghost xs.length is read from register rdx: it has no value to compare with",
    foldP "b343" "c1:pre.EAt",
    foldP "b343" "c1:pre.lt",
    foldP "b343" "c1:pre.eq_hMod#2",
    keyed (mappedAt "entry" "" "rdi" 24) "c1:pre.Mapped",
    foldP "b343" "c1:pre.Regions.forall",
    foldP "b343" "c1:pre.Regions.Pairwise",
    rtPrePremise "c2:RtPre.StackOk & c2:RtPre.LiveApart & c2:RtPre.forall & c2:RtPre.GotSlots & c2:RtPre.GotOffStack" "b343" 2048,
    .notChecked "c2:RtPre.Inv" "a free predicate",
    foldP "b343" "c2:StateBuffers",
    foldP "b343" "c2:CutTreeAt.VecAt",
    foldP "b343" "c2:CutTreeAt.DigestsAt",
    foldP "b343" "c2:CutTreeAt.UsizeAt",
    foldP "b343" "c2:CutTreeAt.UsizeAt#2",
    keyed (frameRangeAt "b343" "" 7824 8) "c2:toNat",
    .notChecked "c2:toNat#2" "the ghost level is read from register r9: it has no value to compare with",
    foldP "b343" "c2:VecEOf",
    foldP "b343" "c2:EsAt.NoWrap",
    foldP "b343" "c2:EsAt.BytesAt",
    foldP "b343" "c2:size",
    foldP "b343" "c2:size#2",
    foldP "b343" "c2:ite" ] }

/-!
# C10.06:later

`DeploymentTargets.C10.DeeperFoldAndCommit`. As C10.06 for `level > 0`: the deeper fold from block 339 (`c2`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `level : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `current : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `next : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `w : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `claim : E`: a ghost: read from the record where a premise names its words, else chosen.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oldTree : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oldNodes : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `newBufs : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `oldHeight : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `oldCut : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `oldWord : Word`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `xs : List E`: a ghost: read from the record where a premise names its words, else chosen.
- `r : E`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- c2:Eventually (_root_.step1 exe) (fun st => (st.pc = cuts.nonterminalGrind.pc ∧ reg st.data rdi = ps ∧ ∃ p' w' rs claim' sp' proof' σ' spOut, driveSS (if level = 0 then ret (p, w, [], claim) else foldRounds p w claim current.fold) sp pro
-/

def w3C1006Later : Row := Row.gid {
  id := "C10.06:later"
  thm := "DeploymentTargets.C10.DeeperFoldAndCommit"
  draft := true
  work := ["C10.06"]
  stops := [entryStop foldLsbCode,
    atBlock "b339" 339]
  premises := [
    codeAt (symOf recCode) "b339",
    codeAt (symOf foldLsbCode) "entry",
    rtPrePremise "c1:pre.RtPre.StackOk & c1:pre.RtPre.LiveApart & c1:pre.RtPre.forall & c1:pre.RtPre.GotSlots & c1:pre.RtPre.GotOffStack" "entry" 2048,
    .notChecked "c1:pre.RtPre.Inv" "a free predicate",
    keyed (dfAt "entry" "") "c1:pre.df"] ++ openingCallsK ++ [
    keyed (rspModAt "entry" "" 16 8) "c1:pre.eq_hMod",
    foldP "b339" "c1:pre.EsAt.NoWrap",
    foldP "b339" "c1:pre.EsAt.BytesAt",
    .notChecked "c1:pre.toNat" "the ghost xs.length is read from register rdx: it has no value to compare with",
    foldP "b339" "c1:pre.EAt",
    foldP "b339" "c1:pre.lt",
    foldP "b339" "c1:pre.eq_hMod#2",
    keyed (mappedAt "entry" "" "rdi" 24) "c1:pre.Mapped",
    foldP "b339" "c1:pre.Regions.forall",
    foldP "b339" "c1:pre.Regions.Pairwise",
    rtPrePremise "c2:RtPre.StackOk & c2:RtPre.LiveApart & c2:RtPre.forall & c2:RtPre.GotSlots & c2:RtPre.GotOffStack" "b339" 2048,
    .notChecked "c2:RtPre.Inv" "a free predicate",
    foldP "b339" "c2:StateBuffers",
    foldP "b339" "c2:CutTreeAt.VecAt",
    foldP "b339" "c2:CutTreeAt.DigestsAt",
    foldP "b339" "c2:CutTreeAt.UsizeAt",
    foldP "b339" "c2:CutTreeAt.UsizeAt#2",
    keyed (frameRangeAt "b339" "" 7824 8) "c2:toNat",
    .notChecked "c2:toNat#2" "the ghost level is read from register r9: it has no value to compare with",
    foldP "b339" "c2:VecEOf",
    foldP "b339" "c2:EsAt.NoWrap",
    foldP "b339" "c2:EsAt.BytesAt",
    foldP "b339" "c2:size",
    foldP "b339" "c2:size#2",
    foldP "b339" "c2:ite" ] }

/-!
# C10.07

`DeploymentTargets.C10.GrindAndQueryOrder`. The first query grind (`terminal = false`): the premises are on the state at the call of `grind` (the first call in `recursive_prover_with_prepared_basis`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `terminal : Bool`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `height : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `count : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => match grind keccakF1600 (transcriptState sp proof openings) queryGrindingBits with | none => (st.pc = if terminal = true then label! ".LWhirRecursiveProverWithPreparedBasis_1380" else label! ".LWh
-/

def w3C1007 : Row := Row.gid {
  id := "C10.07"
  thm := "DeploymentTargets.C10.GrindAndQueryOrder"
  draft := true
  work := ["C10.07"]
  stops := [atD "grind" recCode (callIdx recCode grindSym 0)]
  premises := [
    codeAt (symOf recCode) "grind",
    rtPrePremise "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack" "grind" 2048,
    .notChecked "RtPre.Inv" "a free predicate",
    grindP false "StateBuffers",
    .notChecked "reg" "the ghost ps is read from register rdi: it has no value to compare with",
    atStop "grind" "ite" (fun s ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 656) 8 && decide (2 ≤ frameWordAt s 656) && isPow2 (frameWordAt s 656) && decide (frameWordAt s 656 ≤ 2 ^ 63)) (fun s ↦ s!"word at rsp + 656 = {frameWordAt s 656}") "height := log2 of the word",
    grindP false "lt",
    grindP false "UsizeAt.lt",
    grindP false "UsizeAt.BytesAt",
    grindP false "lt#2",
    grindP false "le",
    grindP false "lt#3" ] }

/-!
# C10.07:terminal

`DeploymentTargets.C10.GrindAndQueryOrder`. The second query grind (`terminal = true`): the premises are on the state at the second call of `grind`.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `terminal : Bool`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `height : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `count : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => match grind keccakF1600 (transcriptState sp proof openings) queryGrindingBits with | none => (st.pc = if terminal = true then label! ".LWhirRecursiveProverWithPreparedBasis_1380" else label! ".LWh
-/

def w3C1007Terminal : Row := Row.gid {
  id := "C10.07:terminal"
  thm := "DeploymentTargets.C10.GrindAndQueryOrder"
  draft := true
  work := ["C10.07"]
  stops := [atD "grind" recCode (callIdx recCode grindSym 1)]
  premises := [
    codeAt (symOf recCode) "grind",
    rtPrePremise "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack" "grind" 2048,
    .notChecked "RtPre.Inv" "a free predicate",
    grindP true "StateBuffers",
    .notChecked "reg" "the ghost ps is read from register rdi: it has no value to compare with",
    atStop "grind" "ite" (fun s ↦ decide (2 ≤ regNat s "r13") && isPow2 (regNat s "r13") && decide (regNat s "r13" ≤ 2 ^ 63)) (fun s ↦ s!"r13 = {regNat s "r13"}") "height := log2 of r13",
    grindP true "lt",
    grindP true "UsizeAt.lt",
    grindP true "UsizeAt.BytesAt",
    grindP true "lt#2",
    grindP true "le",
    grindP true "lt#3" ] }

/-!
# C10.08

`DeploymentTargets.C10.AuthenticateL0`. The L0 authentication from the return of the first query-powers call (`cuts.queryPowers.next`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `qs : List ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `qsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun fetched => fetched.pc = cuts.l0Rows.next ∧ (∃ ptr, VecKAt fetched.data.dmem (off (rspOf m) 256) ptr (flatMap (stackTree a.μ a.ρ a.stack).word (fetchedPositions (cutOf (stackTree a.μ a.ρ a.stack) …
-/

def w3C1008 : Row := Row.gid {
  id := "C10.08"
  thm := "DeploymentTargets.C10.AuthenticateL0"
  draft := true
  work := ["C10.08"]
  stops := [atD "powers" recCode (callIdx recCode queryPowersSym 0 + 1)]
  premises := [
    codeAt (symOf recCode) "powers",
    rtPrePremise "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack" "powers" 2048,
    .notChecked "RtPre.Inv" "a free predicate",
    authP "StateBuffers",
    authP "toNat",
    atStop "powers" "Ne" (fun s ↦ mappedAtB s (reg64 s "rsp" + BitVec.ofNat 64 72) 8 && frameWordAt s 72 != 18446744073709551615) (fun s ↦ s!"rsp = {regNat s "rsp"}"),
    keyed (frameRangeAt "powers" "" 1864 8) "toNat#2",
    authP "ProverDataAt.CodewordAt",
    authP "ProverDataAt.NttAt",
    authP "ProverDataAt.CutTreeAt",
    authP "ProverDataAt.UsizeAt",
    authP "forall",
    authP "UsizesAt.NoWrap",
    authP "UsizesAt.forall",
    authP "forall#2",
    authP "forall#3" ] }

/-!
# C10.09

`DeploymentTargets.C10.AuthenticateDeeper`. The first call of `LigeroWitness::open` (`terminal = false`): the premises are on the state at the call.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `terminal : Bool`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `cols : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `rate : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `codeword : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `ntt : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `treePtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `b : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `qs : List ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `qsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `rowsOut : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun entered => entered.pc = addrOf cuts.ligeroBase ∧ (retOf entered.data = if terminal = true then cuts.terminalOpen.next else cuts.nonterminalOpen.next) ∧ Eventually (_root_.step1 exe) (fun fetched => fetched.pc 
-/

def w3C1009 : Row := Row.gid {
  id := "C10.09"
  thm := "DeploymentTargets.C10.AuthenticateDeeper"
  draft := true
  work := ["C10.09"]
  stops := [atD "open" recCode (callIdx recCode ligeroOpenSym 0)]
  premises := [
    codeAt (symOf recCode) "open",
    rtPrePremise "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack" "open" 2048,
    .notChecked "RtPre.Inv" "a free predicate",
    ligP "ExtBacking.lt",
    ligP "ExtBacking.CodewordAt",
    ligP "ExtBacking.NttAt",
    ligP "ExtBacking.CutTreeAt",
    .notChecked "reg" "the ghost rowsOut is read from register rdi: it has no value to compare with",
    .notChecked "reg#2" "the ghost codeword is read from register rsi: it has no value to compare with",
    .notChecked "reg#3" "the ghost qsPtr is read from register rdx: it has no value to compare with",
    .notChecked "toNat" "the ghost qs.length is read from register rcx: it has no value to compare with",
    .notChecked "eq_ntt" "the ghost is an address from another ghost: chosen",
    .notChecked "eq_treePtr" "the ghost is an address from another ghost: chosen",
    ligP "UsizeAt.lt",
    ligP "UsizeAt.BytesAt",
    ligP "UsizeAt#2.lt",
    ligP "UsizeAt#2.BytesAt",
    ligP "UsizesAt.NoWrap",
    ligP "UsizesAt.forall",
    ligP "forall",
    ligP "Mapped" ] }

/-!
# C10.09:terminal

`DeploymentTargets.C10.AuthenticateDeeper`. The second call of `LigeroWitness::open` (`terminal = true`).

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `terminal : Bool`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `cols : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `k : ℕ`: where the code is placed on the record's host (`placeOf`).
- `rate : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `codeword : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `ntt : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `treePtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `b : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `qs : List ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `qsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `rowsOut : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun entered => entered.pc = addrOf cuts.ligeroBase ∧ (retOf entered.data = if terminal = true then cuts.terminalOpen.next else cuts.nonterminalOpen.next) ∧ Eventually (_root_.step1 exe) (fun fetched => fetched.pc 
-/

def w3C1009Terminal : Row := Row.gid {
  id := "C10.09:terminal"
  thm := "DeploymentTargets.C10.AuthenticateDeeper"
  draft := true
  work := ["C10.09"]
  stops := [atD "open" recCode (callIdx recCode ligeroOpenSym 1)]
  premises := [
    codeAt (symOf recCode) "open",
    rtPrePremise "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack" "open" 2048,
    .notChecked "RtPre.Inv" "a free predicate",
    ligP "ExtBacking.lt",
    ligP "ExtBacking.CodewordAt",
    ligP "ExtBacking.NttAt",
    ligP "ExtBacking.CutTreeAt",
    .notChecked "reg" "the ghost rowsOut is read from register rdi: it has no value to compare with",
    .notChecked "reg#2" "the ghost codeword is read from register rsi: it has no value to compare with",
    .notChecked "reg#3" "the ghost qsPtr is read from register rdx: it has no value to compare with",
    .notChecked "toNat" "the ghost qs.length is read from register rcx: it has no value to compare with",
    .notChecked "eq_ntt" "the ghost is an address from another ghost: chosen",
    .notChecked "eq_treePtr" "the ghost is an address from another ghost: chosen",
    ligP "UsizeAt.lt",
    ligP "UsizeAt.BytesAt",
    ligP "UsizeAt#2.lt",
    ligP "UsizeAt#2.BytesAt",
    ligP "UsizesAt.NoWrap",
    ligP "UsizesAt.forall",
    ligP "forall",
    ligP "Mapped" ] }

/-!
# C10.10

`DeploymentTargets.C10.InduceAndRecurse`. The induction from block 712 to block 339.

The variables, and how each is read from the record:

- `_cuts : OpeningCuts`: a ghost: read from the record where a premise names its words, else chosen.
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `level : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `next : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `w : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `eq : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `rows : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `claim : E`: a ghost: read from the record where a premise names its words, else chosen.
- `ood : E`: a ghost: read from the record where a premise names its words, else chosen.
- `lam : E`: a ghost: read from the record where a premise names its words, else chosen.
- `rs : List E`: a ghost: read from the record where a premise names its words, else chosen.
- `qs : List ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `rowsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `qsPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `eqPtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `b : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `chunk : ℕ`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- c1:glue w claim [(eq, ood), (queryTableA p.size.log2 qs (powers lam qs.length), foldl (fun s x => match x with | (i, wt) => s + wt * foldRow (rows.extract (i * 2 ^ level.fold) ((i + 1) * 2 ^ level.fold)).toList rs) 0 ((range qs.le
- c2:Eventually (_root_.step1 exe) (fun st => st.pc = label! ".LWhirRecursiveProverWithPreparedBasis_339" ∧ (fun m m' => VecEOf m'.dmem (off (rspOf m) 496) p.toList ∧ EsAt m'.dmem (ofNat 64 (wordOf m'.dmem (off (rspOf m) 464) 8)) (zipWit …
-/

def w3C1010 : Row := Row.gid {
  id := "C10.10"
  thm := "DeploymentTargets.C10.InduceAndRecurse"
  draft := true
  work := ["C10.10"]
  stops := [atBlock "b712" 712]
  premises := [
    codeAt (symOf recCode) "b712",
    induceP "c1:lt",
    induceP "c1:size",
    induceP "c1:size#2",
    rtPrePremise "c2:RtPre.StackOk & c2:RtPre.LiveApart & c2:RtPre.forall & c2:RtPre.GotSlots & c2:RtPre.GotOffStack" "b712" 2048,
    .notChecked "c2:RtPre.Inv" "a free predicate",
    keyed (frameRangeAt "b712" "" 224 8) "c2:toNat",
    keyed (frameRangeAt "b712" "" 1864 8) "c2:toNat#2",
    induceP "c2:EsAt.NoWrap",
    induceP "c2:EsAt.BytesAt",
    induceP "c2:UsizesAt.NoWrap",
    induceP "c2:UsizesAt.forall",
    induceP "c2:VecEOf",
    induceP "c2:EsAt#2.NoWrap",
    induceP "c2:EsAt#2.BytesAt",
    induceP "c2:EsAt#3.NoWrap",
    induceP "c2:EsAt#3.BytesAt",
    induceP "c2:EAt",
    induceP "c2:size",
    induceP "c2:size#2",
    induceP "c2:size#3",
    induceP "c2:le",
    induceP "c2:size#4",
    induceP "c2:length",
    induceP "c2:length#2",
    induceP "c2:forall",
    induceP "c2:ExtBacking.lt",
    induceP "c2:ExtBacking.CodewordAt",
    induceP "c2:ExtBacking.NttAt",
    induceP "c2:ExtBacking.CutTreeAt" ] }

/-!
# C10.11

`DeploymentTargets.C10.TerminalBehavior`. The terminal level, from block 1292.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `terminal : Level`: a ghost: read from the record where a premise names its words, else chosen.
- `p : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `w : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `claim : E`: a ghost: read from the record where a premise names its words, else chosen.
- `ps : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `oracleMsg : Array E`: a ghost: read from the record where a premise names its words, else chosen.
- `codeword : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `ntt : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `treePtr : BitVec 64`: a ghost: read from the record where a premise names its words, else chosen.
- `bufs : DataBufs`: a ghost: read from the record where a premise names its words, else chosen.
- `sp : Sponge`: a ghost: read from the record where a premise names its words, else chosen.
- `proof : List UInt8`: a ghost: read from the record where a premise names its words, else chosen.
- `openings : List (List UInt8)`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => (st.pc = cuts.recursiveCall.next ∧ rspOf st.data = rspOf m + 7824#64 ∧ match grind keccakF1600 (addScalars keccakF1600 (transcriptState sp proof openings) p.toList) queryGrin …
-/

def w3C1011 : Row := Row.gid {
  id := "C10.11"
  thm := "DeploymentTargets.C10.TerminalBehavior"
  draft := true
  work := ["C10.11"]
  stops := [atBlock "b1292" 1292]
  premises := [
    codeAt (symOf recCode) "b1292",
    rtPrePremise "RtPre.StackOk & RtPre.LiveApart & RtPre.forall & RtPre.GotSlots & RtPre.GotOffStack" "b1292" 2048,
    .notChecked "RtPre.Inv" "a free predicate",
    termP "StateBuffers",
    keyed (frameRangeAt "b1292" "" 7816 8) "WordAt.Mapped",
    atHost "b1292" "WordAt.wordOf" (fun h s ↦ letI : Host := h
      match @placeOf h openCode with
      | some k => wordAtB s (reg64 s "rsp" + BitVec.ofNat 64 7816) 8 (Host.addrOf (k + callIdx openCode (symOf recCode) 0 + 1)).toBitVec.toNat
      | none => false) (fun _ s ↦ s!"rsp = {regNat s "rsp"}"),
    keyed (frameRangeAt "b1292" "" 7824 8) "toNat",
    .notChecked "eq_codeword" "the ghost codeword is the address rsp + 1680: chosen",
    .notChecked "eq_ntt" "the ghost is an address from another ghost: chosen",
    .notChecked "eq_treePtr" "the ghost is an address from another ghost: chosen",
    termP "VecEOf",
    termP "EsAt.NoWrap",
    termP "EsAt.BytesAt",
    termP "ExtBacking.lt",
    termP "ExtBacking.CodewordAt",
    termP "ExtBacking.NttAt",
    termP "ExtBacking.CutTreeAt",
    termP "le",
    termP "size",
    termP "size#2",
    termP "size#3",
    termP "lt" ] }

/-!
# C10.12

`DeploymentTargets.C10.OpeningReturn`. `open_batch_mixed_whir_stacked`'s entry (`OpenPre`) to its return.

The variables, and how each is read from the record:

- `cuts : OpeningCuts`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `rt : Runtime`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `S : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `σ : RtState`: `Stop.σ`, chosen from the stop's traced blocks.
- `threads : ℕ`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `pool : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `wp : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `tb : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `cell : BitVec 64`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `sc : Scratches`: the model's runtime, stack or pool: chosen (the pool's words are read where a check says).
- `a : OpenArgs`: a ghost: read from the record where a premise names its words, else chosen.
- `m : MachineData`: the state at the stop (the one that the checks read).

What the theorem claims besides (not premises; the states are not checked):

- Eventually (_root_.step1 exe) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ OpenPost rt S σ threads pool wp cell tb sc a m st.data ∧ (Accepts a.program (some a.script) a.sponge a.trees → match proveFrom keccakF1600 a.prog
-/

def w3C1012 : Row := Row.gid {
  id := "C10.12"
  thm := "DeploymentTargets.C10.OpeningReturn"
  draft := true
  work := ["C10.12"]
  stops := [entryStop openCode]
  premises := [
    codeAt (symOf openCode) "entry",
    rtPrePremise "OpenPre.RtPre" "entry" 2048,
    poolReadyPremise "OpenPre.PoolReady" "entry",
    keyed (rspModAt "entry" "" 16 8) "OpenPre.eq_hMod",
    keyed (dfAt "entry" "") "OpenPre.df",
    openP "OpenPre.CalleesPre",
    openP "OpenPre.VtablesAt",
    .notChecked "OpenPre.reg" "the ghost a.ps is read from register rdi: it has no value to compare with",
    openP "OpenPre.ProverStateAt",
    .notChecked "OpenPre.toNat" "the ghost a.μ is read from register rsi: it has no value to compare with",
    openP "OpenPre.ladder",
    .notChecked "OpenPre.reg#2" "the ghost a.stackVec is read from register rdx: it has no value to compare with",
    openP "OpenPre.VecKAt",
    openP "OpenPre.length",
    openP "OpenPre.le",
    openP "OpenPre.le#2",
    .notChecked "OpenPre.reg#3" "the ghost a.data is read from register rcx: it has no value to compare with",
    openP "OpenPre.ProverDataAt",
    .notChecked "OpenPre.reg#4" "the ghost a.config is read from register r8: it has no value to compare with",
    openP "OpenPre.WhirConfigAt",
    .notChecked "OpenPre.reg#5" "the ghost a.claims is read from register r9: it has no value to compare with",
    openP "OpenPre.stackArg",
    openP "OpenPre.StackClaimsAt",
    openP "OpenPre.forall",
    openP "OpenPre.stackArg#2",
    openP "OpenPre.RingOpenAt",
    openP "OpenPre.length#2",
    openP "OpenPre.le#3",
    openP "OpenPre.length#3",
    openP "OpenPre.stackLog",
    openP "OpenPre.stackLanes",
    keyed (frameRangeAt "entry" "" 8 16) "OpenPre.Mapped",
    openP "OpenPre.forall#2",
    openP "OpenPre.forall#3",
    openP "OpenPre.forall#4",
    openP "OpenPre.RegionsRo",
    openP "OpenPre.ScratchPre",
    openP "OpenPre.SharedApart",
    openP "OpenPre.TablesAt",
    openP "OpenPre.forall#5",
    openP "OpenPre.TlsIndexAt",
    openP "OpenPre.TlsIndexAt#2",
    openP "OpenPre.RodataSafe",
    openP "OpenPre.ScratchPre#2",
    openP "OpenPre.forall#6",
    openP "OpenPre.ClaimOnceVtableAt",
    openP "OpenPre.OnceErrnoSlot",
    openP "OpenPre.ScratchDtpoff",
    openP "OpenPre.CxaThreadAtexitLinked",
    openP "OpenPre.le#4",
    openDataPart] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
