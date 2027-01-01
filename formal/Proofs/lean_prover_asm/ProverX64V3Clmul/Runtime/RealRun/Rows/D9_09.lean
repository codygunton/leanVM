module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverX64V3Clmul.Runtime.RealRun.ProveAt
public import ProverX64V3Clmul.Runtime.RealRun.BitFoldAt
public import ProverX64V3Clmul.Runtime.RealRun.SlotWeightsAt
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public import Bridge.ProverX64V3Clmul.Code.Field.BitFoldNew
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenSlotWeights
public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Spec
public import ProverX64V3Clmul.BitFold.Spec

/-!
# C9.09d on a record: the weight scan, `BitFold::new` and `slot_weights`

`ProverFv.Draft.C9.WeightScanAndBitTables` (draft `C9Kernels.lean`, text only): three statements.

- `c1`: `Witness::prove` at its entry (`c.m0`, the stop `entry`): the scan's precondition `Entry c`, by `provePremise` (lemma `provePre_of`), the call record `c` read from the memory there (`proveCall`).
  The cut at directive 267 (`At2 … c267`, the stop `cut267`) is OPEN: it needs the frame's words there as the ghosts `g`, and the model's values (`P267`).
- `c2`: `BitFold::new` at its entry (`b2`): `NewPre`, by `bitFoldPremise` (lemma `bitFoldPre_of`); `ws` is the words at RSI.
- `c3`: `slot_weights` at its entry (`b3`): `SwPre`, by `swPremise` (lemma `swPre_of`); the shape's `nLog` and `depth` are RSI and RDX, `first` and `count` R8 and R9, the claim is read at RCX, `X` and `lines` are
  the record's dispatch, `D` its written bytes.

**`Entry.rdX` and `SwPre.s32A` FAIL on each trace**: they ask that `spill32` (`.LCPI758_0`) is none of the dispatch's shared bytes, but the linker merges it with the trampoline's constant (`fillConst`, `.LCPI759_0`), which is one of them. With
`AreaRo`, as `EqTabPre` and `FillTabPre` ask it, they hold (the two lines `+`).

What the theorem claims besides (not premises; no run decides it): the scan reaches the cut at 702 or a stop; `BitFold::new` and `slot_weights` return with their posts.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.SlotWeights ProverX64V3Clmul.BitFold

@[expose] public section

def rowD9_09 : Row where
  id := "C9.09d"
  thm := "ProverFv.Draft.C9.WeightScanAndBitTables"
  work := ["C9.09d"]
  stops := [
    entryStop ProverX64V3Clmul.KeccakGkr.WitnessProve.code,
    afterD "cut267" ProverX64V3Clmul.KeccakGkr.WitnessProve.code 267 "entry",
    { id := "b2", sym := some (symOf ProverX64V3Clmul.Field.BitFoldNew.code), directive := some 0 },
    { id := "b3", sym := some (symOf ProverX64V3Clmul.KeccakGkr.OpenSlotWeights.code), directive := some 0 }]
  premises := [
    placedP "c1:Placed" ProverX64V3Clmul.KeccakGkr.WitnessProve.code,
    placedP "c2:Placed" ProverX64V3Clmul.Field.BitFoldNew.code,
    placedP "c3:Placed" ProverX64V3Clmul.KeccakGkr.OpenSlotWeights.code,
    provePremise "c1:Entry.rt" "entry" "rt",
    provePremise "c1:Entry.big" "entry" "big",
    provePremise "c1:Entry.df" "entry" "df",
    provePremise "c1:Entry.rsp16" "entry" "rsp16",
    provePremise "c1:Entry.got" "entry" "got",
    provePremise "c1:Entry.shape" "entry" "shape",
    provePremise "c1:Entry.inst" "entry" "inst",
    provePremise "c1:Entry.bws" "entry" "bws",
    provePremise "c1:Entry.block" "entry" "block",
    provePremise "c1:Entry.ps" "entry" "ps",
    provePremise "c1:Entry.witness" "entry" "witness",
    provePremise "c1:Entry.committed" "entry" "committed",
    provePremise "c1:Entry.output" "entry" "output",
    provePremise "c1:Entry.objs" "entry" "objs",
    provePremise "c1:Entry.outMap" "entry" "outMap",
    provePremise "c1:Entry.psMap" "entry" "psMap",
    provePremise "c1:Entry.gotApart" "entry" "gotApart",
    provePremise "c1:Entry.rc" "entry" "rc",
    provePremise "c1:Entry.apart" "entry" "apart",
    provePremise "c1:Entry.outOwn" "entry" "outOwn",
    provePremise "c1:Entry.rd" "entry" "rd",
    provePremise "c1:Entry.rdMap" "entry" "rdMap",
    provePremise "c1:Entry.pool" "entry" "pool",
    provePremise "c1:Entry.disp" "entry" "disp",
    provePremise "c1:Entry.stackX" "entry" "stackX",
    provePremise "c1:Entry.there" "entry" "there",
    provePremise "c1:Entry.objX" "entry" "objX",
    provePremise "c1:Entry.rdX" "entry" "rdX",
    provePremise "c1:Entry.one" "entry" "one",
    provePremise "c1:Entry.s32" "entry" "s32",
    provePremise "c1:Entry.s16" "entry" "s16",
    provePremise "c1:Entry.table" "entry" "table",
    provePremise "c1:Entry.eqStack" "entry" "eqStack",
    onStop "entry" "c1:Entry.hSc" [] fun _ ↦ true,
    provePremise "c1:Entry.nLog59" "entry" "nLog59",
    provePremise "c1:Entry.t220" "entry" "t220",
    provePremise "c1:Entry.perm" "entry" "perm",
    provePremise "c1:Entry.masks" "entry" "masks",
    provePremise "c1:Entry.vt" "entry" "vt",
    provePremise "c1:Entry.vtS" "entry" "vtS",
    provePremise "c1:Entry.vtV" "entry" "vtV",
    contract "c1:ScanH.MallocSpec",
    contract "c1:ScanH.ReallocSpec",
    contract "c1:ScanH.GrowOneSpecFor",
    .notChecked "c1:At2.pc" "OPEN: the cut at 267: its ghosts (g) are words of the frame there; no checker of `At2` yet",
    .notChecked "c1:At2.fixed" "OPEN: the cut at 267: its ghosts (g) are words of the frame there; no checker of `At2` yet",
    .notChecked "c1:At2.wf" "OPEN: the cut at 267: its ghosts (g) are words of the frame there; no checker of `At2` yet",
    .notChecked "c1:At2.m" "OPEN: the cut at 267: its ghosts (g) are words of the frame there; no checker of `At2` yet",
    .notChecked "c1:At2.kept" "OPEN: the cut at 267: its ghosts (g) are words of the frame there; no checker of `At2` yet",
    .notChecked "c1:At2.frame" "OPEN: the cut at 267: its ghosts (g) are words of the frame there; no checker of `At2` yet",
    .notChecked "c1:At2.outer" "OPEN: the cut at 267: its ghosts (g) are words of the frame there; no checker of `At2` yet",
    .notChecked "c1:At2.born" "OPEN: the cut at 267: its ghosts (g) are words of the frame there; no checker of `At2` yet",
    .notChecked "c1:At2.p" "OPEN: the cut at 267: its ghosts (g) are words of the frame there; no checker of `At2` yet",
    contract "c2:MallocSpec",
    contract "c2:MemsetSpec",
    contract "c2:MemcpySpec",
    bitFoldPremise "c2:pre.NewPre.RtPre" "b2" "RtPre",
    bitFoldPremise "c2:pre.NewPre.df" "b2" "df",
    bitFoldPremise "c2:pre.NewPre.eq_hMod" "b2" "eq_hMod",
    onStop "b2" "c2:pre.NewPre.toNat" [] fun _ ↦ true,
    bitFoldPremise "c2:pre.NewPre.BytesAt" "b2" "BytesAt",
    bitFoldPremise "c2:pre.NewPre.OffStack" "b2" "OffStack",
    bitFoldPremise "c2:pre.NewPre.Mapped" "b2" "Mapped",
    bitFoldPremise "c2:pre.NewPre.OffStack#2" "b2" "OffStack#2",
    bitFoldPremise "c2:pre.NewPre.GotApart" "b2" "GotApart",
    bitFoldPremise "c2:pre.NewPre.Apart" "b2" "Apart",
    contract "c3:EqTableSpec",
    contract "c3:MallocSpec",
    contract "c3:FreeSpec",
    { name := "c3:pc", stops := ["b3"], check := fun c ↦ c.at "b3" fun s ↦ c.onHost fun _ ↦
        match placeOf ProverX64V3Clmul.KeccakGkr.OpenSlotWeights.code with
        | none => (.fails "not placed", "")
        | some k => (verdictOf (pcB s k) s!"pc {s.pc}", s!"k = {k}") },
    swPremise "c3:SwPre.rt" "b3" "rt",
    swPremise "c3:SwPre.df" "b3" "df",
    swPremise "c3:SwPre.rsp16" "b3" "rsp16",
    onStop "b3" "c3:SwPre.nLog" [] fun _ ↦ true,
    onStop "b3" "c3:SwPre.depth" [] fun _ ↦ true,
    swPremise "c3:SwPre.depth0" "b3" "depth0",
    onStop "b3" "c3:SwPre.depthLt" [] fun _ ↦ true,
    onStop "b3" "c3:SwPre.nLogLt" [] fun _ ↦ true,
    swPremise "c3:SwPre.eqLen" "b3" "eqLen",
    onStop "b3" "c3:SwPre.firstR" [] fun _ ↦ true,
    onStop "b3" "c3:SwPre.countR" [] fun _ ↦ true,
    swPremise "c3:SwPre.small" "b3" "small",
    swPremise "c3:SwPre.claim" "b3" "claim",
    swPremise "c3:SwPre.claimA" "b3" "claimA",
    swPremise "c3:SwPre.pointA" "b3" "pointA",
    swPremise "c3:SwPre.weightsA" "b3" "weightsA",
    swPremise "c3:SwPre.out" "b3" "out",
    swPremise "c3:SwPre.outS" "b3" "outS",
    swPremise "c3:SwPre.table" "b3" "table",
    swPremise "c3:SwPre.table16" "b3" "table16",
    swPremise "c3:SwPre.tableA" "b3" "tableA",
    swPremise "c3:SwPre.apart" "b3" "apart",
    swPremise "c3:SwPre.dNotStack" "b3" "dNotStack",
    swPremise "c3:SwPre.dNotGot" "b3" "dNotGot",
    swPremise "c3:SwPre.eqStack" "b3" "eqStack",
    onStop "b3" "c3:SwPre.hSc" [] fun _ ↦ true,
    swPremise "c3:SwPre.pointS" "b3" "pointS",
    swPremise "c3:SwPre.one" "b3" "one",
    swPremise "c3:SwPre.oneA" "b3" "oneA",
    swPremise "c3:SwPre.s32" "b3" "s32",
    swPremise "c3:SwPre.s32Al" "b3" "s32Al",
    swPremise "c3:SwPre.s32A" "b3" "s32A",
    swPremise "c3:SwPre.s16" "b3" "s16",
    swPremise "c3:SwPre.s16Al" "b3" "s16Al",
    swPremise "c3:SwPre.s16A" "b3" "s16A",
    swPremise "c3:SwPre.disp" "b3" "disp",
    swPremise "c3:SwPre.stackX" "b3" "stackX",
    swPremise "c3:SwPre.there" "b3" "there",
    onStop "b3" "c3:SwPre.dW" [] fun _ ↦ true,
    proveRdXRoPremise "+ c1:Entry.rdX, spill32 only apart from X.W" "entry",
    swS32RoPremise "+ c3:SwPre.s32A as AreaRo" "b3"
    ]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
