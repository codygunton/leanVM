module

public import ProverX64V3Clmul.Runtime.RealRun.BuildState
public import ProverX64V3Clmul.Runtime.RealRun.Disp
public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaim
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import ProverX64V3Clmul.KeccakGkr.Prove.Facts

/-!
# `ProvePre` at the entry of `Witness::prove`

`proveCall R s rt v`: the call at the stop, all its ghosts read from the record:

- `σ`, `X`, `lines`: `Stop.σP`, `Stop.disp`, `Stop.scratches.lines`. `S + 2000`: the mapped stack below RSP; `Sc`: 2208 bytes.
- `w`: the witness at RSI, its extents' words those in memory; `committed`: the R8 words at RCX; `output`: the claim at R9; `sp`, `pf`, `os`, `h`: the `ProverState` at RDX (`psOf`).
- `Rd`: the bytes of `proveRd`: the objects at RSI and R9, the heap blocks that they point to, the committed column, the constants and the vtables.

`proveParts`: **`Entry (proveCall …)`** by the fields of `ProvePre`, but the runtime's invariant (`provePre_of`, `ProveAtOf.lean`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.X64
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.Mle.EqEval (spillWord)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverAsm.Statement.TranscriptTier (psSize)
open ProverAsm.Model.KeccakGkr.Witness (Extent WitnessM)
open LeanVM.Parameters

@[expose] public section

/-- The word `o` bytes after `a`. -/
def at8 (s : Stop) (a : BitVec 64) (o : Nat) : Nat := wordVal s (a + BitVec.ofNat 64 o) 8

/-- The `Vec` at `a`: its buffer and its length. -/
def bufAt (s : Stop) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (at8 s a 8)
def lenAt (s : Stop) (a : BitVec 64) : Nat := at8 s a 16

/-- A `Vec` of elements of `size` bytes at `a`, all its bytes in the regions `rd`. -/
def vecRB (s : Stop) (rd : List (BitVec 64 × Nat)) (size : Nat) (a : BitVec 64) : Bool :=
  let p := bufAt s a; let n := lenAt s a; let cap := at8 s a 0
  mappedAtB s a 24 && noWrapB a 24 && insideB a 24 rd && decide (n ≤ cap) && decide (cap < 2 ^ 63) && decide (p ≠ 0) && decide (p.toNat % 8 = 0) && noWrapB p (size * n) && mappedAtB s p (size * n) &&
    (n == 0 || insideB p (size * n) rd)

/-- A word at `a` in the regions `rd`. -/
def wordRB (s : Stop) (rd : List (BitVec 64 × Nat)) (a : BitVec 64) : Bool := mappedAtB s a 8 && insideB a 8 rd

/-! ## The witness -/

def extentOf (s : Stop) (a : BitVec 64) : Extent where
  first := at8 s a 24
  blocks := at8 s a 32
  words := fun i ↦ UInt64.ofNat (wordVal s (bufAt s a + BitVec.ofNat 64 (8 * i)) 8)

/-- The address of the extent `i`. -/
def extentPtr (s : Stop) (a : BitVec 64) (i : Nat) : BitVec 64 := bufAt s a + BitVec.ofNat 64 (40 * i)

def noPadB (s : Stop) (a : BitVec 64) : Bool := at8 s a 24 == ProverAsm.Statement.vecNoneTag

def gkrWitnessOf (s : Stop) (a : BitVec 64) : WitnessM where
  shape := ⟨at8 s a 64, at8 s a 72⟩
  extents := (List.range (lenAt s a)).map fun i ↦ extentOf s (extentPtr s a i)
  written := at8 s a 80
  padding := if noPadB s a then none else some (extentOf s (a + BitVec.ofNat 64 24))

/-- `ExtentAt`: the words' `Vec` has all words of the blocks. -/
def extentB (s : Stop) (rd : List (BitVec 64 × Nat)) (a : BitVec 64) : Bool :=
  vecRB s rd 8 a && decide (lenAt s a = blockWords * at8 s a 32) && wordRB s rd (a + BitVec.ofNat 64 24) && wordRB s rd (a + BitVec.ofNat 64 32)

def gkrWitnessB (s : Stop) (rd : List (BitVec 64 × Nat)) (a : BitVec 64) : Bool :=
  vecRB s rd 40 a && (List.range (lenAt s a)).all (fun i ↦ extentB s rd (extentPtr s a i)) &&
    (if noPadB s a then wordRB s rd (a + BitVec.ofNat 64 24) else extentB s rd (a + BitVec.ofNat 64 24)) &&
    wordRB s rd (a + BitVec.ofNat 64 64) && wordRB s rd (a + BitVec.ofNat 64 72) && wordRB s rd (a + BitVec.ofNat 64 80)

/-- The heap blocks of a `Vec`, as far as its elements go. -/
def vecBytes (s : Stop) (size : Nat) (a : BitVec 64) : List (BitVec 64 × Nat) := if lenAt s a = 0 then [] else [(bufAt s a, size * lenAt s a)]

/-! ## The output claim -/

def outputOf (s : Stop) (a : BitVec 64) : ProverAsm.Model.KeccakGkr.OutputClaim where
  «instance» := eqEsOf s (bufAt s a) (lenAt s a)
  weights := eqEsOf s (bufAt s (a + BitVec.ofNat 64 24)) (lenAt s (a + BitVec.ofNat 64 24))
  value := (f192Of s (a + BitVec.ofNat 64 72)).toE
  blockWeights := (eqEsOf s (bufAt s (a + BitVec.ofNat 64 48)) (lenAt s (a + BitVec.ofNat 64 48))).toArray

def outputB (s : Stop) (rd : List (BitVec 64 × Nat)) (a : BitVec 64) : Bool :=
  vecRB s rd 24 a && vecRB s rd 24 (a + BitVec.ofNat 64 24) && vecRB s rd 24 (a + BitVec.ofNat 64 48) && wordRB s rd (a + BitVec.ofNat 64 72) && wordRB s rd (a + BitVec.ofNat 64 80) &&
    wordRB s rd (a + BitVec.ofNat 64 88)

/-! ## The call -/

def proveSc : Nat := 2208

/-- `slot_weights` and its `eq_table` on `n` variables have room in `S` bytes. -/
def proveRoomB (n S : Nat) : Bool :=
  decide (ProverX64V3Clmul.KeccakGkr.SlotWeights.frameBytes + ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor n proveSc ≤ S)

section
variable [Kraken.Labels]

/-- The round constants. -/
def proveRc : BitVec 64 × Nat := (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)

/-- The constants and the vtables that are read bytes. -/
def proveConsts : List (BitVec 64 × Nat) :=
  [(addrOf oneConst, 16), (addrOf spill32, 32), (addrOf spill16, 16), (addrOf ProverX64V3Clmul.KeccakGkr.SlotWeights.tableLabel, 16), (addrOf redLabel, 16), (addrOf permLabel, 512)] ++
    ProverX64V3Clmul.KeccakGkr.FoldGroup.chunkCounts.map (fun N ↦ (addrOf (ProverX64V3Clmul.KeccakGkr.FoldGroup.maskLabel N), 1)) ++ [(addrOf foldsVt, 48), (addrOf sumsVt, 48), (addrOf vVt, 48)]

/-- **`Rd`**, as regions. -/
def proveRd (s : Stop) : List (BitVec 64 × Nat) :=
  let w := s.reg .rsi; let o := s.reg .r9
  [(w, 88), (o, 96), (s.reg .rcx, 8 * (s.reg .r8).toNat)] ++ vecBytes s 40 w ++ (List.range (lenAt s w)).flatMap (fun i ↦ vecBytes s 8 (extentPtr s w i)) ++
    (if noPadB s w then [] else vecBytes s 8 (w + BitVec.ofNat 64 24)) ++ vecBytes s 24 o ++ vecBytes s 24 (o + BitVec.ofNat 64 24) ++ vecBytes s 24 (o + BitVec.ofNat 64 48) ++ proveConsts

noncomputable def proveCall (R : Rec) (s : Stop) (rt : Runtime) (S : Nat) (v : PsView) : Call where
  rt := rt
  S := S
  σ := s.σP R
  X := s.disp R
  Sc := proveSc
  lines := s.scratches.lines
  Rd := ProverAsm.Statement.Commit.X64.InRegions (proveRd s)
  w := gkrWitnessOf s (s.reg .rsi)
  committed := (ksOf s (s.reg .rcx) (s.reg .r8).toNat).toArray
  output := outputOf s (s.reg .r9)
  sp := fsOf s (s.reg .rdx)
  pf := v.proof
  os := v.openings
  h := v.heap
  m0 := s.data

/-- `ConstAt`, without the clause on `Rd`, which `proveRd` gives (`inside`). -/
def constRB (s : Stop) (rd : List (BitVec 64 × Nat)) (l : Label) (n v : Nat) : Bool := wordAtB s (addrOf l) n v && noWrapB (addrOf l) n && insideB (addrOf l) n rd

def proveVtB (s : Stop) (rd : List (BitVec 64 × Nat)) (l tramp : Label) : Bool := vtableSlotB s l 40 tramp && noWrapB (addrOf l) 48 && insideB (addrOf l) 48 rd

/-- **The fields of `ProvePre`**, `S` the callees' stack. -/
def proveParts (R : Rec) (s : Stop) (S : Nat) (v : PsView) : Parts :=
  let n := S + proveFrame; let rd := proveRd s; let w := s.reg .rsi; let o := s.reg .r9; let out := (s.reg .rdi, 48); let ps := (s.reg .rdx, psSize); let bl := v.heap.blocks
  let nLog := at8 s w 64; let depth := at8 s w 72; let sh := dSh R s; let al := fun (l : Label) k ↦ decide ((addrOf l).toNat % k = 0)
  let slot := LeanVM.log2Ceil (25 * (24 / depth))
  [("rt", fun _ ↦ rtPreB R s n), ("big", fun _ ↦ decide (8 ≤ S)), ("df", fun _ ↦ dfB s), ("rsp16", fun _ ↦ decide ((s.reg .rsp).toNat % 16 = 8)), ("got", fun _ ↦ gotAtB s n [] gotSyms),
    ("shape", fun _ ↦ decide (9 ≤ nLog) && decide (0 < depth) && decide (depth ∣ 24)), ("inst", fun _ ↦ decide (lenAt s o = nLog)),
    ("bws", fun _ ↦ decide (lenAt s (o + BitVec.ofNat 64 48) = 64 * 2 ^ slot)), ("block", fun _ ↦ decide (nLog < 64) && decide ((s.reg .r8).toNat = 2 ^ (nLog + slot))),
    ("ps", fun _ ↦ psAtB R s ps.1 v), ("witness", fun _ ↦ gkrWitnessB s rd w),
    ("committed", fun _ ↦ decide (s.reg .rcx ≠ 0) && decide ((s.reg .rcx).toNat % 8 = 0) && ksMemB s (s.reg .rcx) (s.reg .r8).toNat && insideB (s.reg .rcx) (8 * (s.reg .r8).toNat) rd),
    ("output", fun _ ↦ outputB s rd o), ("objs", fun _ ↦ [(w, 88), (o, 96)].all fun q ↦ noWrapB q.1 q.2 && mappedAtB s q.1 q.2 && insideB q.1 q.2 rd),
    ("outMap", fun _ ↦ mappedAtB s out.1 48), ("psMap", fun _ ↦ mappedAtB s ps.1 psSize), ("gotApart", fun _ ↦ gotApartB out.1 48 && gotApartB ps.1 psSize), ("rc", fun _ ↦ rcAtB s),
    ("apart", fun _ ↦ disjointB ((s.reg .rsp - BitVec.ofNat 64 n, n + 8) :: out :: proveRc :: ps :: bl)), ("outOwn", fun _ ↦ [out, proveRc, ps].all (offOwnB R s)),
    ("rd", fun _ ↦ rd.all (offOwnB R s) && offStackB s n rd && regionsApartB rd (out :: ps :: bl)), ("rdMap", fun _ ↦ rd.all fun r ↦ mappedAtB s r.1 r.2),
    ("pool", fun _ ↦ decide (s.threadCount < 2) || poolAtB s), ("disp", fun _ ↦ dispAtB R s), ("stackX", fun _ ↦ stackDB R s n), ("there", fun _ ↦ thereB R s),
    ("objX", fun _ ↦ regionsApartB (out :: proveRc :: ps :: bl) sh), ("rdX", fun _ ↦ regionsApartB rd sh && regionsApartB rd runtimeGotRanges),
    ("one", fun _ ↦ constRB s rd oneConst 16 1), ("s32", fun _ ↦ constRB s rd spill32 32 spill32Word && al spill32 32), ("s16", fun _ ↦ constRB s rd spill16 16 spillWord && al spill16 16),
    ("table", fun _ ↦ constRB s rd ProverX64V3Clmul.KeccakGkr.SlotWeights.tableLabel 16 spillWord && al ProverX64V3Clmul.KeccakGkr.SlotWeights.tableLabel 16),
    ("eqStack", fun _ ↦ proveRoomB nLog S),
    ("nLog59", fun _ ↦ decide (nLog < 59)), ("t220", fun _ ↦ constRB s rd redLabel 16 spillWord && al redLabel 16), ("perm", fun _ ↦ constRB s rd permLabel 512 permValue),
    ("masks", fun _ ↦ ProverX64V3Clmul.KeccakGkr.FoldGroup.chunkCounts.all fun N ↦ constRB s rd (ProverX64V3Clmul.KeccakGkr.FoldGroup.maskLabel N) 1 15), ("vt", fun _ ↦ proveVtB s rd foldsVt foldsTramp),
    ("vtS", fun _ ↦ proveVtB s rd sumsVt sumsTramp), ("vtV", fun _ ↦ proveVtB s rd vVt vTramp)]

/-- What a failure of the clause names: the read regions that share a byte with the dispatch's memory. -/
def proveWhy (R : Rec) (s : Stop) (p : String) : String :=
  if p == "rdX" then ", ".intercalate ((proveRd s).filter (fun r ↦ !(regionsApartB [r] (dSh R s) && regionsApartB [r] runtimeGotRanges)) |>.map fun r ↦ s!"the {r.2} bytes from {r.1}, with " ++
    ", ".intercalate ((dSh R s ++ runtimeGotRanges).filter (fun t ↦ !regionsApartB [r] [t]) |>.map fun t ↦ s!"the {t.2} from {t.1}"))
  else s!"rsp {s.reg .rsp}, rdi {s.reg .rdi}, rsi {s.reg .rsi}, rdx {s.reg .rdx}, rcx {s.reg .rcx}, r8 {s.reg .r8}, r9 {s.reg .r9}"

end

def proveText (R : Rec) (s : Stop) [Kraken.Labels] : String :=
  let w := s.reg .rsi
  s!"S = {buildStack s - proveFrame}, Sc = {proveSc}; w: shape ({at8 s w 64}, {at8 s w 72}), {lenAt s w} extents of {(List.range (lenAt s w)).map fun i ↦ at8 s (extentPtr s w i) 32} blocks, written {at8 s w 80}, padding {!noPadB s w}; \
    committed: {(s.reg .r8).toNat} words; Rd: {(proveRd s).length} regions; {s.poolText R}"

/-- The fields that need each worker's record. -/
def proveNeedsRecords : List String := ["disp", "there", "stackX", "objX", "rdX"]

/-- **The field `p` of `ProvePre`** at the stop `id`. -/
def provePremise (key id p : String) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      let t := proveText c.rcd s
      if proveNeedsRecords.contains p && decide (2 ≤ s.threadCount) && !s.startedB then (.notChecked "a worker has not started: its record is not known", t)
      else match psOf s (s.reg .rdx) with
        | none => (.fails s!"no ProverState at {(s.reg .rdx).toNat}", t)
        | some v => (verdictOf (((proveParts c.rcd s (buildStack s - proveFrame) v).lookup p).any (· ())) (proveWhy c.rcd s p), t) }

/-- **`rdX` with the constants only apart from what the dispatch writes**: `spill32` and the trampoline's constant are one object in the linked prover. All other read regions as in `rdX`. -/
def proveRdXRoPremise (key id : String) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      let one := (addrOf ProverX64V3Clmul.Mle.FillDbl.spill32, 32)
      if decide (2 ≤ s.threadCount) && !s.startedB then (.notChecked "a worker has not started: its record is not known", "")
      else (verdictOf (regionsApartB ((proveRd s).filter (· != one)) (dSh c.rcd s) && regionsApartB (proveRd s) runtimeGotRanges && regionsApartB [one] (dW c.rcd s)) (proveWhy c.rcd s "rdX"), proveText c.rcd s) }

end

end ProverX64V3Clmul.Runtime.RealRun
