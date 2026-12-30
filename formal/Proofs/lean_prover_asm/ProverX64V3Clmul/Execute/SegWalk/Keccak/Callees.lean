module

public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Plan
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNextSpec
public import ProverX64V3Clmul.Shim.Callees.PushGrow
public import ProverAsm.Runtime.X64.GrowOneCopies

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): its callees

`SegKeccakCallees`: the contracts of the functions the handler calls, on the run `ρ`, with `S` bytes of stack. Each has the precondition and the
postcondition of the sequential contract that the table names; beside the precondition it takes the bytes that the callee may use:

| callee | contract | the sequential one |
|---|---|---|
| `ExecError::new` | `ExecErrorNewE` (`RunIn.lean`) | `ExecErrorNewSpec` |
| `over`, `spread` | `OverE`, `SpreadE` (`RunCallees.lean`) | `OverSpec`, `SpreadSpec` |
| `grow_one` of `(u8, u32)`, `Fixup`, `Event`, `Lanes` | `GrowOneE` (`RunCallees.lean`) | `GrowOneSpecFor` |
| `malloc`, `free` | `RunCfg.Ok` | `MallocSpec`, `FreeSpec` |
| `keccak_input` | `KeccakInputE` | `KeccakInputSpec` |
| `walk::<Mem>::{closure#20}` | `KeccakFaultE` | `KeccakFaultSpec` |
| `place_value` | `PlaceValueE` | `PlaceValueSpec` |
| `GenericShunt<…{closure#22}…>::next` | `ShuntNextE` | `ShuntNextSpec`, with the hole left alone |
| `Vec<Vec<Krow>>::push_mut` | `KrowPushMutE` | `KrowPushMutSpec` |

`Vec<Vec<Krow>>::push_mut` grows the chunks' `Vec` itself: `KECCAK`'s row calls no `grow_one<Vec<Drow>>` directly.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement (TablesAt)
open ProverAsm.Statement.RawVec (eventGrowOneSym)
open ProverAsm.Runtime.X64.GrowOneCopies (fixupGrowOneSym)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Shim.Callees.PushGrow (krowPushMutSym PushPre PushPost)
open ProverAsm.Model.Execute (keccakInputOf keccakFill placeValue placeFillsOf)
open LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **What `keccak_input` takes**: its stack, the result, the reads' limbs. -/
structure InputIn [Kraken.Labels] (ρ : RunCfg) (S : Nat) (m : MachineData) : Prop where
  stk : ρ.OnStk S m
  out : Owns ρ (InRange (reg m .rdi) inputBytes)
  reads : Reads ρ (InRange (reg m .rdx) (16 * 17))

/-- **`keccak_input`'s contract under the run `ρ`** (`KeccakInputSpec`). -/
def KeccakInputE [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (fl : KeccakFlags) (reads : List (K × K)), ρ.SpecStop (Kraken.label! keccakInputLabel)
    (fun m ↦ (RtPre rt S σ m ∧ m.df = false ∧ OutOk σ m S (reg m .rdi) inputBytes ∧
      FlagsArg (reg m .rsi) fl ∧ reads.length = 17 ∧ OutOk σ m S (reg m .rdx) (16 * 17) ∧
      LimbsAt m.dmem (reg m .rdx) reads ∧
      Apart (reg m .rdx) (16 * 17) (reg m .rdi) inputBytes) ∧ InputIn ρ S m)
    (fun m m' ↦ m'.df = false ∧ RtPost rt S σ σ (InRange (reg m .rdi) inputBytes) m m' ∧
      HoleKept m m' ∧ match keccakInputOf fl reads with
      | some lanes => WordAt m'.dmem (reg m .rdi) 8 0 ∧
          (∀ l (hl : l < 25), WordAt m'.dmem (reg m .rdi + BitVec.ofNat 64 (8 + 8 * l)) 8
            (lanes[l]'hl).toNat) ∧
          WordAt m'.dmem (reg m .rdi + 208#64) 8 (keccakFill fl reads).lane.toNat
      | none => WordAt m'.dmem (reg m .rdi) 8 1 ∧
          ∃ c < 17, WordAt m'.dmem (reg m .rdi + 8#64) 8 c)

/-- **What `{closure#20}` takes**: its stack, the error, the cell that failed, the program's sites, `ExecError::new`'s strings. -/
structure FaultIn [Kraken.Labels] (ρ : RunCfg) (σ : RtState) (S : Nat) (m : MachineData) : Prop where
  stk : ρ.OnStk S m
  out : Owns ρ (InRange (reg m .rdi) errBytes)
  cell : Reads ρ (InRange (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4)
  sites : Reads ρ (sitesFoot m.dmem (reg m .rsi))
  consts : Reads ρ (InRegions errConstRegions)
  /-- No byte that the allocator may hand out is frozen. -/
  thaw : Thaw ρ σ S m fun _ ↦ False
  /-- The names in the sites are short, if the run needs it. -/
  short : Short ρ (sitesFoot m.dmem (reg m .rsi))

/-- **`{closure#20}`'s contract under the run `ρ`** (`KeccakFaultSpec`). -/
def KeccakFaultE [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (cell : Nat), ρ.SpecStop (Kraken.label! keccakFaultLabel)
    (fun m ↦ (RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      OutOk σ m S (reg m .rdi) errBytes ∧ (reg m .r8).toNat ≤ 16 ∧
      WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4 cell ∧
      NoWrap (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4 ∧
      Apart (reg m .rcx + BitVec.ofNat 64 (4 * (reg m .r8).toNat)) 4
        (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
      SitesOffStack m S (reg m .rsi) ∧ SitesOff σ m S (reg m .rsi) ∧ ErrConstsAt σ m S) ∧ FaultIn ρ σ S m)
    (fun m m' ↦ m'.df = false ∧ ∃ σ' eb f, RtPost rt S σ σ' (InRange (reg m .rdi) errBytes) m m' ∧
      NotOwned σ' [(reg m .rdi, errBytes)] ∧ NewErrAt m'.dmem (reg m .rdi) f (u32Arg m .rdx) eb ∧
      (∀ i < 8, f i = keccakFaultBytes cell i) ∧ LiveSwap σ σ' [] eb ∧ HandedAll S σ σ' m m' eb ∧
      HoleKept m m')

/-- **What `place_value` takes**: its stack, the result, the lanes and its pools; the prior words are `n` in a live block. -/
structure PlaceIn [Kraken.Labels] (ρ : RunCfg) (σ : RtState) (S n : Nat) (m : MachineData) : Prop where
  stk : ρ.OnStk S m
  out : Owns ρ (InRange (reg m .rdi) placedBytes)
  prior : (reg m .rsi, 16 * n) ∈ σ.live
  reads : ∀ r ∈ placeValueReads (reg m .rcx), Reads ρ (InRange r.1 r.2)
  /-- No byte that the allocator may hand out is frozen. -/
  thaw : Thaw ρ σ S m (InRange (reg m .rdi) placedBytes)

/-- **`place_value`'s contract under the run `ρ`** (`PlaceValueSpec`). -/
def PlaceValueE [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (prior : List (K × K)) (lanes : KeccakState) (c : Fin 8), ρ.SpecStop (Kraken.label! placeValueLabel)
    (fun m ↦ (RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
      OutOk σ m S (reg m .rdi) placedBytes ∧
      (reg m .rdx).toNat = prior.length ∧ LimbsAt m.dmem (reg m .rsi) prior ∧
      (∀ l (hl : l < 25), WordAt m.dmem (reg m .rcx + BitVec.ofNat 64 (8 * l)) 8 (lanes[l]'hl).toNat) ∧
      (reg m .r8).toNat = 2 * c.val ∧ prior.length = (2 * c.val + 35) / 16 ∧
      ReadOk σ m S (reg m .rdi) (reg m .rsi, 16 * prior.length) ∧
      (∀ r ∈ placeValueReads (reg m .rcx), ReadOk σ m S (reg m .rdi) r ∧
        Apart (reg m .rdi) placedBytes r.1 r.2) ∧
      TablesAt m S placeValueTables) ∧ PlaceIn ρ σ S prior.length m)
    (fun m m' ↦ m'.df = false ∧ ∃ (σ' : RtState) (hv : VecHdr), let ws := placeValue prior lanes c
      RtPost rt S σ σ' (InRange (reg m .rdi) placedBytes) m m' ∧
      NotOwned σ' [(reg m .rdi, placedBytes)] ∧ VecHdrAt m'.dmem (reg m .rdi) hv ws.length ∧
      LimbsAt m'.dmem hv.ptr ws ∧
      (∀ i (hi : i < 4), WordAt m'.dmem (reg m .rdi + BitVec.ofNat 64 (24 + 8 * i)) 8
        (placeFillsOf prior (2 * c.val))[i].toNat) ∧
      LiveSwap σ σ' [] (hv.block 16) ∧ HandedAll S σ σ' m m' (hv.block 16) ∧ HoleKept m m')

/-- **What `next` takes**: its stack, the iterator's 32 bytes, the residual, the program's pointer and the pc at `env`, `base`
at `bp`, the program's sites, `ExecError::new`'s strings. -/
structure ShuntIn [Kraken.Labels] (ρ : RunCfg) (σ : RtState) (S : Nat) (env bp res prog : BitVec 64) (m : MachineData) : Prop where
  stk : ρ.OnStk S m
  iter : Owns ρ (InRange (reg m .rdi) 32)
  resOwn : Owns ρ (InRange res errBytes)
  env : Reads ρ (InRange env 12)
  bp : Reads ρ (InRange bp 4)
  sites : Reads ρ (sitesFoot m.dmem prog)
  consts : Reads ρ (InRegions errConstRegions)
  /-- No byte that the allocator may hand out is frozen. -/
  thaw : Thaw ρ σ S m fun p ↦ InRange (reg m .rdi + 16#64) 4 p ∨ InRange res errBytes p

/-- **`next`'s contract under the run `ρ`** (`ShuntNextSpec`), the hole left alone; the names in the sites are short, if the run needs it. -/
def ShuntNextE [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (env bp res prog : BitVec 64) (pc base j n : Nat), ρ.SpecStop (Kraken.label! WalkMem.Callee.shuntNextLabel)
    (fun m ↦ WalkMem.Callee.ShuntNextPre rt S σ env bp res prog pc base j n m ∧ ShuntIn ρ σ S env bp res prog m ∧ Short ρ (sitesFoot m.dmem prog))
    (fun m m' ↦ WalkMem.Callee.ShuntNextPost rt S σ res pc base j n m m' ∧ HoleKept m m')

/-- **What `push_mut` on the `Vec` `h` of elements of `size` bytes takes** beside its block, which is live: its stack, the `Vec`, the element. `len`: its length. -/
structure PushIn [Kraken.Labels] (ρ : RunCfg) (σ : RtState) (S size : Nat) (h : VecHdr) (len : Nat) (m : MachineData) : Prop where
  stk : ρ.OnStk S m
  hdr : Owns ρ (InRange (reg m .rdi) 24)
  elem : Reads ρ (InRange (reg m .rsi) size)
  /-- No byte that the call may write is frozen. -/
  thaw : Thaw ρ σ S m fun q ↦ InRange (reg m .rdi) 24 q ∨ InRegions (h.block size) q
  /-- The new layout of a full `Vec` is valid, if the run needs it. -/
  fit : AnyStop ρ ∨ (len = h.cap.toNat → ProverX64V3Clmul.Runtime.GrowFits size h)

/-- **`Vec<Vec<Krow>>::push_mut`'s contract under the run `ρ`** (`KrowPushMutSpec`). -/
def KrowPushMutE [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h len e, ρ.SpecStop (Kraken.label! krowPushMutSym) (fun m ↦ PushPre 24 rt S σ h len e m ∧ PushIn ρ σ S 24 h len m) (PushPost 24 8 rt S σ h len e)

/-- **The `KECCAK` handler's callees' contracts** on the run `ρ`, with `S` bytes of stack below a call from the loop. -/
structure SegKeccakCallees [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop where
  errNew : ExecErrorNewE ρ rt S
  over : OverE ρ rt S
  spread : SpreadE ρ rt S
  pend : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 rt S
  fixup : GrowOneE ρ fixupGrowOneSym 12 4 rt S
  event : GrowOneE ρ eventGrowOneSym 32 8 rt S
  lanesGrowOne : GrowOneE ρ lanesGrowOneSym 200 8 rt S
  /-- `malloc`'s and `free`'s stack (`RunCfg.Ok.malloc`, `RunCfg.Ok.free`). -/
  budget : rt.budget ≤ S
  keccakInput : KeccakInputE ρ rt S
  keccakFault : KeccakFaultE ρ rt S
  placeValue : PlaceValueE ρ rt S
  shuntNext : ShuntNextE ρ rt S
  krowPushMut : KrowPushMutE ρ rt S

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak
