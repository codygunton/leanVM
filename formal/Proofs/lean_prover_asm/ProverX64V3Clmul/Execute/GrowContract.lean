module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Shim.Spec
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
public import ProverAsm.Runtime.X64.CallRule

/-!
# `Mem::grow`'s contract (x86-64)

`<cpu::execute::Mem>::grow(&mut self, idx)`, ingested as `ProverX64V3Clmul.Execute.MemGrow`: the cold path of
`Machine::ensure`. It sets `used` to `idx + 1`, then pushes zeroed pages (`calloc(2^21, 1)`, a `Box<[Cell; 65536]>`)
until the page table covers cell `idx`; the table grows by `RawVec::grow_one`. The `Mem` at RDI: the page table's `Vec`
at `0` (capacity, pointer, length) and `used` at `736`; `idx` is RSI.

- `GrowPre`, `GrowPost`, `GrowSpec`: the contract, proved in `Execute/GrowOneCore.lean` at every runtime.
- `GrowHoleSpec`: the contract with the hole left alone, proved in `Execute/GrowHole.lean`.
-/

namespace ProverX64V3Clmul.Execute.Grow

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.MemGrow

@[expose] public section

/-- The frame: five pushes and the return slot of the calls. -/
def growFrame : Nat := 48

/-- A page's bytes: `PAGE` cells of 32 bytes. -/
def pageBytes : Nat := 2097152

/-- `RawVec<Box<[Cell; PAGE]>>::grow_one`. -/
def cellGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_5boxed3BoxANtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4Cellj10000_EE8grow_oneB1b_"

/-- The pages `grow` leaves: the page table's length, or one past `idx`'s page if that is more. -/
def pagesTo (len idx : Nat) : Nat := if len ≤ idx / 65536 then idx / 65536 + 1 else len

/-- The `Mem`'s bytes the function reads or writes: the page table's header and `used`, inside its
first 744 bytes. -/
abbrev memBytes : Nat := 744

/-- **`Mem::grow`'s precondition**, the runtime at `σ`, the page table's `RawVecInner` `h` and
length `len`: the runtime's precondition with `S` bytes of stack for the callees below the frame;
the direction flag clear; the `Mem`'s first 744 bytes data memory, apart from the stack, the
runtime's memory, its GOT slots and the nonempty live blocks; the page table (`RawVecAt`, its length at most
its capacity, its block live and apart from the stack); `idx` below `2^63`. -/
structure GrowPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (len : Nat)
    (m : MachineData) : Prop where
  rt : RtPre rt (S + growFrame) σ m
  df : CallRule m
  mem : Mapped m.dmem (reg m .rdi) memBytes
  memNoWrap : NoWrap (reg m .rdi) memBytes
  memStack : Apart (reg m .rdi) memBytes (rspOf m - BitVec.ofNat 64 (S + growFrame))
    (S + growFrame + 8)
  memOwn : NotOwned σ [(reg m .rdi, memBytes)]
  memGot : GotApart (reg m .rdi) memBytes
  memLive : ∀ b ∈ σ.live, 0 < b.2 → Apart b.1 b.2 (reg m .rdi) memBytes
  hdr : RawVecAt m.dmem (reg m .rdi) h
  lenW : WordAt m.dmem (reg m .rdi + 16#64) 8 len
  le : len ≤ h.cap.toNat
  cap : 8 * h.cap.toNat < 2 ^ 63
  live : BlocksLive σ m.dmem (h.block 8)
  blockStack : ∀ b ∈ h.block 8, Apart b.1 b.2 (rspOf m - BitVec.ofNat 64 (S + growFrame))
    (S + growFrame + 8)
  idx : (reg m .rsi).toNat < 2 ^ 63

/-- **`Mem::grow`'s postcondition**: the runtime goes to `σ'`, memory changed only in the `Mem`'s
page table header (24 bytes), `used` and the page table's old block (`RtPostRel`: with the runtime's and
the stack's; the old block, given back, may be unmapped); `used` is `idx + 1`; the page table `h'` holds `pagesTo len idx` pages, the old ones
first, then the new pages `ps`, each a live zeroed block of `pageBytes` bytes; the live blocks are
the old ones less the old table block, the new table block and the pages; every new live block was
the runtime's, unmapped, or the old table block; the `Mem`'s bytes stay apart from the runtime's
memory and the nonempty live blocks; the new pages are distinct, none of them the new table block,
and each byte of the new table block and of the new pages was the runtime's, unmapped, or the old
table block's; the new table's buffer is the old one or 8-byte aligned. -/
def GrowPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (len : Nat)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi; let idx := (reg m .rsi).toNat; let L := pagesTo len idx
  ∃ (σ' : RtState) (h' : VecHdr) (ps : List (BitVec 64)),
    RtPostRel rt (S + growFrame) σ σ'
      (fun p ↦ InRange a 24 p ∨ InRange (a + 736#64) 8 p ∨ InRegions (h.block 8) p) (InRegions (h.block 8)) m m' ∧
    WordAt m'.dmem (a + 736#64) 8 (idx + 1) ∧
    RawVecAt m'.dmem a h' ∧ WordAt m'.dmem (a + 16#64) 8 L ∧ L ≤ h'.cap.toNat ∧
    8 * h'.cap.toNat < 2 ^ 63 ∧ BlocksLive σ' m'.dmem (h'.block 8) ∧
    ps.length = L - len ∧
    BytesAt m'.dmem h'.ptr (NativeRustcX64.bytesOf m.dmem h.ptr (8 * len)) ∧
    (∀ i (hi : i < ps.length),
      WordAt m'.dmem (h'.ptr + BitVec.ofNat 64 (8 * (len + i))) 8 ps[i].toNat ∧
        (ps[i], pageBytes) ∈ σ'.live ∧ BytesAt m'.dmem ps[i] (List.replicate pageBytes 0)) ∧
    (∀ b, b ∈ σ'.live ↔
      (b ∈ σ.live ∧ b ∉ h.block 8) ∨ b ∈ h'.block 8 ∨ b ∈ ps.map (·, pageBytes)) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions (h.block 8) (b.1 + BitVec.ofNat 64 i)) ∧
    NotOwned σ' [(a, memBytes)] ∧ (∀ b ∈ σ'.live, 0 < b.2 → Apart b.1 b.2 a memBytes) ∧
    m'.df = false ∧ ps.Nodup ∧ (∀ p ∈ ps, (p, pageBytes) ∉ h'.block 8) ∧
    (∀ q, InRegions (h'.block 8 ++ ps.map (·, pageBytes)) q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (h.block 8) q) ∧ (h' = h ∨ h'.ptr.toNat % 8 = 0)

/-- **The contract of `Mem::grow`**, given `calloc`'s and `grow_one`'s: its only stop is a failed allocation (`AllocAbort`). -/
def GrowSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h len, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! entryLabel) (GrowPre rt S σ h len) (GrowPost rt S σ h len)

/-- `Mem::grow`'s postcondition, the hole left alone (`HoleKept`). -/
def GrowHolePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (len : Nat)
    (m m' : MachineData) : Prop := GrowPost rt S σ h len m m' ∧ HoleKept m m'

/-- **The contract of `Mem::grow` with the hole left alone.** -/
def GrowHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h len, ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! entryLabel) (GrowPre rt S σ h len)
    (GrowHolePost rt S σ h len)

end

end ProverX64V3Clmul.Execute.Grow
