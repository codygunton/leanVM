module

public import ProverX64V3Clmul.Execute.Pop
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Shim.Spec
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
public meta import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Mem::grow` (x86-64)

`<cpu::execute::Mem>::grow(&mut self, idx)`, ingested as `ProverX64V3Clmul.Execute.MemGrow`: the
cold path of `Machine::ensure` (`execute.rs:565`). It sets `used` to `idx + 1`, then pushes pages
until the page table covers cell `idx`: while the table's length is at most `idx >> 16`
(`PAGE_LOG`), a page is `calloc(2^21, 1)` (a `Box<[Cell; 65536]>`, all zero: the unwritten cells),
pushed after `RawVec::grow_one` when the table is full. A failed `calloc` reaches
`handle_alloc_error`, a stop; so does a failed `grow_one`.

The `Mem` at RDI: the page table `Vec<Box<[Cell; PAGE]>>` at `0` (capacity, pointer, length) and
`used` at `736`. `idx` is RSI.

The function's frame: five pushes, and the return slot of its calls (`growFrame`, 48 bytes).
`grow_one` is `RawVec<Box<[Cell; PAGE]>>::grow_one`, called by its contract
(`ProverAsm.Runtime.X64.GrowOneAlloc.GrowOneAllocFor`, 8-byte elements aligned to 8).
-/

namespace ProverX64V3Clmul.Execute.Grow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.MemGrow ProverX64V3Clmul.Execute.Word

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
  df : m.df = false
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
page table header (24 bytes), `used` and the page table's old block (`RtPost`, with the runtime's and
the stack's); `used` is `idx + 1`; the page table `h'` holds `pagesTo len idx` pages, the old ones
first, then the new pages `ps`, each a live zeroed block of `pageBytes` bytes; the live blocks are
the old ones less the old table block, the new table block and the pages; every new live block was
the runtime's, unmapped, or the old table block; the `Mem`'s bytes stay apart from the runtime's
memory and the nonempty live blocks; the new pages are distinct, none of them the new table block,
and each byte of the new table block and of the new pages was the runtime's, unmapped, or the old
table block's. -/
def GrowPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (len : Nat)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi; let idx := (reg m .rsi).toNat; let L := pagesTo len idx
  ∃ (σ' : RtState) (h' : VecHdr) (ps : List (BitVec 64)),
    RtPost rt (S + growFrame) σ σ'
      (fun p ↦ InRange a 24 p ∨ InRange (a + 736#64) 8 p ∨ InRegions (h.block 8) p) m m' ∧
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
    ∀ q, InRegions (h'.block 8 ++ ps.map (·, pageBytes)) q →
      σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (h.block 8) q

/-- **The contract of `Mem::grow`**, given `calloc`'s and `grow_one`'s: it stops only on an allocation failure. -/
def GrowSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h len, ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! entryLabel) (GrowPre rt S σ h len) (GrowPost rt S σ h len)

/-! ## The walks -/

/-- The cuts: the loop's head (`.LMemGrow_2`, 33), the store of a page (`.LMemGrow_5`, 26) and
`calloc`'s failure (`.LMemGrow_7`, 45), whose call of `handle_alloc_error` pushes another return
address than `grow_one`'s. -/
def cuts : List Nat := [26, 33, 45]

/-- At the entry: region 0 the frame (the calls' return slot, the pushes and the return address),
region 1 the `Mem`'s first 744 bytes, region 2 `calloc`'s GOT slot. -/
def entS : SState :=
  initRo [2] [56, memBytes, 8] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)] [(gotLabel "calloc", 2)]

/-- At the loop's head: the frame. -/
def headS : SState := init [56] [(.rsp, .ptr 0 8), (.r13, .label "calloc")]

/-- After `calloc` and after `grow_one`: the frame and the page table's header (R14). -/
def postS : SState := init [56, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r13, .label "calloc")]

/-- At `calloc`'s failure: the frame. -/
def failS : SState := init [56] [(.rsp, .ptr 0 8)]

/-- The table's slot at its length. -/
def slotA : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .r12) (.lit 8))

/-- At the store: the frame, the header, the slot. -/
def storeS : SState :=
  init [56, 24, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r13, .label "calloc")] [] [] [(slotA, 2, 0)]

end

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) cuts 0 entS
sym_walk wHead := run code (jumpTable code) cuts 33 headS
sym_walk wPost := run code (jumpTable code) cuts 37 postS
sym_walk wGrown := run code (jumpTable code) cuts 44 postS
sym_walk wStore := run code (jumpTable code) cuts 26 storeS
sym_walk wFail := run code (jumpTable code) cuts 45 failS

public section

/-! ## The walks' leaves -/

theorem ent_mem : wEnt.S0.mem = [⟨1, 736, 8, .bin .add .W64 (.reg .rsi) (.lit 1)⟩,
    ⟨0, 8, 8, .reg .rbx⟩, ⟨0, 16, 8, .reg .r12⟩, ⟨0, 24, 8, .reg .r13⟩, ⟨0, 32, 8, .reg .r14⟩,
    ⟨0, 40, 8, .reg .r15⟩] ∧ wEnt.S1.mem = wEnt.S0.mem := by decide +kernel
theorem ent_regs : wEnt.S0.reg .rsp = some (.ptr 0 8) ∧ wEnt.S0.reg .r14 = some (.ptr 1 0) ∧
    wEnt.S0.reg .r12 = some (.load 1 16 8) ∧ wEnt.S0.reg .r13 = some (.load 2 0 8) ∧
    wEnt.S0.reg .rbx = some (.bin .add .W64 (.bin .shr .W64 (.reg .rsi) (.lit 16)) (.lit 1)) ∧
    wEnt.S0.reg .rbp = some (.reg .rbp) ∧
    wEnt.S1.reg .rsp = some (.ptr 0 ((growFrame + 8 : Nat) : Int)) := by decide +kernel
theorem ent_keeps : keeps entS wEnt.S1 = true := by decide +kernel

theorem head_mem : wHead.S0.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem head_regs : wHead.S0.reg .rsp = some (.ptr 0 0) ∧ wHead.S0.reg .rdi = some (.lit 2097152) ∧
    wHead.S0.reg .rsi = some (.lit 1) ∧ wHead.S0.reg .r13 = some (.label "calloc") := by
  decide +kernel
theorem head_keeps : keeps headS wHead.S0 = true := by decide +kernel

theorem post_mem : wPost.S1.mem = [] ∧ wPost.S2.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    wGrown.S0.mem = [] := by decide +kernel
theorem post_regs : wPost.S1.reg .rsp = some (.ptr 0 8) ∧ wPost.S1.reg .r15 = some (.reg .rax) ∧
    wPost.S2.reg .rsp = some (.ptr 0 0) ∧ wPost.S2.reg .rdi = some (.ptr 1 0) ∧
    wPost.S2.reg .r15 = some (.reg .rax) ∧ wGrown.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
theorem post_regs' : wPost.S1.reg .rbp = some (.reg .rbp) ∧ wPost.S1.reg .r12 = some (.reg .r12) ∧
    wPost.S1.reg .rbx = some (.reg .rbx) ∧ wPost.S1.reg .r14 = some (.ptr 1 0) ∧
    wPost.S1.reg .r13 = some (.label "calloc") ∧
    wPost.S2.reg .rbp = some (.reg .rbp) ∧ wPost.S2.reg .r12 = some (.reg .r12) ∧
    wPost.S2.reg .rbx = some (.reg .rbx) ∧ wPost.S2.reg .r14 = some (.ptr 1 0) ∧
    wPost.S2.reg .r13 = some (.label "calloc") ∧
    wGrown.S0.reg .rbp = some (.reg .rbp) ∧ wGrown.S0.reg .r12 = some (.reg .r12) ∧
    wGrown.S0.reg .rbx = some (.reg .rbx) ∧ wGrown.S0.reg .r14 = some (.ptr 1 0) ∧
    wGrown.S0.reg .r13 = some (.label "calloc") ∧ wGrown.S0.reg .r15 = some (.reg .r15) := by
  decide +kernel

theorem store_mem : wStore.S0.mem = [⟨1, 16, 8, .bin .add .W64 (.reg .r12) (.lit 1)⟩,
    ⟨2, 0, 8, .reg .r15⟩] ∧ wStore.S1.mem = wStore.S0.mem := by decide +kernel
theorem store_regs : wStore.S1.reg .rsp = some (.ptr 0 8) ∧
    wStore.S1.reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1)) ∧
    wStore.S0.reg .rsp = some (.ptr 0 ((growFrame + 8 : Nat) : Int)) ∧
    wStore.S0.reg .rbx = some (.load 0 8 8) ∧ wStore.S0.reg .r12 = some (.load 0 16 8) ∧
    wStore.S0.reg .r13 = some (.load 0 24 8) ∧ wStore.S0.reg .r14 = some (.load 0 32 8) ∧
    wStore.S0.reg .r15 = some (.load 0 40 8) := by decide +kernel
theorem store_regs' : wStore.S1.reg .rbp = some (.reg .rbp) ∧ wStore.S1.reg .rbx = some (.reg .rbx) ∧
    wStore.S1.reg .r14 = some (.ptr 1 0) ∧ wStore.S1.reg .r13 = some (.label "calloc") ∧
    wStore.S0.reg .rbp = some (.reg .rbp) := by decide +kernel

theorem fail_rsp : wPost.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem entry_zero : entryOffset = 0 := by decide +kernel

end

end ProverX64V3Clmul.Execute.Grow
