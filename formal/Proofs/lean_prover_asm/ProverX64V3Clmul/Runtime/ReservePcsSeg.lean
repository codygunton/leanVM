module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Runtime.X64.Reserve
public meta import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.CallR
public import ProverAsm.Runtime.Word
public import ProverAsm.Runtime.ThereOf
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public meta import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Runtime.X64.ClaimEnds
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `do_reserve_and_handle` of `pcs` on `Vec<Line>`, in the pieces between its calls of the allocator

A claim of a dispatch ends a segment at each call of the C library's allocator. So the growth of its worker's lines is
no single step for it. This file gives the runs between these calls. They serve any step relation with its bytes
(`Conf`), and they use no fact of the caller's code.

`do_reserve_and_handle` takes 48 bytes of stack, `finish_grow` takes 80. For the alignment 64 the code calls neither
`malloc` nor `realloc`. With the capacity 0 it calls `posix_memalign` only. Else it calls `posix_memalign`, `memcpy` for
the old lines, and `free`.

- `to_memalign_or`: from the entry to the entry of `posix_memalign`, when the new lines fit in `2 ^ 63` bytes. When the
new lines do not fit, the run is at `handle_error`.
- `regrow`: from the return of `posix_memalign`, with a block, to the entry of `free`. The old lines are copied.
- `finish_old`: from the return of `free` to the return of `do_reserve_and_handle`.
- `finish_new`: from the return of `posix_memalign`, with a block, to that return, for the old capacity 0.
- `fail_old`, `fail_new`: from the return of `posix_memalign` without a block to `handle_error`.
- `null_old`, `null_new`: the same, and the stop is that of a failed allocation with this call as its cause (`ClaimNull (growCalls kf)`).

All addresses in the stack are offsets from `Res.base`, the RSP at the entry of the allocator's functions, 128 bytes
below the RSP at the entry of `do_reserve_and_handle`. A piece that starts at a return takes the state there as facts on
the registers and on words of memory (`Mid`). It does not mention the run before.
-/

namespace ProverX64V3Clmul.Runtime.ReservePcsSeg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Runtime.X64.FinishGrow (nbytes cOk cOk_spec cOk_of_le cZero cZero_spec frameWords rsp_sub inRange_nat
  toNat_off)
open ProverAsm.Runtime.X64.Reserve (ncapS cOvf ncap_spec ncap_le cap_le_ncap newCap AtHandleError)

set_option Elab.async false

@[expose] public section

/-! ## The cuts of `finish_grow` -/

/-- The functions that `finish_grow` calls for the alignment 64, through their GOT slots. -/
def got3 : List Label := ["posix_memalign", "free", "memcpy"]

/-- The GOT slots' words, regions 2 to 4. -/
def gotW : List Write :=
  [⟨2, 0, 8, .label "posix_memalign"⟩, ⟨3, 0, 8, .label "free"⟩, ⟨4, 0, 8, .label "memcpy"⟩]

/-- The regions of `finish_grow`'s cuts: its frame of 88 bytes with its return address, its result, the GOT slots. -/
def fgRs : List (Nat × Nat) := [(17, 88), (5, 24), (18, 8), (19, 8), (20, 8)]

/-- The label regions. -/
def fgLabels : List (Label × Nat) :=
  [(gotLabel "posix_memalign", 2), (gotLabel "free", 3), (gotLabel "memcpy", 4)]

/-- A cut of `finish_grow` at directive `i`, its calls returning to `ret`. -/
def cut (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := fgRs
  regs := regs
  words := words ++ gotW
  labels := fgLabels
  ret := ret
  ro := [2, 3, 4]

/-- The registers inside the function, RBP `bp` and R12 `v`. -/
def inRegs (bp v : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 3), (.r13, .lit 1), (.rbp, bp), (.r12, v)]

/-- The word that `posix_memalign` writes, ghost 31. -/
def tmpW : Write := ⟨0, 16, 8, .var 31⟩

/-- The old capacity in the frame. -/
def capW : Write := ⟨0, 24, 8, .var 4⟩

/-- The entry. -/
def entryF : Cut2 :=
  cut 0 66 [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0), (.rsi, .var 4), (.rdx, .var 3), (.rcx, .var 2), (.r8, .var 8),
    (.r9, .var 9), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
    [⟨0, 80, 8, .var 16⟩]

/-- Before the call of `posix_memalign` for the capacity 0. -/
def fresh : Cut2 := cut 89 98 (inRegs (.var 7) (.var 12) ++ [(.r8, .var 8)]) frameWords

/-- After it: EAX its result, ghost 30. -/
def newRet : Cut2 := cut 98 0 (inRegs (.var 8) (.var 12) ++ [(.rax, .var 30)]) (frameWords ++ [tmpW])

/-- After the call of `posix_memalign` for a capacity that is not 0. -/
def oldRet : Cut2 := cut 66 78 (inRegs (.var 8) (.var 9) ++ [(.rax, .var 30)]) (frameWords ++ [tmpW, capW])

/-- After `memcpy`: R12 the new block. -/
def copied : Cut2 := cut 78 80 (inRegs (.var 8) (.var 31)) frameWords

/-- After `free`. -/
def freed : Cut2 := cut 80 0 (inRegs (.var 8) (.var 31)) frameWords

sym_walk wEntryF := run ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code
  (jumpTable ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code) [89] entryF.i entryF.S

sym_walk wFresh := run ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code
  (jumpTable ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code) [] fresh.i fresh.S

sym_walk wNewRet := run ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code
  (jumpTable ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code) [] newRet.i newRet.S

sym_walk wOldRet := run ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code
  (jumpTable ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code) [] oldRet.i oldRet.S

sym_walk wCopied := run ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code
  (jumpTable ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code) [] copied.i copied.S

sym_walk wFreed := run ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code
  (jumpTable ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code) [] freed.i freed.S

/-! ## The cuts of `do_reserve_and_handle`

Region 0 is its frame of 48 bytes with its return address, region 1 the capacity and the pointer. -/

/-- The entry. -/
def entryR : Cut2 where
  i := 0
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0), (.rsi, .var 4), (.rdx, .var 3), (.rcx, .var 2), (.r8, .var 8),
    (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)]
  words := [⟨0, 48, 8, .var 16⟩]
  ret := 24

/-- After `finish_grow`: its result's first two words, ghosts 21 and 22. -/
def postR : Cut2 where
  i := 24
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 20), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13),
    (.r15, .var 15)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 14⟩, ⟨0, 32, 8, .var 1⟩, ⟨0, 8, 8, .var 21⟩, ⟨0, 16, 8, .var 22⟩]
  ret := 40

sym_walk wEntryR := run ProverX64V3Clmul.Std.AllocGlobal2.code (jumpTable ProverX64V3Clmul.Std.AllocGlobal2.code)
  [33] entryR.i entryR.S

sym_walk wPostR := run ProverX64V3Clmul.Std.AllocGlobal2.code (jumpTable ProverX64V3Clmul.Std.AllocGlobal2.code)
  [] postR.i postR.S

/-! ## Memory -/

/-- The eight bytes at `a` hold the word `v`. -/
def W8 (d : DataMem) (a v : BitVec 64) : Prop := ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i)

/-- `q` is a byte from offset `lo` to offset `hi` at `a`. -/
def Span (a : BitVec 64) (lo hi : Nat) (q : BitVec 64) : Prop := ∃ o, lo ≤ o ∧ o < hi ∧ q = a + BitVec.ofNat 64 o

/-- **A call of `do_reserve_and_handle`**: the RSP `base` at the entries of the allocator's functions, the address
`cell` of the capacity and the pointer, the return address, the old capacity and pointer, and the caller's callee-saved
registers. -/
structure Res where
  base : BitVec 64
  cell : BitVec 64
  ret : BitVec 64
  cap : BitVec 64
  ptr : BitVec 64
  sv : Reg64 → BitVec 64

/-- The old lines' bytes. -/
def Res.old (x : Res) : Nat := 64 * x.cap.toNat

section
variable [Host]

/-- `finish_grow`'s return address. -/
def ra (k : Nat) : BitVec 64 := (Host.addrOf (k + 24)).toBitVec

/-- **The frames' words** from the entry of `finish_grow`'s calls on, by offset, for the new capacity `nc`. -/
def Res.words (x : Res) (k : Nat) (nc : BitVec 64) : List (Nat × BitVec 64) :=
  [(80, ra k), (72, x.sv .rbp), (64, x.sv .r15), (56, nc), (48, x.sv .r13), (40, x.sv .r12), (32, x.cell),
    (112, x.sv .rbx), (120, x.sv .r14), (128, x.ret)]

/-- The frames hold their words. -/
def Held (x : Res) (k : Nat) (nc : BitVec 64) (d : DataMem) : Prop :=
  AllOf (fun p : Nat × BitVec 64 => W8 d (x.base + BitVec.ofNat 64 p.1) p.2) (x.words k nc)

/-- **Inside `finish_grow`**, at a call or a return of the C library, for the new capacity `nc`: RBP `bp`, R12 `v`, the
other callee-saved registers, and the frames' words. -/
structure Mid (x : Res) (k : Nat) (nc bp v : BitVec 64) (m : MachineData) : Prop where
  rbx : reg m .rbx = x.base + 88#64
  rbp : reg m .rbp = bp
  r12 : reg m .r12 = v
  r13 : reg m .r13 = 1#64
  r14 : reg m .r14 = 64#64 * nc
  r15 : reg m .r15 = x.ptr
  df : m.df = false
  held : Held x k nc m.dmem

/-- **Where the run's own bytes are**: the frames (136 bytes, with the caller's return address), the capacity and the
pointer, and the three GOT slots. -/
structure Room (x : Res) (d : DataMem) : Prop where
  map : Mapped d x.base 136
  nw : NoWrap x.base 136
  cmap : Mapped d x.cell 16
  cnw : NoWrap x.cell 16
  apart : Apart x.cell 16 x.base 136
  got : ∀ l ∈ got3, W8 d (gotAddr l) (Kraken.label! l).toBitVec ∧ NoWrap (gotAddr l) 8 ∧ Apart (gotAddr l) 8 x.base 136

/-- **The run's own bytes are the relation's.** -/
structure Acc (C : X64.Conf) (x : Res) : Prop where
  /-- RSP is aligned at the calls of `memcpy` and `free`. -/
  al : x.base.toNat % 16 = 8
  frame : ∀ i < 136, C.Rd (x.base + BitVec.ofNat 64 i) ∧ C.Wr (x.base + BitVec.ofNat 64 i)
  cell : ∀ i < 16, C.Rd (x.cell + BitVec.ofNat 64 i) ∧ C.Wr (x.cell + BitVec.ofNat 64 i)
  got : ∀ l ∈ got3, ∀ i < 8, C.Rd (gotAddr l + BitVec.ofNat 64 i)

/-- **The calls by which the growth can fail**, in `finish_grow` at `kf`: `posix_memalign` for the old capacity 0, and for
another one. Each answers a code that is not 0, and the growth is then at `handle_error` with the alignment in RDI. -/
def growCalls [Host] (kf : Nat) : List LibSite :=
  [⟨"posix_memalign", Host.addrOf (kf + 98), fun v => v.setWidth 32 ≠ 0, VecExit, fun _ _ => True⟩,
    ⟨"posix_memalign", Host.addrOf (kf + 66), fun v => v.setWidth 32 ≠ 0, VecExit, fun _ _ => True⟩]

/-- **At the entry of `do_reserve_and_handle`**, for lines: the length `len`, the lines to add `add`. -/
structure Start (x : Res) (len add : BitVec 64) (m : MachineData) : Prop where
  rsp : rspOf m = x.base + 128#64
  rdi : reg m .rdi = x.cell
  rsi : reg m .rsi = len
  rdx : reg m .rdx = add
  rcx : reg m .rcx = 64#64
  r8 : reg m .r8 = 64#64
  sv : ∀ g, calleeSaved g = true → reg m g = x.sv g
  df : m.df = false
  cap : W8 m.dmem x.cell x.cap
  ptr : W8 m.dmem (x.cell + 8#64) x.ptr
  ret : W8 m.dmem (x.base + 128#64) x.ret

/-- **At the entry of `posix_memalign`**, which returns to directive `i` of `finish_grow` (placed at `kf`); `d` is the
memory at the entry of `do_reserve_and_handle`. The word at RDI is in the frame, above the return address. -/
structure AtMemalign (x : Res) (k kf i : Nat) (nc v : BitVec 64) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "posix_memalign"
  ret : retOf st.data = Host.addrOf (kf + i)
  rsp : rspOf st.data = x.base
  rdi : reg st.data .rdi = x.base + 16#64
  rsi : reg st.data .rsi = 64#64
  rdx : (reg st.data .rdx).toNat = 64 * nc.toNat
  mid : Mid x k nc 64#64 v st.data
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (Span x.base 0 128)

/-- **What the copy of the old lines to the new block `q` needs**, with `S` bytes of stack for `memcpy`. -/
structure Copy (C : X64.Conf) (x : Res) (S : Nat) (q : BitVec 64) (d : DataMem) : Prop where
  room : S ≤ x.base.toNat
  stack : Mapped d (x.base - BitVec.ofNat 64 S) (S + 8)
  size : x.old < 2 ^ 63
  new : Mapped d q x.old
  newNw : NoWrap q x.old
  old : Mapped d x.ptr x.old
  oldNw : NoWrap x.ptr x.old
  apart : Apart q x.old x.ptr x.old
  newOff : Apart q x.old (x.base - BitVec.ofNat 64 S) (S + 136)
  oldOff : Apart x.ptr x.old x.base 136
  got : ∀ a, InRange q x.old a ∨ InRange (x.base - BitVec.ofNat 64 S) S a → GotApart a 1
  rd : ∀ a, InRange x.ptr x.old a ∨ InRange (x.base - BitVec.ofNat 64 S) (S + 8) a → C.Rd a
  wr : ∀ a, InRange q x.old a ∨ InRange (x.base - BitVec.ofNat 64 S) (S + 8) a → C.Wr a

/-- **At the entry of `free`** of the old lines; `d` is the memory at `posix_memalign`'s return. The new block `q` holds
the old lines. -/
structure AtFree (x : Res) (k kf S : Nat) (nc q : BitVec 64) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "free"
  ret : retOf st.data = Host.addrOf (kf + 80)
  rsp : rspOf st.data = x.base
  rdi : reg st.data .rdi = x.ptr
  mid : Mid x k nc 64#64 q st.data
  bytes : BytesAt st.data.dmem q (NativeRustcX64.bytesOf d x.ptr x.old)
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem fun a => InRange (x.base - BitVec.ofNat 64 S) (S + 8) a ∨ InRange q x.old a

/-- **The return of `do_reserve_and_handle`** with the capacity `nc` and the block `q`; `d` is the memory at the start
of the last piece. -/
structure Done (x : Res) (nc q : BitVec 64) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Int64.ofBitVec x.ret
  rsp : rspOf st.data = x.base + 136#64
  sv : ∀ g, calleeSaved g = true → reg st.data g = x.sv g
  df : st.data.df = false
  cap : W8 st.data.dmem x.cell nc
  ptr : W8 st.data.dmem (x.cell + 8#64) q
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem fun a => Span x.base 88 112 a ∨ Span x.cell 0 16 a

/-- **Back from `finish_grow`** with its result's first two words `t` and `p`. -/
structure Back (x : Res) (k : Nat) (nc t p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 24)
  rsp : rspOf st.data = x.base + 88#64
  rbx : reg st.data .rbx = x.cell
  r14 : reg st.data .r14 = nc
  rbp : reg st.data .rbp = x.sv .rbp
  r12 : reg st.data .r12 = x.sv .r12
  r13 : reg st.data .r13 = x.sv .r13
  r15 : reg st.data .r15 = x.sv .r15
  df : st.data.df = false
  w128 : W8 st.data.dmem (x.base + 128#64) x.ret
  w120 : W8 st.data.dmem (x.base + 120#64) (x.sv .r14)
  w112 : W8 st.data.dmem (x.base + 112#64) (x.sv .rbx)
  w88 : W8 st.data.dmem (x.base + 88#64) t
  w96 : W8 st.data.dmem (x.base + 96#64) p

/-- The ghosts of `finish_grow`'s cuts: EAX `a` and the word `q` that `posix_memalign` writes. -/
def gF (x : Res) (k : Nat) (nc a q : BitVec 64) : Nat → BitVec 64
  | 1 => x.cell
  | 2 => nc
  | 3 => x.ptr
  | 4 => x.cap
  | 5 => x.base + 88#64
  | 7 => x.sv .rbp
  | 8 => 64#64
  | 9 => 64#64
  | 12 => x.sv .r12
  | 13 => x.sv .r13
  | 14 => nc
  | 15 => x.sv .r15
  | 16 => ra k
  | 17 => x.base
  | 18 => gotAddr "posix_memalign"
  | 19 => gotAddr "free"
  | 20 => gotAddr "memcpy"
  | 30 => a
  | 31 => q
  | _ => 0

/-- The environment of a cut of `finish_grow`. -/
abbrev envF (kf : Nat) (c : Cut2) (x : Res) (k : Nat) (nc a q : BitVec 64) (m : MachineData) : Env :=
  c.envAt kf (gF x k nc a q) m

/-- The regions of `finish_grow`'s cuts. -/
def fgRegions (x : Res) : List (BitVec 64 × Nat) :=
  (x.base, 88) :: (x.base + 88#64, 24) :: got3.map fun l => (gotAddr l, 8)

/-- The ghosts of `do_reserve_and_handle`'s cuts. -/
def gR (x : Res) (len add nc t p : BitVec 64) : Nat → BitVec 64
  | 1 => x.sv .rbx
  | 2 => 64#64
  | 3 => add
  | 4 => len
  | 5 => x.cell
  | 7 => x.sv .rbp
  | 8 => 64#64
  | 12 => x.sv .r12
  | 13 => x.sv .r13
  | 14 => x.sv .r14
  | 15 => x.sv .r15
  | 16 => x.ret
  | 17 => x.base + 80#64
  | 20 => nc
  | 21 => t
  | 22 => p
  | _ => 0

/-- The environment of a cut of `do_reserve_and_handle`. -/
abbrev envR (k : Nat) (c : Cut2) (x : Res) (len add nc t p : BitVec 64) (m : MachineData) : Env :=
  c.envAt k (gR x len add nc t p) m

end

/-- A cut with the regions and the GOT words of `finish_grow`'s, and the frame's words `ws`. -/
structure IsFg (c : Cut2) (ws : List Write) : Prop where
  rs : c.rs = fgRs
  ro : c.ro = [2, 3, 4]
  words : c.words = ws ++ gotW
  labels : c.labels = fgLabels
  aliases : c.aliases = []
  bounds : c.bounds = []
  vregs : c.vregs = []

/-- A cut with the regions of `do_reserve_and_handle`'s, and the frame's words `ws`. -/
structure IsRes (c : Cut2) (ws : List Write) : Prop where
  rs : c.rs = [(17, 56), (5, 16)]
  ro : c.ro = []
  words : c.words = ws
  labels : c.labels = []
  aliases : c.aliases = []
  bounds : c.bounds = []
  vregs : c.vregs = []

/-! ## Checks on a leaf's state -/

/-- The newest writes at the offsets of `l`, in region `r` of `n` bytes, are the words of `l`. -/
def wrote (S : SState) (r n : Nat) (l : List (Nat × Sym)) : Bool :=
  l.all fun p => decide (p.1 + 8 ≤ n) &&
    (List.range 8).all fun t => decide (findWrite r (p.1 + t) S.mem = some (p.2, t))

/-- The callee-saved registers inside `finish_grow`. -/
def midOk (S : SState) (bp v : Sym) : Bool :=
  decide (S.reg .rbx = some (.ptr 1 0)) && decide (S.reg .rbp = some bp) && decide (S.reg .r12 = some v) &&
    decide (S.reg .r13 = some (.lit 1)) && decide (S.reg .r14 = some nbytes) && decide (S.reg .r15 = some (.var 3))

/-- A return of `finish_grow` with the words `t` and `v` in its result, whatever it writes elsewhere. -/
def retRegs (S : SState) (t : Nat) (v : Sym) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 88)) && decide (S.reg .rbx = some (.var 1)) &&
    decide (S.reg .rbp = some (.var 7)) && decide (S.reg .r12 = some (.var 12)) &&
    decide (S.reg .r13 = some (.var 13)) && decide (S.reg .r14 = some (.var 14)) &&
    decide (S.reg .r15 = some (.var 15)) && wrote S 1 24 [(0, .lit t), (8, v)]

/-- Such a return that writes the result only. -/
def retOk (S : SState) (t : Nat) (v : Sym) : Bool := retRegs S t v && writesWithin S [(1, 0, 24)]

/-- The result of `posix_memalign` is zero: `testl %eax, %eax`. -/
def cEax : SBool := .cmp .eq .W32 (.bin .and .W32 (.var 30) (.var 30)) (.lit 0)

/-- `posix_memalign` for a capacity that is not 0 gave a block: its result is zero and the word it writes is not. -/
def cPosOk : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.reg .rcx) (.ite (cZero (.var 31)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.var 30) (.ite (.not cEax) (.lit 1) (.lit 0)))) (.lit 0)

end

public section

theorem cEax_spec [Host] {env : Env} {b : Bool} (h : cEax.eval env = b) :
    b = decide ((env.vars 30).setWidth 32 = 0#32) := by
  subst h
  simp [cEax, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  by_cases hx : BitVec.setWidth 32 (env.vars 30) = 0#32 <;> simp [hx]

theorem cPosOk_spec [Host] {env : Env} {b : Bool} (h : cPosOk.eval env = b) :
    b = decide ((env.vars 30).setWidth 32 = 0#32 ∧ env.vars 31 ≠ 0#64) := by
  subst h
  have he := cEax_spec (env := env) rfl
  have hz := cZero_spec (env := env) (x := .var 31) rfl
  simp only [cPosOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits,
    setWidth_replaceLow] at he hz ⊢
  by_cases h30 : (env.vars 30).setWidth 32 = 0#32 <;> by_cases h31 : env.vars 31 = 0#64 <;>
    simp_all

theorem isFreed : IsFg freed frameWords := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isCopied : IsFg copied frameWords := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isNewRet : IsFg newRet (frameWords ++ [tmpW]) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isOldRet : IsFg oldRet (frameWords ++ [tmpW, capW]) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isFresh : IsFg fresh frameWords := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isEntryF : IsFg entryF [⟨0, 80, 8, .var 16⟩] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isEntryR : IsRes entryR entryR.words := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isPostR : IsRes postR postR.words := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Words and offsets -/

theorem W8.wordAt {d : DataMem} {a v : BitVec 64} (h : W8 d a v) : WordAt d a 8 v.toNat :=
  Reserve.wordAt_of_bytes h

theorem W8.of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : W8 d a (BitVec.ofNat 64 v) :=
  fun i hi => by rw [get?_of_word h.1 hi, ProverAsm.Runtime.word_of_wordAt h]

theorem W8.mapped {d : DataMem} {a v : BitVec 64} (h : W8 d a v) : Mapped d a 8 := fun i hi => by
  rw [h i hi]
  rfl

theorem W8.move {d d' : DataMem} {a v : BitVec 64} (h : W8 d a v)
    (he : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : W8 d' a v :=
  fun i hi => (he i hi).trans (h i hi)

/-- The word at RSP is the return address. -/
theorem W8.of_ret {m : MachineData} (h : Mapped m.dmem (rspOf m) 8) :
    W8 m.dmem (rspOf m) (retOf m).toBitVec := fun i hi => by
  rw [get?_of_word h hi, retOf_eq_word, Int64.toBitVec_ofBitVec]

/-- A word that a symbolic state loads. -/
theorem load_w8 {env : Env} {r o n : Nat} {b v : BitVec 64} (hb : env.regions[r]? = some (b, n))
    (h : W8 env.mem0 (b + BitVec.ofNat 64 o) v) : env.load r o 8 = v := by
  rw [Reserve.load_wordAt (v := v.toNat) (by rw [Env.base_eq hb]; exact h.wordAt), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem off_inj {a : BitVec 64} {o o' : Nat} (h : o < 2 ^ 64) (h' : o' < 2 ^ 64)
    (e : a + BitVec.ofNat 64 o = a + BitVec.ofNat 64 o') : o = o' := by
  have e1 := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1
  have := a.isLt
  omega

theorem Span.mono {a q : BitVec 64} {lo hi lo' hi' : Nat} (h : Span a lo hi q) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    Span a lo' hi' q := by
  obtain ⟨o, o1, o2, e⟩ := h
  exact ⟨o, by omega, by omega, e⟩

theorem not_span {a : BitVec 64} {lo hi o : Nat} (h : o < lo ∨ hi ≤ o) (ho : o < 2 ^ 64) (hh : hi ≤ 2 ^ 64) :
    ¬ Span a lo hi (a + BitVec.ofNat 64 o) := by
  rintro ⟨o', h1, h2, e⟩
  have := off_inj ho (by omega) e
  omega

theorem Span.shift {a q : BitVec 64} {j lo hi : Nat} (h : Span (a + BitVec.ofNat 64 j) lo hi q) :
    Span a (j + lo) (j + hi) q := by
  obtain ⟨o, o1, o2, e⟩ := h
  exact ⟨j + o, by omega, by omega, by rw [e, addr_add]⟩

/-- A byte of a span as an address. -/
theorem Span.nat {a q : BitVec 64} {lo hi n : Nat} (h : Span a lo hi q) (hn : NoWrap a n) (hh : hi ≤ n) :
    a.toNat + lo ≤ q.toNat ∧ q.toNat < a.toNat + hi := by
  obtain ⟨o, o1, o2, rfl⟩ := h
  rw [toNat_off hn (by omega)]
  omega

/-- The ranges that a walk may write in one region are a span. -/
theorem span_of_lim {env : Env} (hwf : env.WFRo) {r lo hi n : Nat} {b q : BitVec 64}
    (hb : env.regions[r]? = some (b, n)) (h : InLim env [(r, lo, hi)] q) : Span b lo hi q := by
  obtain ⟨p, hp, b', n', hb', h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hp
  simp only at hb' h1 h2
  rw [hb] at hb'
  cases hb'
  exact ⟨q.toNat - b.toNat, by omega, by omega, Env.addr_in_ro hwf hb (by omega)⟩

section
variable [Host]

/-- The words that a leaf wrote. -/
theorem words_at {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r n : Nat} {b : BitVec 64}
    (hb : env.regions[r]? = some (b, n)) {l : List (Nat × Sym)} (h : wrote S r n l = true) :
    AllOf (fun p : Nat × Sym => W8 m.dmem (b + BitVec.ofNat 64 p.1) (p.2.eval env)) l :=
  allOf_of_forall fun p hp i hi => by
    have h' := List.all_eq_true.mp h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨h1, h2⟩ := h'
    rw [addr_add, hm.mem r b n hb (p.1 + i) (by omega)]
    unfold memByte
    rw [of_decide_eq_true (List.all_eq_true.mp h2 i (List.mem_range.mpr hi))]

/-- What a leaf wrote is in the span of its writes. -/
theorem same_of_leaf {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo)
    {r lo hi n : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, n))
    (h : writesWithin S [(r, lo, hi)] = true) : SameOutside env.mem0 m.dmem (Span b lo hi) :=
  (hm.sameOutside_within hwf h).mono fun _ ha => span_of_lim hwf hb ha

/-- A pointer to a region's base. -/
theorem eval_base {env : Env} {r n : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, n)) :
    (Sym.ptr r 0).eval env = b := (eval_ptr hb 0).trans (BitVec.add_zero _)

theorem eval_nbytes {env : Env} {nc : BitVec 64} (h9 : env.vars 9 = 64#64) (h2 : env.vars 2 = nc) :
    nbytes.eval env = 64#64 * nc := by
  show BinOp.apply .mul .W64 (env.vars 9) (env.vars 2) = _
  rw [h9, h2]
  simp only [BinOp.apply, low_W64, ext_W64]

end

section
variable [Host] {k kf S : Nat} {C : X64.Conf} {x : Res} {nc bp v q a : BitVec 64}

theorem Held.move {d d' : DataMem} (h : Held x k nc d) (he : ∀ o, 32 ≤ o → o < 136 →
    d'.get? (x.base + BitVec.ofNat 64 o) = d.get? (x.base + BitVec.ofNat 64 o)) : Held x k nc d' :=
  allOf_of_forall fun p hp i hi => by
    have hq : W8 d (x.base + BitVec.ofNat 64 p.1) p.2 := mem_of_allOf h hp
    have hr : 32 ≤ p.1 ∧ p.1 + 8 ≤ 136 := by
      simp only [Res.words, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    have h1 := hq i hi
    rw [addr_add] at h1 ⊢
    rw [he _ (by omega) (by omega)]
    exact h1

/-- **Across a call of the C library**, which keeps the callee-saved registers and the frames. -/
theorem Mid.move {m m' : MachineData} (h : Mid x k nc bp v m)
    (hr : ∀ g, calleeSaved g = true → reg m' g = reg m g) (hdf : m'.df = false)
    (he : ∀ o, 32 ≤ o → o < 136 →
      m'.dmem.get? (x.base + BitVec.ofNat 64 o) = m.dmem.get? (x.base + BitVec.ofNat 64 o)) :
    Mid x k nc bp v m' :=
  ⟨(hr .rbx rfl).trans h.rbx, (hr .rbp rfl).trans h.rbp, (hr .r12 rfl).trans h.r12, (hr .r13 rfl).trans h.r13,
    (hr .r14 rfl).trans h.r14, (hr .r15 rfl).trans h.r15, hdf, h.held.move he⟩

/-- A GOT slot's byte is not in the frames. -/
theorem Room.got_off {d : DataMem} (h : Room x d) {l : Label} (hl : l ∈ got3) {i lo hi : Nat} (hi8 : i < 8)
    (hh : hi ≤ 136) : ¬ Span x.base lo hi (gotAddr l + BitVec.ofNat 64 i) := fun hs => by
  obtain ⟨-, hnw, hap⟩ := h.got l hl
  have h1 := hs.nat h.nw hh
  rw [toNat_off hnw hi8] at h1
  unfold Apart at hap
  omega

theorem Room.move {d d' : DataMem} (h : Room x d) (hk : Kept d d') (hg : ∀ l ∈ got3, ∀ i < 8,
    d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) : Room x d' :=
  ⟨fun i hi => hk _ (h.map i hi), h.nw, fun i hi => hk _ (h.cmap i hi), h.cnw, h.apart,
    fun l hl => ⟨(h.got l hl).1.move (hg l hl), (h.got l hl).2⟩⟩

/-- Writes to the frames keep the room. -/
theorem Room.span {d d' : DataMem} (h : Room x d) (hk : Kept d d') {lo hi : Nat} (hh : hi ≤ 136)
    (hs : SameOutside d d' (Span x.base lo hi)) : Room x d' :=
  h.move hk fun _ hl _ hi8 => hs _ (h.got_off hl hi8 hh)

/-! ## `finish_grow`'s environment -/

theorem IsFg.regions {c : Cut2} {ws : List Write} (h : IsFg c ws) {m : MachineData} :
    (envF kf c x k nc a q m).regions = fgRegions x := by
  show c.rs.map (fun p => (gF x k nc a q p.1, p.2)) = _
  rw [h.rs]
  rfl

theorem wf_fg {env : Env} (hreg : env.regions = fgRegions x) (hro : env.roRegions = [2, 3, 4])
    (hR : Room x env.mem0) : env.WFRo := by
  have e88 := toNat_off hR.nw (i := 88) (by omega)
  have n0 : NoWrap x.base 88 := by
    have := hR.nw
    unfold NoWrap at this ⊢
    omega
  have n1 : NoWrap (x.base + 88#64) 24 := NoWrap.shift hR.nw (o := 88) (n' := 24) (by omega) (by omega)
  have m0 : Mapped env.mem0 x.base 88 := fun i hi => hR.map i (by omega)
  have m1 : Mapped env.mem0 (x.base + 88#64) 24 := fun i hi => by
    rw [addr_add]
    exact hR.map _ (by omega)
  refine Env.wf_of_ro ?_ ?_
  · rw [hreg]
    refine ⟨⟨m0, n0⟩, ⟨m1, n1⟩, allOf_of_forall fun e he => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    exact ⟨(hR.got l hl).1.mapped, (hR.got l hl).2.1⟩
  · intro r r' b b' n n' hr hne h1 h2
    rw [hreg] at h1 h2
    rw [hro] at hr
    have got : ∀ j : Nat, (fgRegions x)[j + 1 + 1]? = some (b', n') →
        ∃ l ∈ got3, gotAddr l = b' ∧ 8 = n' := fun j hj => by
      have hj' : (got3.map fun l => (gotAddr l, 8))[j]? = some (b', n') := by simpa [fgRegions] using hj
      obtain ⟨l, hl, hlb⟩ := List.mem_map.mp (List.mem_of_getElem? hj')
      exact ⟨l, hl, by simpa using hlb⟩
    rcases r with _ | _ | r
    · obtain ⟨rfl, rfl⟩ : x.base = b ∧ 88 = n := by simpa [fgRegions] using h1
      rcases r' with _ | _ | r'
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ : x.base + 88#64 = b' ∧ 24 = n' := by simpa [fgRegions] using h2
        exact .inl (Nat.le_of_eq e88.symm)
      · obtain ⟨l, hl, rfl, rfl⟩ := got r' h2
        have hap := (hR.got l hl).2.2
        unfold Apart at hap ⊢
        omega
    · obtain ⟨rfl, rfl⟩ : x.base + 88#64 = b ∧ 24 = n := by simpa [fgRegions] using h1
      rcases r' with _ | _ | r'
      · obtain ⟨rfl, rfl⟩ : x.base = b' ∧ 88 = n' := by simpa [fgRegions] using h2
        exact .inr (Nat.le_of_eq e88.symm)
      · exact absurd rfl hne
      · obtain ⟨l, hl, rfl, rfl⟩ := got r' h2
        have hap := (hR.got l hl).2.2
        unfold Apart at hap ⊢
        rw [e88]
        omega
    · have hlt : r + 1 + 1 < (fgRegions x).length := (List.getElem?_eq_some_iff.mp h1).1
      have hlen : (fgRegions x).length = 5 := rfl
      exact absurd (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) hr

/-- The environment's regions are the relation's bytes. -/
theorem in_fg {env : Env} (hreg : env.regions = fgRegions x) (hro : env.roRegions = [2, 3, 4]) (hA : Acc C x)
    {r n : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, n)) (i : Nat) (hi : i < n) :
    C.Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ env.roRegions → C.Wr (b + BitVec.ofNat 64 i)) := by
  rw [hreg] at hb
  rcases r with _ | _ | r
  · obtain ⟨rfl, rfl⟩ : x.base = b ∧ 88 = n := by simpa [fgRegions] using hb
    exact (hA.frame i (by omega)).imp_right fun h _ => h
  · obtain ⟨rfl, rfl⟩ : x.base + 88#64 = b ∧ 24 = n := by simpa [fgRegions] using hb
    rw [addr_add]
    exact (hA.frame _ (by omega)).imp_right fun h _ => h
  · have hj' : (got3.map fun l => (gotAddr l, 8))[r]? = some (b, n) := by simpa [fgRegions] using hb
    have hlt : r < 3 := (List.getElem?_eq_some_iff.mp hj').1
    obtain ⟨l, hl, hlb⟩ := List.mem_map.mp (List.mem_of_getElem? hj')
    obtain ⟨rfl, rfl⟩ : gotAddr l = b ∧ 8 = n := by simpa using hlb
    refine ⟨hA.got l hl i hi, fun h => absurd ?_ h⟩
    rw [hro]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **A walk of `finish_grow`** under the relation. -/
theorem fg_run (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {c : Cut2}
    {ws : List Write} (hc : IsFg c ws) {cuts : List Nat} {lv : List Leaf}
    (hw : run ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code
      (jumpTable ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code) cuts c.i c.S = some lv)
    {st : MachineState} (hR : Room x st.data.dmem) (hA : Acc C x)
    (hpc : st.pc = Host.addrOf (kf + c.i)) (hm : Match (envF kf c x k nc a q st.data) c.S st.data)
    (hret : AllOf (fun lf => lf.stop.RetOk (envF kf c x k nc a q st.data) kf) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (envF kf c x k nc a q st.data) kf st' → Eventually C.tr R st') lv) :
    Eventually C.tr R st :=
  walk_thenR C.lift hkf hw (wf_fg hc.regions hc.ro hR) hret
    (fun _ _ _ hb i hi => (in_fg hc.regions hc.ro hA hb i hi).1)
    (fun _ _ _ hb hr i hi => (in_fg hc.regions hc.ro hA hb i hi).2 hr) hpc hm cont

theorem got_word {d : DataMem} (hR : Room x d) {l : Label} (hl : l ∈ got3) {e : BitVec 64} (he : e = gotAddr l)
    {i : Nat} (hi : i < 8) : d.get? (e + BitVec.ofNat 64 (0 + i)) = some (byteOf (Kraken.label! l).toBitVec i) := by
  rw [he, Nat.zero_add]
  exact (hR.got l hl).1 i hi

/-- **A cut of `finish_grow` holds**, given its registers and its frame's words. -/
theorem match_fg {c : Cut2} {ws : List Write} (hc : IsFg c ws) {m : MachineData} (hR : Room x m.dmem)
    (hr : AllOf (fun p : Reg64 × Sym => m.regs.get64 p.1 = p.2.eval (envF kf c x k nc a q m)) c.regs)
    (hw : AllOf (fun w : Write => w.r = 0 ∧ w.n = 8 ∧
      W8 m.dmem (x.base + BitVec.ofNat 64 w.off) (w.v.eval (envF kf c x k nc a q m))) ws) :
    Match (envF kf c x k nc a q m) c.S m := by
  have hreg : (envF kf c x k nc a q m).regions = fgRegions x := hc.regions
  have b0 : (envF kf c x k nc a q m).base 0 = x.base := Env.base_eq (n := 88) (by rw [hreg]; rfl)
  have b2 : (envF kf c x k nc a q m).base 2 = gotAddr "posix_memalign" := Env.base_eq (n := 8) (by rw [hreg]; rfl)
  have b3 : (envF kf c x k nc a q m).base 3 = gotAddr "free" := Env.base_eq (n := 8) (by rw [hreg]; rfl)
  have b4 : (envF kf c x k nc a q m).base 4 = gotAddr "memcpy" := Env.base_eq (n := 8) (by rw [hreg]; rfl)
  refine Cut2.match_of (c := c) (fun p hp => mem_of_allOf hr hp) (fun w hw' i hi => ?_) (fun p hp => ?_)
    (fun p hp => by rw [hc.aliases] at hp; cases hp) (fun p hp => by rw [hc.vregs] at hp; cases hp)
    (fun p hp => by rw [hc.bounds] at hp; cases hp)
  · rw [hc.words] at hw'
    rcases List.mem_append.mp hw' with h | h
    · obtain ⟨h1, h2, h3⟩ := mem_of_allOf hw h
      rw [h2] at hi
      have e : (envF kf c x k nc a q m).base w.r = x.base := by rw [h1]; exact b0
      show m.dmem.get? ((envF kf c x k nc a q m).base w.r + BitVec.ofNat 64 (w.off + i)) = _
      rw [e, ← addr_add]
      exact h3 i hi
    · simp only [gotW, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact got_word hR (l := "posix_memalign") (by simp [got3]) b2 hi
      · exact got_word hR (l := "free") (by simp [got3]) b3 hi
      · exact got_word hR (l := "memcpy") (by simp [got3]) b4 hi
  · rw [hc.labels] at hp
    simp only [fgLabels, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact b2
    · exact b3
    · exact b4

/-- The registers inside the function, as a cut takes them. -/
theorem Mid.regs {env : Env} {m : MachineData} (hM : Mid x k nc bp v m) (hsp : rspOf m = x.base + 8#64)
    (hreg : env.regions = fgRegions x) (h9 : env.vars 9 = 64#64) (h2 : env.vars 2 = nc) (h3 : env.vars 3 = x.ptr)
    {sb sv : Sym} (hb : sb.eval env = bp) (hv : sv.eval env = v) {l : List (Reg64 × Sym)}
    (hl : AllOf (fun p : Reg64 × Sym => m.regs.get64 p.1 = p.2.eval env) l) :
    AllOf (fun p : Reg64 × Sym => m.regs.get64 p.1 = p.2.eval env) (inRegs sb sv ++ l) :=
  have b0 : env.regions[0]? = some (x.base, 88) := by rw [hreg]; rfl
  have b1 : env.regions[1]? = some (x.base + 88#64, 24) := by rw [hreg]; rfl
  ⟨hsp.trans (eval_ptr b0 8).symm, hM.rbx.trans (eval_base b1).symm, hM.r14.trans (eval_nbytes h9 h2).symm,
    hM.r15.trans h3.symm, hM.r13, hM.rbp.trans hb.symm, hM.r12.trans hv.symm, hl⟩

/-- The frame's words, as a cut takes them. -/
theorem Held.ws {env : Env} {d : DataMem} (hh : Held x k nc d) (hv : env.vars = gF x k nc a q) {l : List Write}
    (hl : AllOf (fun w : Write => w.r = 0 ∧ w.n = 8 ∧
      W8 d (x.base + BitVec.ofNat 64 w.off) (w.v.eval env)) l) :
    AllOf (fun w : Write => w.r = 0 ∧ w.n = 8 ∧ W8 d (x.base + BitVec.ofNat 64 w.off) (w.v.eval env))
      (frameWords ++ l) := by
  obtain ⟨w80, w72, w64, w56, w48, w40, w32, -⟩ := hh
  have e : ∀ j, (Sym.var j).eval env = gF x k nc a q j := fun j => congrFun hv j
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩,
    ⟨rfl, rfl, ?_⟩, hl⟩
  · show W8 d _ ((Sym.var 16).eval env)
    rw [e]
    exact w80
  · show W8 d _ ((Sym.var 7).eval env)
    rw [e]
    exact w72
  · show W8 d _ ((Sym.var 15).eval env)
    rw [e]
    exact w64
  · show W8 d _ ((Sym.var 14).eval env)
    rw [e]
    exact w56
  · show W8 d _ ((Sym.var 13).eval env)
    rw [e]
    exact w48
  · show W8 d _ ((Sym.var 12).eval env)
    rw [e]
    exact w40
  · show W8 d _ ((Sym.var 1).eval env)
    rw [e]
    exact w32

/-- **A leaf inside `finish_grow`**, its registers checked. -/
theorem Mid.of_leaf {env : Env} {s : SState} {m : MachineData} (hm : Match env s m)
    (hreg : env.regions = fgRegions x) (hv : env.vars = gF x k nc a q) (hdf : env.df = false) {sb sv : Sym}
    (hs : midOk s sb sv = true) (hh : Held x k nc m.dmem) :
    Mid x k nc (sb.eval env) (sv.eval env) m := by
  simp only [midOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  have b1 : env.regions[1]? = some (x.base + 88#64, 24) := by rw [hreg]; rfl
  exact ⟨(hm.regs .rbx _ h1).trans (eval_base b1), hm.regs .rbp _ h2, hm.regs .r12 _ h3, hm.regs .r13 _ h4,
    (hm.regs .r14 _ h5).trans (eval_nbytes (congrFun hv 9) (congrFun hv 2)),
    (hm.regs .r15 _ h6).trans (congrFun hv 3), hm.df.trans hdf, hh⟩

/-! ## `do_reserve_and_handle`'s environment -/

/-- The regions of `do_reserve_and_handle`'s cuts. -/
@[expose] def rRegions (x : Res) : List (BitVec 64 × Nat) := [(x.base + 80#64, 56), (x.cell, 16)]

theorem IsRes.regions {c : Cut2} {ws : List Write} (h : IsRes c ws) {len add t p : BitVec 64} {m : MachineData} :
    (envR k c x len add nc t p m).regions = rRegions x := by
  show c.rs.map (fun e => (gR x len add nc t p e.1, e.2)) = _
  rw [h.rs]
  rfl

theorem wf_r {env : Env} (hreg : env.regions = rRegions x) (hR : Room x env.mem0) : env.WFRo := by
  have e80 := toNat_off hR.nw (i := 80) (by omega)
  have hap := hR.apart
  unfold Apart at hap
  have n0 : NoWrap (x.base + 80#64) 56 := NoWrap.shift hR.nw (o := 80) (n' := 56) (by omega) (by omega)
  have m0 : Mapped env.mem0 (x.base + 80#64) 56 := fun i hi => by
    rw [addr_add]
    exact hR.map _ (by omega)
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨⟨m0, n0⟩, ⟨hR.cmap, hR.cnw⟩, trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  rcases r with _ | _ | r
  · obtain ⟨rfl, rfl⟩ : x.base + 80#64 = b ∧ 56 = n := by simpa [rRegions] using h1
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · obtain ⟨rfl, rfl⟩ : x.cell = b' ∧ 16 = n' := by simpa [rRegions] using h2
      unfold Apart
      rw [e80]
      omega
    · simp [rRegions] at h2
  · obtain ⟨rfl, rfl⟩ : x.cell = b ∧ 16 = n := by simpa [rRegions] using h1
    rcases r' with _ | _ | r'
    · obtain ⟨rfl, rfl⟩ : x.base + 80#64 = b' ∧ 56 = n' := by simpa [rRegions] using h2
      unfold Apart
      rw [e80]
      omega
    · exact absurd rfl hne
    · simp [rRegions] at h2
  · simp [rRegions] at h1

theorem in_r {env : Env} (hreg : env.regions = rRegions x) (hA : Acc C x) {r n : Nat} {b : BitVec 64}
    (hb : env.regions[r]? = some (b, n)) (i : Nat) (hi : i < n) :
    C.Rd (b + BitVec.ofNat 64 i) ∧ C.Wr (b + BitVec.ofNat 64 i) := by
  rw [hreg] at hb
  rcases r with _ | _ | r
  · obtain ⟨rfl, rfl⟩ : x.base + 80#64 = b ∧ 56 = n := by simpa [rRegions] using hb
    rw [addr_add]
    exact hA.frame _ (by omega)
  · obtain ⟨rfl, rfl⟩ : x.cell = b ∧ 16 = n := by simpa [rRegions] using hb
    exact hA.cell i hi
  · simp [rRegions] at hb

/-- **A walk of `do_reserve_and_handle`** under the relation. -/
theorem r_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k) {c : Cut2} {ws : List Write}
    (hc : IsRes c ws) {cuts : List Nat} {lv : List Leaf}
    (hw : run ProverX64V3Clmul.Std.AllocGlobal2.code (jumpTable ProverX64V3Clmul.Std.AllocGlobal2.code) cuts c.i c.S =
      some lv) {len add t p : BitVec 64} {st : MachineState} (hR : Room x st.data.dmem) (hA : Acc C x)
    (hpc : st.pc = Host.addrOf (k + c.i)) (hm : Match (envR k c x len add nc t p st.data) c.S st.data)
    (hret : AllOf (fun lf => lf.stop.RetOk (envR k c x len add nc t p st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (envR k c x len add nc t p st.data) k st' → Eventually C.tr R st') lv) :
    Eventually C.tr R st :=
  walk_thenR C.lift hk hw (wf_r hc.regions hR) hret (fun _ _ _ hb i hi => (in_r hc.regions hA hb i hi).1)
    (fun _ _ _ hb _ i hi => (in_r hc.regions hA hb i hi).2) hpc hm cont

/-- **A cut of `do_reserve_and_handle` holds**, given its registers and its frame's words. -/
theorem match_r {c : Cut2} {ws : List Write} (hc : IsRes c ws) {len add t p : BitVec 64} {m : MachineData}
    (hr : AllOf (fun e : Reg64 × Sym => m.regs.get64 e.1 = e.2.eval (envR k c x len add nc t p m)) c.regs)
    (hw : AllOf (fun w : Write => w.r = 0 ∧ w.n = 8 ∧
      W8 m.dmem (x.base + BitVec.ofNat 64 (80 + w.off)) (w.v.eval (envR k c x len add nc t p m))) ws) :
    Match (envR k c x len add nc t p m) c.S m := by
  have hreg : (envR k c x len add nc t p m).regions = rRegions x := hc.regions
  have b0 : (envR k c x len add nc t p m).base 0 = x.base + 80#64 := Env.base_eq (n := 56) (by rw [hreg]; rfl)
  refine Cut2.match_of (c := c) (fun e he => mem_of_allOf hr he) (fun w hw' i hi => ?_)
    (fun e he => by rw [hc.labels] at he; cases he) (fun e he => by rw [hc.aliases] at he; cases he)
    (fun e he => by rw [hc.vregs] at he; cases he) (fun e he => by rw [hc.bounds] at he; cases he)
  rw [hc.words] at hw'
  obtain ⟨h1, h2, h3⟩ := mem_of_allOf hw hw'
  rw [h2] at hi
  have e : (envR k c x len add nc t p m).base w.r = x.base + 80#64 := by rw [h1]; exact b0
  show m.dmem.get? ((envR k c x len add nc t p m).base w.r + BitVec.ofNat 64 (w.off + i)) = _
  have h4 := h3 i hi
  rw [addr_add] at h4
  rw [e, addr_add, ← Nat.add_assoc]
  exact h4

/-! ## The end: `finish_grow`'s return and what follows -/

/-- **A return of `finish_grow`**: its result, where the leaf writes the frames below the caller's words only. -/
theorem ret_leaf {env : Env} {s : SState} {st : MachineState} (hm : Match env s st.data)
    (hreg : env.regions = fgRegions x) (hv : env.vars = gF x k nc a q) (hdf : env.df = false) {t : Nat} {sv : Sym}
    (hs : retRegs s t sv = true) {lo : Nat} (hso : SameOutside env.mem0 st.data.dmem (Span x.base lo 112))
    (hpc : st.pc = Int64.ofBitVec ((Sym.var 16).eval env))
    (w112 : W8 env.mem0 (x.base + 112#64) (x.sv .rbx)) (w120 : W8 env.mem0 (x.base + 120#64) (x.sv .r14))
    (w128 : W8 env.mem0 (x.base + 128#64) x.ret) :
    Back x k nc (BitVec.ofNat 64 t) (sv.eval env) st := by
  simp only [retRegs, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h9⟩ := hs
  have b0 : env.regions[0]? = some (x.base, 88) := by rw [hreg]; rfl
  have b1 : env.regions[1]? = some (x.base + 88#64, 24) := by rw [hreg]; rfl
  have hk : ∀ o, 112 ≤ o → o < 136 →
      st.data.dmem.get? (x.base + BitVec.ofNat 64 o) = env.mem0.get? (x.base + BitVec.ofNat 64 o) :=
    fun o h h' => hso _ (not_span (.inr h) (by omega) (by omega))
  obtain ⟨w0, w8, -⟩ := words_at hm b1 h9
  have up : ∀ {o : Nat} {w : BitVec 64}, 112 ≤ o → o + 8 ≤ 136 → W8 env.mem0 (x.base + BitVec.ofNat 64 o) w →
      W8 st.data.dmem (x.base + BitVec.ofNat 64 o) w := fun h h' hw i hi => by
    have := hw i hi
    rw [addr_add] at this ⊢
    rw [hk _ (by omega) (by omega)]
    exact this
  refine ⟨?_, (hm.regs .rsp _ h1).trans (eval_ptr b0 88), (hm.regs .rbx _ h2).trans (congrFun hv 1),
    (hm.regs .r14 _ h6).trans (congrFun hv 14), (hm.regs .rbp _ h3).trans (congrFun hv 7),
    (hm.regs .r12 _ h4).trans (congrFun hv 12), (hm.regs .r13 _ h5).trans (congrFun hv 13),
    (hm.regs .r15 _ h7).trans (congrFun hv 15), hm.df.trans hdf, up (by omega) (by omega) w128,
    up (by omega) (by omega) w120, up (by omega) (by omega) w112, ?_, ?_⟩
  · rw [hpc, show (Sym.var 16).eval env = ra k from congrFun hv 16]
    exact Int64.ofBitVec_toBitVec _
  · have h : W8 st.data.dmem (x.base + 88#64 + 0#64) (BitVec.ofNat 64 t) := w0
    rw [BitVec.add_zero] at h
    exact h
  · have h : W8 st.data.dmem (x.base + 88#64 + 8#64) (sv.eval env) := w8
    rw [addr_add] at h
    exact h

/-- A return leaf that writes the result only. -/
theorem ret_same {env : Env} {s : SState} {st : MachineState} (hm : Match env s st.data) (hwf : env.WFRo)
    (hreg : env.regions = fgRegions x) {t : Nat} {sv : Sym} (hs : retOk s t sv = true) :
    retRegs s t sv = true ∧ SameOutside env.mem0 st.data.dmem (Span x.base 88 112) := by
  have b1 : env.regions[1]? = some (x.base + 88#64, 24) := by rw [hreg]; rfl
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
  exact ⟨h1, (same_of_leaf hm hwf b1 h2).mono fun _ h => h.shift (j := 88)⟩

/-- **After `finish_grow`**: the return with the new capacity and block, or `handle_error`. -/
theorem post_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k) {st : MachineState}
    {t p : BitVec 64} (hR : Room x st.data.dmem) (hA : Acc C x) (hB : Back x k nc t p st) :
    Eventually C.tr (fun s => (t ≠ 1#64 ∧ Done x nc p st.data.dmem s) ∨
      (t ≠ 0#64 ∧ AtHandleError s ∧ reg s.data .rdi = p)) st := by
  have hreg : (envR k postR x 0 0 nc t p st.data).regions = rRegions x := isPostR.regions
  have hwf : (envR k postR x 0 0 nc t p st.data).WFRo := wf_r hreg hR
  have b0 : (envR k postR x 0 0 nc t p st.data).regions[0]? = some (x.base + 80#64, 56) := by rw [hreg]; rfl
  have b1 : (envR k postR x 0 0 nc t p st.data).regions[1]? = some (x.cell, 16) := by rw [hreg]; rfl
  have hsp : rspOf st.data = x.base + 80#64 + BitVec.ofNat 64 8 := by
    rw [addr_add]
    exact hB.rsp
  have hm : Match (envR k postR x 0 0 nc t p st.data) postR.S st.data :=
    match_r isPostR ⟨hsp.trans (eval_ptr b0 8).symm, hB.rbx.trans (eval_base b1).symm, hB.r14, hB.rbp, hB.r12, hB.r13,
      hB.r15, trivial⟩ ⟨⟨rfl, rfl, hB.w128⟩, ⟨rfl, rfl, hB.w120⟩, ⟨rfl, rfl, hB.w112⟩, ⟨rfl, rfl, hB.w88⟩,
      ⟨rfl, rfl, hB.w96⟩, trivial⟩
  refine r_run hk isPostR wPostR hR hA hB.pc hm ⟨rfl, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · -- the error
    rintro s ⟨hm', hc, hpc⟩
    refine .done _ (.inr ⟨fun h0 => ?_, hpc.1, hm'.regs .rdi (.var 22) rfl⟩)
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        (envR k postR x 0 0 nc t p st.data) = true := hc.1
    have hv : (envR k postR x 0 0 nc t p st.data).vars 21 = 0#64 := h0
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  · rintro s ⟨hm', hc, hpc⟩
    refine .done _ (.inl ⟨fun h1 => ?_, ?_⟩)
    · have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
          (envR k postR x 0 0 nc t p st.data) = false := hc.1
      have hv : (envR k postR x 0 0 nc t p st.data).vars 21 = 1#64 := h1
      simp only [SBool.eval, Sym.eval, hv] at hc1
      revert hc1
      decide
    · obtain ⟨w0, w8, -⟩ := words_at hm' b1 (l := [(0, .var 20), (8, .var 22)]) (by decide +kernel)
      refine ⟨hpc, ?_, fun g hg => ?_, hm'.df.trans hB.df, ?_, w8, hm'.kept_ro hwf, ?_⟩
      · have h := (hm'.regs .rsp (.ptr 0 56) rfl).trans (eval_ptr b0 56)
        rw [addr_add] at h
        exact h
      · have hg' := calleeSaved_mem hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hm'.regs .rbx (.var 1) rfl
        · exact hm'.regs .rbp (.var 7) rfl
        · exact hm'.regs .r12 (.var 12) rfl
        · exact hm'.regs .r13 (.var 13) rfl
        · exact hm'.regs .r14 (.var 14) rfl
        · exact hm'.regs .r15 (.var 15) rfl
      · have h : W8 s.data.dmem (x.cell + 0#64) nc := w0
        rw [BitVec.add_zero] at h
        exact h
      · exact (same_of_leaf hm' hwf b1 (lo := 0) (hi := 16) (by decide +kernel)).mono fun _ h => .inr h

/-- **From a return leaf of `finish_grow`** that gave the block, to the return of `do_reserve_and_handle`. -/
theorem end_ok (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k) {env : Env} {s : SState}
    {st : MachineState} (hm : Match env s st.data) (hreg : env.regions = fgRegions x)
    (hro : env.roRegions = [2, 3, 4]) (hv : env.vars = gF x k nc a q) (hdf : env.df = false) {sv : Sym}
    (hs : retOk s 0 sv = true) (hpc : st.pc = Int64.ofBitVec ((Sym.var 16).eval env)) (hh : Held x k nc env.mem0)
    (hR : Room x env.mem0) (hA : Acc C x) : Eventually C.tr (Done x nc (sv.eval env) env.mem0) st := by
  have hwf := wf_fg hreg hro hR
  obtain ⟨-, -, -, -, -, -, -, w112, w120, w128, -⟩ := hh
  obtain ⟨hs1, hso⟩ := ret_same hm hwf hreg hs
  have hB := ret_leaf hm hreg hv hdf hs1 hso hpc w112 w120 w128
  have hk1 := hm.kept_ro hwf
  refine (post_run hk (hR.span hk1 (by omega) hso) hA hB).monoR fun s2 h => ?_
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact ⟨h.pc, h.rsp, h.sv, h.df, h.cap, h.ptr, fun a ha => h.kept a (hk1 a ha),
      fun a ha => (h.same a ha).trans (hso a fun h' => ha (.inl h'))⟩
  · exact absurd rfl h

/-- **From a return leaf of `finish_grow`** with its error, to `handle_error` with the error's first word in RDI. -/
theorem end_fail (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k) {env : Env} {s : SState}
    {st : MachineState} (hm : Match env s st.data) (hreg : env.regions = fgRegions x)
    (hro : env.roRegions = [2, 3, 4]) (hv : env.vars = gF x k nc a q) (hdf : env.df = false) {sv : Sym}
    (hs : retOk s 1 sv = true) (hpc : st.pc = Int64.ofBitVec ((Sym.var 16).eval env)) (hh : Held x k nc env.mem0)
    (hR : Room x env.mem0) (hA : Acc C x) :
    Eventually C.tr (fun s => AtHandleError s ∧ reg s.data .rdi = sv.eval env) st := by
  have hwf := wf_fg hreg hro hR
  obtain ⟨-, -, -, -, -, -, -, w112, w120, w128, -⟩ := hh
  obtain ⟨hs1, hso⟩ := ret_same hm hwf hreg hs
  have hB := ret_leaf hm hreg hv hdf hs1 hso hpc w112 w120 w128
  refine (post_run hk (hR.span (hm.kept_ro hwf) (by omega) hso) hA hB).monoR fun s2 h => ?_
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd rfl h
  · exact h

/-! ## The pieces from a return of the C library -/

/-- **From the return of `free` to the return of `do_reserve_and_handle`**, with the new capacity and block. -/
theorem finish_old (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf (kf + 80)) (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 q st.data) (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr (Done x nc q st.data.dmem) st := by
  have hreg : (envF kf freed x k nc 0 q st.data).regions = fgRegions x := isFreed.regions
  have hr := hM.regs hsp hreg rfl rfl rfl (sb := .var 8) (sv := .var 31) rfl rfl (l := []) trivial
  have hw := hM.held.ws (env := envF kf freed x k nc 0 q st.data) rfl (l := []) trivial
  rw [List.append_nil] at hr hw
  refine fg_run hkf isFreed wFreed hR hA hpc (match_fg isFreed hR hr hw) ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro s ⟨hm', -, hpc'⟩
  exact end_ok hk hm' hreg rfl rfl hM.df (sv := .var 31) (by decide +kernel) hpc' hM.held hR hA

/-- What `posix_memalign` left at its out word, if the caller does not know it. -/
theorem word_at_tmp {d : DataMem} (hR : Room x d) : ∃ q, W8 d (x.base + 16#64) q :=
  ⟨word d (x.base + 16#64), fun _ hi => get?_of_word (hR.map.shift (o := 16) (n' := 8) (by omega)) hi⟩

/-- The cut after `posix_memalign` for the capacity 0. -/
theorem newRet_match {st : MachineState} (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 (x.sv .r12) st.data) (htmp : W8 st.data.dmem (x.base + 16#64) q)
    (hR : Room x st.data.dmem) :
    Match (envF kf newRet x k nc (reg st.data .rax) q st.data) newRet.S st.data :=
  match_fg isNewRet hR
    (hM.regs hsp isNewRet.regions rfl rfl rfl (sb := .var 8) (sv := .var 12) rfl rfl (l := [(.rax, .var 30)])
      ⟨rfl, trivial⟩)
    (hM.held.ws rfl (l := [tmpW]) ⟨⟨rfl, rfl, htmp⟩, trivial⟩)

/-- The cut after `posix_memalign` for a capacity that is not 0. -/
theorem oldRet_match {st : MachineState} (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 64#64 st.data) (htmp : W8 st.data.dmem (x.base + 16#64) q)
    (hcap : W8 st.data.dmem (x.base + 24#64) x.cap) (hR : Room x st.data.dmem) :
    Match (envF kf oldRet x k nc (reg st.data .rax) q st.data) oldRet.S st.data :=
  match_fg isOldRet hR
    (hM.regs hsp isOldRet.regions rfl rfl rfl (sb := .var 8) (sv := .var 9) rfl rfl (l := [(.rax, .var 30)])
      ⟨rfl, trivial⟩)
    (hM.held.ws rfl (l := [tmpW, capW]) ⟨⟨rfl, rfl, htmp⟩, ⟨rfl, rfl, hcap⟩, trivial⟩)

/-- **From the return of `posix_memalign` with the block `q`, for the old capacity 0**, to the return of
`do_reserve_and_handle`. -/
theorem finish_new (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf (kf + 98)) (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 (x.sv .r12) st.data) (htmp : W8 st.data.dmem (x.base + 16#64) q)
    (h0 : (reg st.data .rax).setWidth 32 = 0#32) (hq : q ≠ 0#64) (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr (Done x nc q st.data.dmem) st := by
  have hreg : (envF kf newRet x k nc (reg st.data .rax) q st.data).regions = fgRegions x := isNewRet.regions
  refine fg_run hkf isNewRet wNewRet hR hA hpc (newRet_match hsp hM htmp hR) ⟨trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, trivial⟩
  · rintro s ⟨hm', -, hpc'⟩
    exact end_ok hk hm' hreg rfl rfl hM.df (sv := .var 31) (by decide +kernel) hpc' hM.held hR hA
  · -- the word is not zero
    rintro s ⟨-, hc, -⟩
    exfalso
    have hz : (cZero (.var 31)).eval (envF kf newRet x k nc (reg st.data .rax) q st.data) = true := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at this
      exact this
    exact hq (of_decide_eq_true (cZero_spec hz).symm)
  · -- the result is zero
    rintro s ⟨-, hc, -⟩
    exact absurd h0 (of_decide_eq_false (cEax_spec hc.1).symm)

/-- From the return of `posix_memalign` without a block, for the old capacity 0, to `handle_error` with the alignment in
RDI. -/
private theorem err_new (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf (kf + 98)) (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 (x.sv .r12) st.data) (h0 : (reg st.data .rax).setWidth 32 ≠ 0#32)
    (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr (fun s => AtHandleError s ∧ reg s.data .rdi = 64#64) st := by
  obtain ⟨q, htmp⟩ := word_at_tmp hR
  have hreg : (envF kf newRet x k nc (reg st.data .rax) q st.data).regions = fgRegions x := isNewRet.regions
  refine fg_run hkf isNewRet wNewRet hR hA hpc (newRet_match hsp hM htmp hR) ⟨trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, trivial⟩
  · rintro s ⟨-, hc, -⟩
    exact absurd (of_decide_eq_true (cEax_spec hc.2.1).symm) h0
  · rintro s ⟨-, hc, -⟩
    exact absurd (of_decide_eq_true (cEax_spec hc.2.1).symm) h0
  · rintro s ⟨hm', -, hpc'⟩
    exact end_fail hk hm' hreg rfl rfl hM.df (sv := .var 8) (by decide +kernel) hpc' hM.held hR hA

/-- From the return of `posix_memalign` without a block, for an old capacity that is not 0, to `handle_error` with the
alignment in RDI. -/
private theorem err_old (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf (kf + 66)) (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 64#64 st.data) (hcap : W8 st.data.dmem (x.base + 24#64) x.cap)
    (h0 : (reg st.data .rax).setWidth 32 ≠ 0#32) (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr (fun s => AtHandleError s ∧ reg s.data .rdi = 64#64) st := by
  obtain ⟨q, htmp⟩ := word_at_tmp hR
  have hreg : (envF kf oldRet x k nc (reg st.data .rax) q st.data).regions = fgRegions x := isOldRet.regions
  refine fg_run hkf isOldRet wOldRet hR hA hpc (oldRet_match hsp hM htmp hcap hR) ⟨trivial, rfl, trivial⟩
    ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm', -, hpc'⟩
    exact end_fail hk hm' hreg rfl rfl hM.df (sv := .var 8) (by decide +kernel) hpc' hM.held hR hA
  · rintro s ⟨-, hc, -⟩
    exfalso
    have hp : cPosOk.eval (envF kf oldRet x k nc (reg st.data .rax) q st.data) = true := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_false'] at this
      exact this
    exact h0 (of_decide_eq_true (cPosOk_spec hp).symm).1

/-- **From the return of `posix_memalign` without a block, for the old capacity 0**, to `handle_error`. -/
theorem fail_new (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf (kf + 98)) (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 (x.sv .r12) st.data) (h0 : (reg st.data .rax).setWidth 32 ≠ 0#32)
    (hR : Room x st.data.dmem) (hA : Acc C x) : Eventually C.tr AtHandleError st :=
  (err_new hk hkf hpc hsp hM h0 hR hA).monoR fun _ h => h.1

/-- **From the return of `posix_memalign` without a block, for an old capacity that is not 0**, to `handle_error`. The
old lines are neither copied nor freed. -/
theorem fail_old (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf (kf + 66)) (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 64#64 st.data) (hcap : W8 st.data.dmem (x.base + 24#64) x.cap)
    (h0 : (reg st.data .rax).setWidth 32 ≠ 0#32) (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr AtHandleError st :=
  (err_old hk hkf hpc hsp hM hcap h0 hR hA).monoR fun _ h => h.1

/-- **Each of the growth's calls ends the process when it fails.** -/
theorem growCalls_exits : AllocExits (growCalls kf) := fun s hs st h hr => by
  simp only [growCalls, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact FailStop.alloc h

/-- The stops of a claim that grows its scratch name the allocation stops, for each cause of a refused request. -/
theorem growCause {kf : Nat} : ProverAsm.Runtime.CauseStops (fun short => @ClaimStop (Host.because short) (@growCalls (Host.because short) kf)) (ClaimStop (growCalls kf)) :=
  .claim (calls := fun h => @growCalls h kf) (fun h => @growCalls_exits h kf) fun _ hs =>
    .cons ⟨rfl, fun _ h => h, fun _ h => ⟨h.1, h.2.1, hs h.2.2⟩⟩ (.cons ⟨rfl, fun _ h => h, fun _ h => ⟨h.1, h.2.1, hs h.2.2⟩⟩ .nil)

/-- The relation `C` with the machine's own confined steps only. -/
private def steps (C : X64.Conf) : X64.Conf := { C with tr := step1Acc C.Rd C.Wr Host.exe, lift := fun _ _ h => .single h }

/-- A run of `C`'s own steps to `handle_error` with the alignment in RDI, from a refused request at directive `i`. -/
private theorem null_of {i : Nat} (hi : i = 98 ∨ i = 66) {st : MachineState} (hpc : st.pc = Host.addrOf (kf + i))
    (h0 : (reg st.data .rax).setWidth 32 ≠ 0#32) (href : Host.refuses)
    (h : Eventually (steps C).tr (fun s => AtHandleError s ∧ reg s.data .rdi = 64#64) st) :
    Eventually C.tr (ClaimNull (growCalls kf)) st :=
  Eventually.of_lift C.lift ((eventually_reachesAcc h).monoR fun _ ⟨⟨h1, h2⟩, hr⟩ =>
    ⟨⟨"posix_memalign", Host.addrOf (kf + i), fun v => v.setWidth 32 ≠ 0, VecExit, fun _ _ => True⟩, by
      rcases hi with rfl | rfl <;> simp [growCalls], st, hpc, h0, hr, ⟨h1, by rw [h2]; decide, href⟩, href⟩)

/-- **From the return of `posix_memalign` without a block, for the old capacity 0**, to the stop that names this call. -/
theorem null_new (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf (kf + 98)) (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 (x.sv .r12) st.data) (h0 : (reg st.data .rax).setWidth 32 ≠ 0#32)
    (hR : Room x st.data.dmem) (hA : Acc C x) (href : Host.refuses) : Eventually C.tr (ClaimNull (growCalls kf)) st :=
  null_of (.inl rfl) hpc h0 href (err_new (C := steps C) hk hkf hpc hsp hM h0 hR ⟨hA.al, hA.frame, hA.cell, hA.got⟩)

/-- **From the return of `posix_memalign` without a block, for an old capacity that is not 0**, to the stop that names
this call. -/
theorem null_old (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf (kf + 66)) (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 64#64 st.data) (hcap : W8 st.data.dmem (x.base + 24#64) x.cap)
    (h0 : (reg st.data .rax).setWidth 32 ≠ 0#32) (hR : Room x st.data.dmem) (hA : Acc C x) (href : Host.refuses) :
    Eventually C.tr (ClaimNull (growCalls kf)) st :=
  null_of (.inr rfl) hpc h0 href (err_old (C := steps C) hk hkf hpc hsp hM hcap h0 hR ⟨hA.al, hA.frame, hA.cell, hA.got⟩)

omit [Host] in
/-- An address `o` bytes above `base` is not in the `S` bytes below it. -/
theorem above_stack {b : BitVec 64} {S n o : Nat} (hS : S ≤ b.toNat) (hn : NoWrap b n) (ho : o < n) :
    ¬ InRange (b - BitVec.ofNat 64 S) S (b + BitVec.ofNat 64 o) := by
  have e1 := rsp_sub hS
  have hb := b.isLt
  rw [inRange_iff (by rw [e1]; omega), e1, toNat_off hn ho]
  omega

/-- **From the return of `posix_memalign` with the block `q`, for an old capacity that is not 0**, to the entry of
`free` of the old lines. The run calls `memcpy` for the old lines. -/
theorem regrow (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hcpy : MemcpyR C S)
    {st : MachineState} (hpc : st.pc = Host.addrOf (kf + 66)) (hsp : rspOf st.data = x.base + 8#64)
    (hM : Mid x k nc 64#64 64#64 st.data) (hcap : W8 st.data.dmem (x.base + 24#64) x.cap)
    (htmp : W8 st.data.dmem (x.base + 16#64) q) (h0 : (reg st.data .rax).setWidth 32 = 0#32) (hq : q ≠ 0#64)
    (hO : Copy C x S q st.data.dmem) (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr (AtFree x k kf S nc q st.data.dmem) st := by
  have hreg : (envF kf oldRet x k nc (reg st.data .rax) q st.data).regions = fgRegions x := isOldRet.regions
  have hwf : (envF kf oldRet x k nc (reg st.data .rax) q st.data).WFRo := wf_fg hreg rfl hR
  have b0 : (envF kf oldRet x k nc (reg st.data .rax) q st.data).regions[0]? = some (x.base, 88) := by
    rw [hreg]; rfl
  have hnw := hR.nw
  have hS := hO.room
  have eS := rsp_sub hS
  have hsize := hO.size
  -- the frames' offsets from the new block and from the stack below
  have offq : ∀ o < 136, ¬ InRange q x.old (x.base + BitVec.ofNat 64 o) := fun o ho h => by
    have hap := hO.newOff
    rw [inRange_nat hO.newNw, toNat_off hnw ho] at h
    unfold Apart at hap
    rw [eS] at hap
    omega
  -- the return address's bytes are among the stack's
  have low8 : ∀ a, Span x.base 0 8 a → InRange (x.base - BitVec.ofNat 64 S) (S + 8) a := fun a ha => by
    have h1 := ha.nat hnw (by omega)
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [eS]; omega), eS]
    omega
  refine fg_run hkf isOldRet wOldRet hR hA hpc (oldRet_match hsp hM htmp hcap hR) ⟨trivial, rfl, trivial⟩
    ⟨?_, ?_, trivial⟩
  · rintro s ⟨-, hc, -⟩
    exfalso
    have hp : cPosOk.eval (envF kf oldRet x k nc (reg st.data .rax) q st.data) = false := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at this
      exact this
    exact of_decide_eq_false (cPosOk_spec hp).symm ⟨h0, hq⟩
  rintro s1 ⟨hm1, -, hpc1⟩
  have hk1 : Kept st.data.dmem s1.data.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st.data.dmem s1.data.dmem (Span x.base 0 8) :=
    same_of_leaf hm1 hwf b0 (by decide +kernel)
  have hR1 := hR.span hk1 (by omega) hs1
  have hM1 : Mid x k nc 64#64 q s1.data :=
    Mid.of_leaf hm1 hreg rfl hM.df (sb := .var 8) (sv := .var 31) (by decide +kernel)
      (hM.held.move fun o h h' => hs1 _ (not_span (.inr (by omega)) (by omega) (by omega)))
  have hsp1 : rspOf s1.data = x.base := (hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_base b0)
  have hdi1 : reg s1.data .rdi = q := hm1.regs .rdi (.var 31) rfl
  have hsi1 : reg s1.data .rsi = x.ptr := hm1.regs .rsi (.var 3) rfl
  have hdx1 : (reg s1.data .rdx).toNat = x.old := by
    have e : reg s1.data .rdx = 64#64 * x.cap := by
      refine (hm1.regs .rdx (.bin .mul .W64 (.var 9) (.var 4)) rfl).trans ?_
      show BinOp.apply .mul .W64 (64#64) x.cap = _
      simp only [BinOp.apply, low_W64, ext_W64]
    rw [e, BitVec.toNat_mul]
    show 64 * x.cap.toNat % 2 ^ 64 = 64 * x.cap.toNat
    unfold Res.old at hsize
    exact Nat.mod_eq_of_lt (by omega)
  have hst1 : StackOk s1.data S := by
    unfold StackOk
    rw [hsp1]
    unfold NoWrap at hnw
    exact ⟨hS, by omega, fun i hi => hk1 _ (hO.stack i hi)⟩
  have hst0 : StackOk s1.data 0 := by
    unfold StackOk
    rw [hsp1]
    unfold NoWrap at hnw
    refine ⟨Nat.zero_le _, by omega, fun i hi => ?_⟩
    rw [show x.base - BitVec.ofNat 64 0 = x.base from BitVec.sub_zero _]
    exact hR1.map i (by omega)
  have hpre : MemcpyPre s1.data := by
    refine ⟨hst0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdi1, hdx1]
      exact fun i hi => hk1 _ (hO.new i hi)
    · rw [hsi1, hdx1]
      exact fun i hi => hk1 _ (hO.old i hi)
    · rw [hdi1, hdx1]
      exact hO.newNw
    · rw [hsi1, hdx1]
      exact hO.oldNw
    · rw [hdi1, hsi1, hdx1]
      exact hO.apart
    · rw [hdi1, hdx1, hsp1]
      have hap := hO.newOff
      unfold Apart at hap ⊢
      rw [eS] at hap
      omega
  -- `memcpy`
  refine call_leafR hpc1 hcpy ⟨hpre, hst1, (.of (by rw [hsp1]; exact hA.al) hM1.df), fun a ha => ?_, fun a ha => ?_⟩ ?_
  · rw [hsi1, hdx1] at ha
    unfold scratchRet at ha
    rw [hsp1] at ha
    exact hO.rd a ha
  · rw [hdi1, hdx1] at ha
    unfold scratchRet at ha
    rw [hsp1] at ha
    exact hO.wr a ha
  rintro s2 hpc2 hsp2 ⟨⟨⟨d, ⟨-, hby, hsoq, hsv⟩, hsos0⟩, hk2⟩, hdf2⟩
  rw [hdi1, hsi1, hdx1] at hby
  rw [hdi1, hdx1] at hsoq
  rw [hsp1] at hsp2
  have hsos : SameOutside d s2.data.dmem (InRange (x.base - BitVec.ofNat 64 S) S) := fun a ha =>
    hsos0 a fun h => ha (by
      unfold scratch at h
      rw [hsp1] at h
      exact h)
  have hso2 : SameOutside s1.data.dmem s2.data.dmem fun a =>
      InRange (x.base - BitVec.ofNat 64 S) S a ∨ InRange q x.old a := fun a ha =>
    (hsos a fun h => ha (.inl h)).trans (hsoq a fun h => ha (.inr h))
  have hfr : ∀ o < 136, s2.data.dmem.get? (x.base + BitVec.ofNat 64 o) =
      s1.data.dmem.get? (x.base + BitVec.ofNat 64 o) := fun o ho =>
    hso2 _ fun h => h.elim (above_stack hS hnw ho) (offq o ho)
  have hM2 : Mid x k nc 64#64 q s2.data := hM1.move (fun g hg => hsv.1 g hg) hdf2 fun o _ h' => hfr o h'
  have hR2 : Room x s2.data.dmem := hR1.move hk2 fun l hl i hi => hso2 _ fun h =>
    hO.got _ h.symm l (List.Sublist.subset (show got3.Sublist runtimeSyms by decide) hl) i hi (BarFix.self _)
  -- to the call of `free`
  have hreg2 : (envF kf copied x k nc 0 q s2.data).regions = fgRegions x := isCopied.regions
  have hwf2 : (envF kf copied x k nc 0 q s2.data).WFRo := wf_fg hreg2 rfl hR2
  have b02 : (envF kf copied x k nc 0 q s2.data).regions[0]? = some (x.base, 88) := by rw [hreg2]; rfl
  have hr := hM2.regs hsp2 hreg2 rfl rfl rfl (sb := .var 8) (sv := .var 31) rfl rfl (l := []) trivial
  have hw := hM2.held.ws (env := envF kf copied x k nc 0 q s2.data) rfl (l := []) trivial
  rw [List.append_nil] at hr hw
  refine fg_run hkf isCopied wCopied hR2 hA hpc2 (match_fg isCopied hR2 hr hw) ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  rintro s3 ⟨hm3, -, hpc3⟩
  have hk3 : Kept s2.data.dmem s3.data.dmem := hm3.kept_ro hwf2
  have hs3 : SameOutside s2.data.dmem s3.data.dmem (Span x.base 0 8) :=
    same_of_leaf hm3 hwf2 b02 (by decide +kernel)
  have hM3 : Mid x k nc 64#64 q s3.data :=
    Mid.of_leaf hm3 hreg2 rfl hM2.df (sb := .var 8) (sv := .var 31) (by decide +kernel)
      (hM2.held.move fun o h h' => hs3 _ (not_span (.inr (by omega)) (by omega) (by omega)))
  -- the old lines were not written
  have hold : NativeRustcX64.bytesOf s1.data.dmem x.ptr x.old = NativeRustcX64.bytesOf st.data.dmem x.ptr x.old := by
    unfold NativeRustcX64.bytesOf
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have e : s1.data.dmem.get? (x.ptr + BitVec.ofNat 64 i) = st.data.dmem.get? (x.ptr + BitVec.ofNat 64 i) :=
      hs1 _ fun h => by
        have h1 := h.nat hnw (by omega)
        have hap := hO.oldOff
        rw [toNat_off hO.oldNw hi'] at h1
        unfold Apart at hap
        omega
    rw [e]
  refine .done _ ⟨hpc3.1, hpc3.2, (hm3.regs .rsp (.ptr 0 0) rfl).trans (eval_base b02), hm3.regs .rdi (.var 3) rfl, hM3,
    fun i hi => ?_, fun a ha => hk3 a (hk2 a (hk1 a ha)), fun a ha => ?_⟩
  · -- the new block holds them
    have hi' : i < x.old := by
      simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi
    have hap := hO.newOff
    unfold Apart at hap
    rw [eS] at hap
    have e3 : s3.data.dmem.get? (q + BitVec.ofNat 64 i) = s2.data.dmem.get? (q + BitVec.ofNat 64 i) :=
      hs3 _ fun h => by
        have h1 := h.nat hnw (by omega)
        rw [toNat_off hO.newNw hi'] at h1
        omega
    have e2 : s2.data.dmem.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i) :=
      hsos _ fun h => by
        rw [inRange_iff (by rw [eS]; have := x.base.isLt; omega), eS, toNat_off hO.newNw hi'] at h
        omega
    rw [e3, e2]
    rw [hold] at hby
    exact hby i hi
  · have h1 : ¬ Span x.base 0 8 a := fun h => ha (.inl (low8 a h))
    refine (hs3 a h1).trans ((hso2 a fun h => ha (h.imp_left fun h => ?_)).trans (hs1 a h1))
    unfold InRange at h ⊢
    omega

/-! ## From the entry to `posix_memalign` -/

/-- **The piece of `finish_grow`** from its entry to `posix_memalign`, for a new capacity `nc` that is not 0 and whose
lines fit. -/
theorem fg_entry (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf kf) (hsp : rspOf st.data = x.base + 80#64)
    (hdi : reg st.data .rdi = x.base + 88#64) (hsi : reg st.data .rsi = x.cap) (hdx : reg st.data .rdx = x.ptr)
    (hcx : reg st.data .rcx = nc) (h8 : reg st.data .r8 = 64#64) (h9 : reg st.data .r9 = 64#64)
    (hbx : reg st.data .rbx = x.cell) (h14 : reg st.data .r14 = nc) (hbp : reg st.data .rbp = x.sv .rbp)
    (h12 : reg st.data .r12 = x.sv .r12) (h13 : reg st.data .r13 = x.sv .r13) (h15 : reg st.data .r15 = x.sv .r15)
    (hdf : st.data.df = false) (w80 : W8 st.data.dmem (x.base + 80#64) (ra k))
    (w112 : W8 st.data.dmem (x.base + 112#64) (x.sv .rbx)) (w120 : W8 st.data.dmem (x.base + 120#64) (x.sv .r14))
    (w128 : W8 st.data.dmem (x.base + 128#64) x.ret) (hnc : 0 < nc.toNat) (hfit : 64 * nc.toNat + 64 ≤ 2 ^ 63)
    (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr (fun s => (x.cap = 0#64 ∧ AtMemalign x k kf 98 nc (x.sv .r12) st.data.dmem s) ∨
      (x.cap ≠ 0#64 ∧ AtMemalign x k kf 66 nc 64#64 st.data.dmem s ∧
        W8 s.data.dmem (x.base + 24#64) x.cap)) st := by
  have hreg : (envF kf entryF x k nc 0 0 st.data).regions = fgRegions x := isEntryF.regions
  have hwf : (envF kf entryF x k nc 0 0 st.data).WFRo := wf_fg hreg rfl hR
  have b0 : (envF kf entryF x k nc 0 0 st.data).regions[0]? = some (x.base, 88) := by rw [hreg]; rfl
  have b1 : (envF kf entryF x k nc 0 0 st.data).regions[1]? = some (x.base + 88#64, 24) := by rw [hreg]; rfl
  have hm : Match (envF kf entryF x k nc 0 0 st.data) entryF.S st.data :=
    match_fg isEntryF hR ⟨hsp.trans (eval_ptr b0 80).symm, hdi.trans (eval_base b1).symm, hsi, hdx, hcx, h8, h9, hbx,
      hbp, h12, h13, h14, h15, trivial⟩ ⟨⟨rfl, rfl, w80⟩, trivial⟩
  -- for any ghosts of the call: `simp` writes the literal `0` in another form
  have hv8 : ∀ a q, (envF kf entryF x k nc a q st.data).vars 8 = 64#64 := fun _ _ => rfl
  have hv9 : (envF kf entryF x k nc 0 0 st.data).vars 9 = 64#64 := rfl
  have hv2 : (envF kf entryF x k nc 0 0 st.data).vars 2 = nc := rfl
  -- the size
  have hN : (64#64 * nc).toNat = 64 * nc.toNat := by
    rw [BitVec.toNat_mul]
    show 64 * nc.toNat % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hcapc : ∀ {b : Bool}, (cZero (.var 4)).eval (envF kf entryF x k nc 0 0 st.data) = b →
      b = decide (x.cap = 0#64) := fun h => cZero_spec h
  -- the words above the frame, and the return address, are not written
  have held : ∀ {d : DataMem}, SameOutside st.data.dmem d (Span x.base 0 80) →
      W8 d (x.base + 72#64) (x.sv .rbp) → W8 d (x.base + 64#64) (x.sv .r15) → W8 d (x.base + 56#64) nc →
      W8 d (x.base + 48#64) (x.sv .r13) → W8 d (x.base + 40#64) (x.sv .r12) → W8 d (x.base + 32#64) x.cell →
      Held x k nc d := fun {d} hs h1 h2 h3 h4 h5 h6 => by
    have up : ∀ {o : Nat} {w : BitVec 64}, 80 ≤ o → o + 8 ≤ 136 → W8 st.data.dmem (x.base + BitVec.ofNat 64 o) w →
        W8 d (x.base + BitVec.ofNat 64 o) w := fun h h' hw i hi => by
      have := hw i hi
      rw [addr_add] at this ⊢
      rw [hs _ (not_span (.inr (by omega)) (by omega) (by omega))]
      exact this
    exact ⟨up (by omega) (by omega) w80, h1, h2, h3, h4, h5, h6, up (by omega) (by omega) w112,
      up (by omega) (by omega) w120, up (by omega) (by omega) w128, trivial⟩
  refine fg_run hkf isEntryF wEntryF hR hA hpc hm ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- the size is not 0
    rintro s ⟨-, hc, -⟩
    exfalso
    have h : nbytes.eval (envF kf entryF x k nc 0 0 st.data) = 0#64 := of_decide_eq_true (cZero_spec hc.1).symm
    rw [eval_nbytes hv9 hv2] at h
    have := congrArg BitVec.toNat h
    rw [hN] at this
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  · -- the capacity 0
    rintro s1 ⟨hm1, hc, hpc1⟩
    have hc0 : x.cap = 0#64 := of_decide_eq_true (hcapc hc.2.2.1).symm
    have hk1 : Kept st.data.dmem s1.data.dmem := hm1.kept_ro hwf
    have hs1 : SameOutside st.data.dmem s1.data.dmem (Span x.base 0 80) :=
      same_of_leaf hm1 hwf b0 (by decide +kernel)
    have hR1 := hR.span hk1 (by omega) hs1
    obtain ⟨v72, v64, v56, v48, v40, v32, -⟩ := words_at hm1 b0
      (l := [(72, .var 7), (64, .var 15), (56, .var 14), (48, .var 13), (40, .var 12), (32, .var 1)])
      (by decide +kernel)
    have hH1 : Held x k nc s1.data.dmem := held hs1 v72 v64 v56 v48 v40 v32
    have hM1 : Mid x k nc (x.sv .rbp) (x.sv .r12) s1.data :=
      Mid.of_leaf hm1 hreg rfl hdf (sb := .var 7) (sv := .var 12) (by decide +kernel) hH1
    have hsp1 : rspOf s1.data = x.base + 8#64 := (hm1.regs .rsp (.ptr 0 8) rfl).trans (eval_ptr b0 8)
    -- to the call
    have hreg2 : (envF kf fresh x k nc 0 0 s1.data).regions = fgRegions x := isFresh.regions
    have hwf2 : (envF kf fresh x k nc 0 0 s1.data).WFRo := wf_fg hreg2 rfl hR1
    have b02 : (envF kf fresh x k nc 0 0 s1.data).regions[0]? = some (x.base, 88) := by rw [hreg2]; rfl
    have hw := hH1.ws (env := envF kf fresh x k nc 0 0 s1.data) rfl (l := []) trivial
    rw [List.append_nil] at hw
    have hm1' : Match (envF kf fresh x k nc 0 0 s1.data) fresh.S s1.data :=
      match_fg isFresh hR1 (hM1.regs hsp1 hreg2 rfl rfl rfl (sb := .var 7) (sv := .var 12) rfl rfl
        (l := [(.r8, .var 8)]) ⟨hm1.regs .r8 (.var 8) rfl, trivial⟩) hw
    refine fg_run hkf isFresh wFresh hR1 hA hpc1 hm1' ⟨rfl, trivial⟩ ⟨?_, trivial⟩
    rintro s2 ⟨hm2, -, hpc2⟩
    have hs2 : SameOutside s1.data.dmem s2.data.dmem (Span x.base 0 24) :=
      same_of_leaf hm2 hwf2 b02 (by decide +kernel)
    have hv8' : ∀ a q, (envF kf fresh x k nc a q s1.data).vars 8 = 64#64 := fun _ _ => rfl
    refine .done _ (.inl ⟨hc0, hpc2.1, hpc2.2, (hm2.regs .rsp (.ptr 0 0) rfl).trans (eval_base b02),
      (hm2.regs .rdi (.ptr 0 16) rfl).trans (eval_ptr b02 16), ?_, ?_,
      Mid.of_leaf hm2 hreg2 rfl hM1.df (sb := .var 8) (sv := .var 12) (by decide +kernel)
        (hH1.move fun o h h' => hs2 _ (not_span (.inr (by omega)) (by omega) (by omega))),
      fun a ha => hm2.kept_ro hwf2 a (hk1 a ha), fun a ha => ?_⟩)
    · rw [show reg s2.data .rsi = _ from hm2.regs .rsi _ rfl]
      simp [Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, hv8']
    · rw [show reg s2.data .rdx = _ from hm2.regs .rdx nbytes rfl, eval_nbytes rfl rfl]
      exact hN
    · exact (hs2 a fun h => ha (h.mono (by omega) (by omega))).trans
        (hs1 a fun h => ha (h.mono (by omega) (by omega)))
  · -- `malloc`: the alignment is not below 17
    rintro s ⟨-, hc, -⟩
    exfalso
    have h1 := hc.1
    revert h1
    simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      setWidth_replaceLow, hv8]
  · -- a capacity that is not 0
    rintro s1 ⟨hm1, hc, hpc1⟩
    have hc0 : x.cap ≠ 0#64 := of_decide_eq_false (hcapc hc.2.1).symm
    have hs1 : SameOutside st.data.dmem s1.data.dmem (Span x.base 0 80) :=
      same_of_leaf hm1 hwf b0 (by decide +kernel)
    obtain ⟨v72, v64, v56, v48, v40, v32, v24, -⟩ := words_at hm1 b0
      (l := [(72, .var 7), (64, .var 15), (56, .var 14), (48, .var 13), (40, .var 12), (32, .var 1), (24, .var 4)])
      (by decide +kernel)
    refine .done _ (.inr ⟨hc0, ⟨hpc1.1, hpc1.2, (hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_base b0),
      (hm1.regs .rdi (.ptr 0 16) rfl).trans (eval_ptr b0 16), ?_, ?_,
      Mid.of_leaf hm1 hreg rfl hdf (sb := .var 8) (sv := .var 9) (by decide +kernel)
        (held hs1 v72 v64 v56 v48 v40 v32), hm1.kept_ro hwf,
      fun a ha => hs1 a fun h => ha (h.mono (by omega) (by omega))⟩, v24⟩)
    · rw [show reg s1.data .rsi = _ from hm1.regs .rsi _ rfl]
      simp [Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, hv8]
    · rw [show reg s1.data .rdx = _ from hm1.regs .rdx nbytes rfl, eval_nbytes hv9 hv2]
      exact hN
  · -- `realloc`: the alignment is not below 17
    rintro s ⟨-, hc, -⟩
    exfalso
    have h1 := hc.1
    revert h1
    simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      setWidth_replaceLow, hv8]
  · -- the size fits
    rintro s ⟨-, hc, -⟩
    exfalso
    have hok := cOk_of_le (env := envF kf entryF x k nc 0 0 st.data) (by
      rw [hv9, hv2, hv8]
      show 64 * nc.toNat + 64 ≤ 2 ^ 63
      exact hfit)
    exact absurd (hok.symm.trans hc.1) (by decide)

/-- **The piece of `finish_grow`** from its entry to `handle_error`, for new lines that do not fit in `2 ^ 63` bytes. -/
theorem fg_over (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    (hpc : st.pc = Host.addrOf kf) (hsp : rspOf st.data = x.base + 80#64)
    (hdi : reg st.data .rdi = x.base + 88#64) (hsi : reg st.data .rsi = x.cap) (hdx : reg st.data .rdx = x.ptr)
    (hcx : reg st.data .rcx = nc) (h8 : reg st.data .r8 = 64#64) (h9 : reg st.data .r9 = 64#64)
    (hbx : reg st.data .rbx = x.cell) (h14 : reg st.data .r14 = nc) (hbp : reg st.data .rbp = x.sv .rbp)
    (h12 : reg st.data .r12 = x.sv .r12) (h13 : reg st.data .r13 = x.sv .r13) (h15 : reg st.data .r15 = x.sv .r15)
    (hdf : st.data.df = false) (w80 : W8 st.data.dmem (x.base + 80#64) (ra k))
    (w112 : W8 st.data.dmem (x.base + 112#64) (x.sv .rbx)) (w120 : W8 st.data.dmem (x.base + 120#64) (x.sv .r14))
    (w128 : W8 st.data.dmem (x.base + 128#64) x.ret) (hfit : ¬ 64 * nc.toNat + 64 ≤ 2 ^ 63)
    (hR : Room x st.data.dmem) (hA : Acc C x) : Eventually C.tr AtHandleError st := by
  have hreg : (envF kf entryF x k nc 0 0 st.data).regions = fgRegions x := isEntryF.regions
  have hwf : (envF kf entryF x k nc 0 0 st.data).WFRo := wf_fg hreg rfl hR
  have b0 : (envF kf entryF x k nc 0 0 st.data).regions[0]? = some (x.base, 88) := by rw [hreg]; rfl
  have b1 : (envF kf entryF x k nc 0 0 st.data).regions[1]? = some (x.base + 88#64, 24) := by rw [hreg]; rfl
  have hm : Match (envF kf entryF x k nc 0 0 st.data) entryF.S st.data :=
    match_fg isEntryF hR ⟨hsp.trans (eval_ptr b0 80).symm, hdi.trans (eval_base b1).symm, hsi, hdx, hcx, h8, h9, hbx,
      hbp, h12, h13, h14, h15, trivial⟩ ⟨⟨rfl, rfl, w80⟩, trivial⟩
  have key : cOk.eval (envF kf entryF x k nc 0 0 st.data) = true → False := fun h =>
    hfit (cOk_spec (env := envF kf entryF x k nc 0 0 st.data) (show (64#64 : BitVec 64).toNat ≤ _ by decide) h).1
  refine fg_run hkf isEntryF wEntryF hR hA hpc hm ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro s ⟨-, hc, -⟩
    exact (key hc.2.2.1).elim
  · rintro s ⟨-, hc, -⟩
    exact (key hc.2.2.2.1).elim
  · rintro s ⟨-, hc, -⟩
    exact (key hc.2.2.2.1).elim
  · rintro s ⟨-, hc, -⟩
    exact (key hc.2.2.1).elim
  · rintro s ⟨-, hc, -⟩
    exact (key hc.2.2.1).elim
  · -- the error
    rintro s ⟨hm1, -, hpc1⟩
    -- the leaf pushed the registers, then wrote the result
    have hwi : writesWithin wEntryF.S5 [(0, 0, 80), (1, 0, 24)] = true := by decide +kernel
    have hso : SameOutside st.data.dmem s.data.dmem (Span x.base 0 112) :=
      (hm1.sameOutside_within hwf hwi).mono fun a ⟨q, hq, rest⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact (span_of_lim hwf b0 ⟨_, List.mem_singleton_self _, rest⟩).mono (by omega) (by omega)
        · exact ((span_of_lim hwf b1 ⟨_, List.mem_singleton_self _, rest⟩).shift (j := 88)).mono (by omega) (by omega)
    have hB := ret_leaf (t := 1) (sv := ((findWrite 1 8 wEntryF.S5.mem).map (·.1)).getD (.lit 0)) hm1 hreg rfl hdf
      (by decide +kernel) hso hpc1 w112 w120 w128
    refine (post_run hk (hR.span (hm1.kept_ro hwf) (by omega) hso) hA hB).monoR fun s2 h => ?_
    rcases h with ⟨h, -⟩ | ⟨-, h, -⟩
    · exact absurd rfl h
    · exact h

/-- **At the entry of `finish_grow`**, called by `do_reserve_and_handle` with the new capacity `nc`; `d` is the memory
at the entry of `do_reserve_and_handle`. -/
structure AtGrow (x : Res) (k kf : Nat) (nc : BitVec 64) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf kf
  rsp : rspOf st.data = x.base + 80#64
  rdi : reg st.data .rdi = x.base + 88#64
  rsi : reg st.data .rsi = x.cap
  rdx : reg st.data .rdx = x.ptr
  rcx : reg st.data .rcx = nc
  r8 : reg st.data .r8 = 64#64
  r9 : reg st.data .r9 = 64#64
  rbx : reg st.data .rbx = x.cell
  r14 : reg st.data .r14 = nc
  rbp : reg st.data .rbp = x.sv .rbp
  r12 : reg st.data .r12 = x.sv .r12
  r13 : reg st.data .r13 = x.sv .r13
  r15 : reg st.data .r15 = x.sv .r15
  df : st.data.df = false
  w80 : W8 st.data.dmem (x.base + 80#64) (ra k)
  w112 : W8 st.data.dmem (x.base + 112#64) (x.sv .rbx)
  w120 : W8 st.data.dmem (x.base + 120#64) (x.sv .r14)
  w128 : W8 st.data.dmem (x.base + 128#64) x.ret
  room : Room x st.data.dmem
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (Span x.base 80 128)

/-- **From the entry of `do_reserve_and_handle` to the entry of `finish_grow`**, when the length and the lines to add
fit in 64 bits. The new capacity `nc` is at least the length with the lines to add, the old capacity, and 4. -/
theorem to_grow (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    {len add : BitVec 64} (hpc : st.pc = Host.addrOf k) (hs : Start x len add st.data)
    (hsum : len.toNat + add.toNat < 2 ^ 64) (hcap : x.cap.toNat < 2 ^ 63) (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr (fun s => ∃ nc : BitVec 64, len.toNat + add.toNat ≤ nc.toNat ∧ x.cap.toNat ≤ nc.toNat ∧
      4 ≤ nc.toNat ∧ nc.toNat ≤ newCap len.toNat add.toNat x.cap.toNat 64 ∧ AtGrow x k kf nc st.data.dmem s) st := by
  have hreg : (envR k entryR x len add 0 0 0 st.data).regions = rRegions x := isEntryR.regions
  have hwf : (envR k entryR x len add 0 0 0 st.data).WFRo := wf_r hreg hR
  have b0 : (envR k entryR x len add 0 0 0 st.data).regions[0]? = some (x.base + 80#64, 56) := by rw [hreg]; rfl
  have b1 : (envR k entryR x len add 0 0 0 st.data).regions[1]? = some (x.cell, 16) := by rw [hreg]; rfl
  have hsp : rspOf st.data = x.base + 80#64 + BitVec.ofNat 64 48 := by
    rw [addr_add]
    exact hs.rsp
  have hm : Match (envR k entryR x len add 0 0 0 st.data) entryR.S st.data :=
    match_r isEntryR ⟨hsp.trans (eval_ptr b0 48).symm, hs.rdi.trans (eval_base b1).symm, hs.rsi, hs.rdx, hs.rcx, hs.r8,
      hs.sv .rbx rfl, hs.sv .rbp rfl, hs.sv .r12 rfl, hs.sv .r13 rfl, hs.sv .r14 rfl, hs.sv .r15 rfl, trivial⟩
      ⟨⟨rfl, rfl, hs.ret⟩, trivial⟩
  refine r_run hk isEntryR wEntryR hR hA hpc hm ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · -- the sum fits
    rintro s ⟨-, hc, -⟩
    exfalso
    have h : 2 ^ 64 ≤ add.toNat + len.toNat := Reserve.cOvf_carry hc.1
    omega
  rintro s1 ⟨hm1, hc, hpc1⟩
  have hl0 : (envR k entryR x len add 0 0 0 st.data).load 1 0 8 = x.cap :=
    load_w8 b1 (by rw [BitVec.add_zero]; exact hs.cap)
  have hl8 : (envR k entryR x len add 0 0 0 st.data).load 1 8 8 = x.ptr := load_w8 b1 hs.ptr
  -- the new capacity
  obtain ⟨n1, n4, -⟩ := ncap_spec (env := envR k entryR x len add 0 0 0 st.data) hc.1
  have hle := ncap_le (env := envR k entryR x len add 0 0 0 st.data)
  rw [hl0] at hle
  have hle' : (ncapS.eval (envR k entryR x len add 0 0 0 st.data)).toNat ≤
      newCap len.toNat add.toNat x.cap.toNat 64 := by
    have e8 : (envR k entryR x len add 0 0 0 st.data).vars 8 ≠ 1#64 := by
      show (64#64 : BitVec 64) ≠ 1#64
      decide
    rw [ite_eq_right_of_eq_false _ _ (eq_false e8)] at hle
    have hle2 : (ncapS.eval (envR k entryR x len add 0 0 0 st.data)).toNat ≤
      max (add.toNat + len.toNat) (max (2 * x.cap.toNat) 4) := hle
    unfold newCap
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ 64 = 1))]
    omega
  have hcle := cap_le_ncap (env := envR k entryR x len add 0 0 0 st.data) (c := x.cap.toNat) (by rw [hl0])
    hcap
  have hcx1 : reg s1.data .rcx = ncapS.eval (envR k entryR x len add 0 0 0 st.data) := hm1.regs .rcx ncapS rfl
  have h141 : reg s1.data .r14 = ncapS.eval (envR k entryR x len add 0 0 0 st.data) := hm1.regs .r14 ncapS rfl
  generalize ncapS.eval (envR k entryR x len add 0 0 0 st.data) = nc at n1 n4 hle' hcle hcx1 h141
  have n1' : add.toNat + len.toNat ≤ nc.toNat := n1
  have hk1 : Kept st.data.dmem s1.data.dmem := hm1.kept_ro hwf
  have hso1 : SameOutside st.data.dmem s1.data.dmem (Span x.base 80 128) :=
    (same_of_leaf hm1 hwf b0 (lo := 0) (hi := 48) (by decide +kernel)).mono fun _ h => h.shift (j := 80)
  have hR1 := hR.span hk1 (by omega) hso1
  have hsp1 : rspOf s1.data = x.base + 80#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (eval_base b0)
  obtain ⟨v40, v32, -⟩ := words_at hm1 b0 (l := [(40, .var 14), (32, .var 1)]) (by decide +kernel)
  have w120 : W8 s1.data.dmem (x.base + 80#64 + 40#64) (x.sv .r14) := v40
  have w112 : W8 s1.data.dmem (x.base + 80#64 + 32#64) (x.sv .rbx) := v32
  rw [addr_add] at w120 w112
  have w128 : W8 s1.data.dmem (x.base + 128#64) x.ret := hs.ret.move fun i hi => by
    rw [addr_add]
    exact hso1 _ (not_span (.inr (by omega)) (by omega) (by omega))
  have w80 : W8 s1.data.dmem (x.base + 80#64) (ra k) := by
    have h := W8.of_ret (m := s1.data) (by rw [hsp1]; exact hR1.map.shift (o := 80) (n' := 8) (by omega))
    rw [hsp1, hpc1.2] at h
    exact h
  refine .done _ ⟨nc, by omega, hcle, n4, hle', hpc1.1.trans (hkf.label (j := 0) rfl), hsp1, ?_,
    (hm1.regs .rsi (.load 1 0 8) rfl).trans hl0, (hm1.regs .rdx (.load 1 8 8) rfl).trans hl8, hcx1,
    hm1.regs .r8 (.var 2) rfl, hm1.regs .r9 (.var 8) rfl, (hm1.regs .rbx (.ptr 1 0) rfl).trans (eval_base b1), h141,
    hm1.regs .rbp (.var 7) rfl, hm1.regs .r12 (.var 12) rfl, hm1.regs .r13 (.var 13) rfl, hm1.regs .r15 (.var 15) rfl,
    hm1.df.trans hs.df, w80, w112, w120, w128, hR1, hk1, hso1⟩
  have h := (hm1.regs .rdi (.ptr 0 8) rfl).trans (eval_ptr b0 8)
  rw [addr_add] at h
  exact h

/-- `finish_grow`'s piece in the memory at the entry of `do_reserve_and_handle`. -/
theorem AtGrow.memalign {d : DataMem} {st : MachineState} (G : AtGrow x k kf nc d st)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hnc : 0 < nc.toNat)
    (hfit : 64 * nc.toNat + 64 ≤ 2 ^ 63) (hA : Acc C x) :
    Eventually C.tr (fun s => (x.cap = 0#64 ∧ AtMemalign x k kf 98 nc (x.sv .r12) d s) ∨
      (x.cap ≠ 0#64 ∧ AtMemalign x k kf 66 nc 64#64 d s ∧ W8 s.data.dmem (x.base + 24#64) x.cap)) st := by
  refine (fg_entry hkf G.pc G.rsp G.rdi G.rsi G.rdx G.rcx G.r8 G.r9 G.rbx G.r14 G.rbp G.r12 G.r13 G.r15 G.df G.w80
    G.w112 G.w120 G.w128 hnc hfit G.room hA).monoR fun s h => ?_
  have up : ∀ {i : Nat} {v : BitVec 64}, AtMemalign x k kf i nc v st.data.dmem s → AtMemalign x k kf i nc v d s :=
    fun h => ⟨h.pc, h.ret, h.rsp, h.rdi, h.rsi, h.rdx, h.mid, fun a ha => h.kept a (G.kept a ha), fun a ha =>
      (h.same a ha).trans (G.same a fun h' => ha (h'.mono (by omega) (by omega)))⟩
  rcases h with ⟨h0, h⟩ | ⟨h0, h, h'⟩
  · exact .inl ⟨h0, up h⟩
  · exact .inr ⟨h0, up h, h'⟩

/-- **From the entry to the entry of `posix_memalign`**, with the new capacity `nc`, at most `newCap`'s. The run is at
`handle_error` only if `newCap` is `2 ^ 57` or more: then the new lines do not fit in `2 ^ 63` bytes. -/
theorem to_memalign (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    {len add : BitVec 64} (hpc : st.pc = Host.addrOf k) (hs : Start x len add st.data)
    (hsum : len.toNat + add.toNat < 2 ^ 64) (hcap : x.cap.toNat < 2 ^ 63) (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr (fun s => (AtHandleError s ∧ 2 ^ 57 ≤ newCap len.toNat add.toNat x.cap.toNat 64) ∨
      ∃ nc : BitVec 64, len.toNat + add.toNat ≤ nc.toNat ∧
      x.cap.toNat ≤ nc.toNat ∧ 4 ≤ nc.toNat ∧ 64 * nc.toNat + 64 ≤ 2 ^ 63 ∧
      nc.toNat ≤ newCap len.toNat add.toNat x.cap.toNat 64 ∧
      ((x.cap = 0#64 ∧ AtMemalign x k kf 98 nc (x.sv .r12) st.data.dmem s) ∨
        (x.cap ≠ 0#64 ∧ AtMemalign x k kf 66 nc 64#64 st.data.dmem s ∧
          W8 s.data.dmem (x.base + 24#64) x.cap))) st := by
  refine (to_grow hk hkf hpc hs hsum hcap hR hA).bindR fun s ⟨nc, n1, n2, n3, n4, G⟩ => ?_
  by_cases hfit : 64 * nc.toNat + 64 ≤ 2 ^ 63
  · exact (G.memalign hkf (by omega) hfit hA).monoR fun _ h => .inr ⟨nc, n1, n2, n3, hfit, n4, h⟩
  · exact (fg_over hk hkf G.pc G.rsp G.rdi G.rsi G.rdx G.rcx G.r8 G.r9 G.rbx G.r14 G.rbp G.r12 G.r13 G.r15 G.df G.w80
      G.w112 G.w120 G.w128 hfit G.room hA).monoR fun _ h => .inl ⟨h, by omega⟩

/-- **From the entry of `do_reserve_and_handle`**, without a bound on the new lines: at `handle_error`, or at the entry
of `posix_memalign` with new lines that fit in `2 ^ 63` bytes. -/
theorem to_memalign_or (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) {st : MachineState}
    {len add : BitVec 64} (hpc : st.pc = Host.addrOf k) (hs : Start x len add st.data)
    (hsum : len.toNat + add.toNat < 2 ^ 64) (hcap : x.cap.toNat < 2 ^ 63) (hR : Room x st.data.dmem) (hA : Acc C x) :
    Eventually C.tr (fun s => AtHandleError s ∨ ∃ nc : BitVec 64, len.toNat + add.toNat ≤ nc.toNat ∧
      x.cap.toNat ≤ nc.toNat ∧ 4 ≤ nc.toNat ∧ 64 * nc.toNat + 64 ≤ 2 ^ 63 ∧
      ((x.cap = 0#64 ∧ AtMemalign x k kf 98 nc (x.sv .r12) st.data.dmem s) ∨
        (x.cap ≠ 0#64 ∧ AtMemalign x k kf 66 nc 64#64 st.data.dmem s ∧
          W8 s.data.dmem (x.base + 24#64) x.cap))) st :=
  (to_memalign hk hkf hpc hs hsum hcap hR hA).monoR fun _ h =>
    h.imp And.left fun ⟨nc, n1, n2, n3, n4, _, n6⟩ => ⟨nc, n1, n2, n3, n4, n6⟩

end

end

#guard_axioms to_memalign
#guard_axioms regrow
#guard_axioms finish_old
#guard_axioms finish_new
#guard_axioms fail_old
#guard_axioms fail_new

end ProverX64V3Clmul.Runtime.ReservePcsSeg
