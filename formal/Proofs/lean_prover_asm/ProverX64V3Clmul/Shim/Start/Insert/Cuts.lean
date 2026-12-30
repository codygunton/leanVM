module

public import Elf.X64.Sym.Cfg.At2
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintInsert

/-!
# The hint map's `insert`: the cuts

`HashMap<u32, Vec<RHint>, RandomState>::insert` (`ProverX64V3Clmul.Isa.IsaRHintInsert`) by its cuts
(`Elf.X64.Sym.Cfg.Cut2`). Region 0 is the frame: the 88 bytes below the entry's RSP (six pushes, 40
bytes of locals) and the return address. Region 1 is `out` (RDI, 24 bytes), region 2 the map's
header (RSI, 48 bytes: the table, then `RandomState`'s keys), region 3 the value's `Vec` header
(RCX, 24 bytes, read only), region 4 the constant pool `.LCPI22_0` (the words `0`, `-1`). From
region 5 on, a cut's regions are windows into the table, placed by aliases at the addresses the
code computes.

The ghosts: 20 `ctrl` (RAX), 21 `bucket_mask` (RDX), 22 the probe's position (R8: unmasked at the
group's head, masked in it), 23 its stride (R9), 24 whether a slot is found (R10), 25 the slot
(RDI), 26 the hash's top 7 bits `h2` (RCX), 31 XMM0's lanes (`h2` in every byte); 27, 28 the group's
lanes (XMM2), 29 its matching bytes left (R11); 35 the slot's control byte, 36 whether it was
`EMPTY`, 39 the mirror's position less 16.

- `c95` (`.LBB22_3`): a group of the probe, region 5 the group;
- `c102` (`.LBB22_4`): a matching byte left, region 5 its bucket's key;
- `c116` (`.LBB22_6`): the group's special and `EMPTY` bytes;
- `c149` (`.LBB22_13`), `c202`: the slot found, region 5 its control byte;
- `c198` (`.LBB22_14`): the small table's fix-up, region 5 the first group;
- `c153` (`.LBB22_15`): the slot's control byte written, region 5;
- `c163`: the mirror (region 5), the header's counts, the bucket (region 6), `out`, the return;
- `139` (the key found) and `188` (`reserve_rehash`): dead, leaves of the walks.
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame below the entry's RSP. -/
abbrev frameSize : Nat := 88

/-- `insert`'s constant pool. -/
def poolLabel : Label := ".LCPI22_0"

/-- The pool's words: `0`, `-1`. -/
def poolW : List Write := [⟨4, 0, 8, .lit 0⟩, ⟨4, 8, 8, .lit 18446744073709551615⟩]

/-- The entry: the frame, `out`, the header, the value, the pool (16-aligned). -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 24), (Reg64.rsi.idx, 48), (Reg64.rcx.idx, 24)]
    [(poolLabel, 16)] poolW 0 [3, 4] [alignFact 4 16]

/-- The regions every cut has. -/
def base5 : List (Nat × Nat) := [(17, 96), (5, 24), (4, 48), (2, 24), (18, 16)]

/-- Ghost `i`. -/
abbrev v (i : Nat) : Sym := .var i

/-- The key, EDX's low 32 bits. -/
def key32 : Sym := .un .trunc .W32 (.var Reg64.rdx.idx)

/-- The frame's words: the return address and the six pushed registers. -/
def frameW : List Write :=
  [⟨0, 88, 8, v 16⟩, ⟨0, 80, 8, v 7⟩, ⟨0, 72, 8, v 15⟩, ⟨0, 64, 8, v 14⟩, ⟨0, 56, 8, v 13⟩,
    ⟨0, 48, 8, v 12⟩, ⟨0, 40, 8, v 1⟩]

/-- The words every cut knows. -/
def ws0 : List Write := frameW ++ poolW

/-- The registers every cut knows. -/
def keep : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rbx, .ptr 1 0), (.rsi, .ptr 2 0), (.r14, .ptr 3 0), (.rbp, key32),
    (.r13, v 13)]

/-- The probe's registers. -/
def prb : List (Reg64 × Sym) :=
  keep ++ [(.rax, v 20), (.rdx, v 21), (.r8, v 22), (.r9, v 23), (.r10, v 24), (.rdi, v 25),
    (.rcx, v 26)]

/-- XMM0 (`h2` in every byte) and XMM1 (all ones). -/
def vr : List (RegMm × List Sym) :=
  [(.mm0, [v 31, v 31]), (.mm1, [.lit 18446744073709551615, .lit 18446744073709551615])]

/-- The label regions. -/
def labsI : List (Label × Nat) := [(poolLabel, 4)]

/-- `.LBB22_3` (95), a group: region 5 the 16 control bytes at `ctrl + (pos & mask)`. -/
def c95 : Cut2 where
  i := 95
  rs := base5 ++ [(30, 16)]
  regs := prb
  vregs := vr
  words := ws0
  aliases := [(.bin .add .W64 (v 20) (.bin .and .W64 (v 22) (v 21)), 5, 0)]
  labels := labsI
  ro := [3, 4, 5]
  dirty := [(0, 0, 88)]

/-- The address `ctrl - 32 ((pos + tzcnt R11) & mask)`, 32 above the bucket's key. -/
def keyEnd : Sym :=
  .bin .sub .W64 (v 20)
    (.bin .shl .W64 (.bin .and .W64 (.bin .add .W64 (v 22) (.un .ctz .W32 (v 29))) (v 21)) (.lit 5))

/-- `.LBB22_4` (102), a matching byte left (R11): region 5 its bucket's key. -/
def c102 : Cut2 where
  i := 102
  rs := base5 ++ [(33, 4)]
  regs := prb ++ [(.r11, v 29)]
  vregs := vr ++ [(.mm2, [v 27, v 28])]
  words := ws0
  aliases := [(keyEnd, 5, 32)]
  labels := labsI
  ro := [3, 4, 5]
  dirty := [(0, 0, 88)]

/-- `.LBB22_6` (116), the group's special and `EMPTY` bytes. -/
def c116 : Cut2 where
  i := 116
  rs := base5
  regs := prb
  vregs := vr ++ [(.mm2, [v 27, v 28])]
  words := ws0
  labels := labsI
  ro := [3, 4]
  dirty := [(0, 0, 88)]

/-- The registers once the slot (RDI) is found. -/
def slt : List (Reg64 × Sym) := keep ++ [(.rax, v 20), (.rdx, v 21), (.rdi, v 25), (.rcx, v 26)]

/-- The slot's control byte, at `ctrl + slot`. -/
def slotA : Sym := .bin .add .W64 (v 20) (v 25)

/-- `.LBB22_13` (149), the slot found: region 5 its control byte. -/
def c149 : Cut2 where
  i := 149
  rs := base5 ++ [(34, 1)]
  regs := slt
  words := ws0
  aliases := [(slotA, 5, 0)]
  labels := labsI
  ro := [3, 4, 5]
  dirty := [(0, 0, 88)]

/-- `.LBB22_14` (198), the slot full (a small table): region 5 the first group. -/
def c198 : Cut2 where
  i := 198
  rs := base5 ++ [(20, 16)]
  regs := slt
  words := ws0
  bounds := [alignFact 5 16]
  aliases := [(v 20, 5, 0)]
  labels := labsI
  ro := [3, 4, 5]
  dirty := [(0, 0, 88)]

/-- 202, the first group's slot: region 5 its control byte. -/
def c202 : Cut2 := { c149 with i := 202 }

/-- `.LBB22_15` (153), the slot (RDI) and its control byte (R8): region 5 that byte. -/
def c153 : Cut2 where
  i := 153
  rs := base5 ++ [(34, 1)]
  regs := slt ++ [(.r8, v 35)]
  words := ws0
  aliases := [(slotA, 5, 0)]
  labels := labsI
  ro := [3, 4]
  dirty := [(0, 0, 88)]

/-- `32 · slot`. -/
def slot32 : Sym := .bin .shl .W64 (v 25) (.lit 5)

/-- 163, the mirror's write: region 5 the mirror's byte (`ctrl + R9 + 16`), region 6 the slot's
bucket; the value's words copied to the frame at 16 (`P163` says so). -/
def c163 : Cut2 where
  i := 163
  rs := base5 ++ [(40, 1), (41, 32)]
  regs := slt ++ [(.r8, v 36), (.r9, v 39)]
  words := ws0
  bounds := [alignFact 4 16]
  aliases := [(.bin .add .W64 (v 20) (v 39), 5, -16), (.bin .sub .W64 (v 20) slot32, 6, 32),
    (.bin .add .W64 (v 20) (.un .neg .W64 slot32), 6, 32)]
  labels := labsI
  ro := [3, 4]
  dirty := [(0, 0, 88)]

/-- The cuts of the walks, with the dead `139` (the key found) and `188` (`reserve_rehash`). -/
def cuts : List Nat := [95, 102, 116, 139, 149, 153, 163, 188, 198, 202]

end

end ProverX64V3Clmul.Shim.Start.Insert
