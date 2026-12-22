module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext

/-!
# The hints' iterator: its cuts

The cut proof of `Plan::new`'s hints' iterator (`ExecutePlanNext.code`) runs on these cuts
(`Cut2`). The regions, common to all from the first edge on:

- `0`, the frame (ghost `17`, 152 bytes): 8 below RSP after the prologue (where a call pushes its
  return address), 88 of locals, the six pushed registers, the return address; frame offset `o` of
  the code is region offset `o + 8`;
- `1`, the iterator (ghost `5`, RDI at the entry, 72 bytes);
- `2`, `bcmp`'s GOT slot (ghost `18`); `3`, the constant `.LCPI557_0` (ghost `19`, 16 bytes);
- `4`, the index's header (ghost `20`, 32 bytes), `5` the names' header (ghost `21`, 24 bytes),
  `6` the printing flag (ghost `22`, 1 byte): the iterator's words `0`, `8`, `16`.

The other ghosts: `23`, `24` the lists' iterator (its words `24`, `32`); `25`, `26` the front hints'
iterator (`40`, `48`); `27` the hint.
-/

namespace ProverX64V3Clmul.PlanNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecutePlanNext

@[expose] public section

/-- `.LCPI557_0`: its second lane is `-1` (the items' count's `+ 1`). -/
def lcpiLabel : Label := ".LCPI557_0"

/-- The cuts the walks stop at. -/
def cuts : List Nat := [16, 22, 27, 50, 89, 105, 113, 125, 146, 157, 162, 184, 190, 204, 211, 231,
  237, 244, 256, 263, 266, 281, 297, 302, 306]

/-- The entry's label regions: `bcmp`'s GOT slot, the constant. -/
def labs0 : List (Label × Nat) := [(gotLabel "bcmp", 8), (lcpiLabel, 16)]

/-- The GOT slot's word and the constant's second lane. -/
def labWords : List Write := [⟨2, 0, 8, .label "bcmp"⟩, ⟨3, 8, 8, .lit 18446744073709551615⟩]

/-- The entry: the frame (144 bytes below the return address), the iterator (RDI). -/
def entry : Cut2 := Cut2.entry 144 [(5, 72)] labs0 labWords 0 [2, 3] [alignFact 3 16]

/-- The pushed registers and the return address, in the frame. -/
def savedWords : List Write :=
  [⟨0, 144, 8, .var 16⟩, ⟨0, 136, 8, .var 7⟩, ⟨0, 128, 8, .var 15⟩, ⟨0, 120, 8, .var 14⟩,
    ⟨0, 112, 8, .var 13⟩, ⟨0, 104, 8, .var 12⟩, ⟨0, 96, 8, .var 1⟩]

/-- The iterator's words every cut knows: the index's, the names' and the flag's addresses, the
lists' iterator, the back hints' iterator (none). -/
def itWords : List Write :=
  [⟨1, 0, 8, .ptr 4 0⟩, ⟨1, 8, 8, .ptr 5 0⟩, ⟨1, 16, 8, .ptr 6 0⟩, ⟨1, 24, 8, .var 23⟩,
    ⟨1, 32, 8, .var 24⟩, ⟨1, 56, 8, .lit 0⟩]

/-- The regions every cut from the first edge on has. -/
def rs0 : List (Nat × Nat) := [(17, 152), (5, 72), (18, 8), (19, 16), (20, 32), (21, 24), (22, 1)]

/-- The common fields of the cuts. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (ro : List Nat := []) (aliases : List (Sym × Nat × Int) := []) (ret : Nat := 0)
    (vregs : List (RegMm × List Sym) := []) (bounds : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := rs0 ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := savedWords ++ labWords ++ itWords ++ words
  bounds := alignFact 3 16 :: alignFactAt 0 56 16 :: alignFactAt 0 72 16 :: bounds
  aliases := aliases
  dirty := [(0, 0, 144), (1, 24, 56), (6, 0, 1)]
  labels := [(gotLabel "bcmp", 2), (lcpiLabel, 3)]
  ro := [2, 3] ++ ro
  ret := ret

/-- **The front hints' iterator** (`L2`, directive `16`): RCX its cursor, R8 its end, RSI and RAX
the lists' iterator. -/
def c16 : Cut2 :=
  base 16 [(.rdi, .ptr 1 0), (.rcx, .var 25), (.r8, .var 26), (.rsi, .var 23), (.rax, .var 24),
    (.rdx, .lit 0)] [⟨1, 40, 8, .var 25⟩, ⟨1, 48, 8, .var 26⟩]

/-- **The lists' iterator** (`L3`, directive `22`): RSI its cursor, RAX its end; the front none. -/
def c22 : Cut2 :=
  base 22 [(.rdi, .ptr 1 0), (.rsi, .var 23), (.rax, .var 24)] [⟨1, 40, 8, .lit 0⟩]

/-- **A list's read** (directive `27`): region 7 the list's slice (RSI, 16 bytes). -/
def c27 : Cut2 :=
  base 27 [(.rdi, .ptr 1 0), (.rsi, .ptr 7 0), (.rax, .var 24)] [⟨1, 40, 8, .lit 0⟩] [(23, 16)] [7]

/-- **A hint** (`L10`, directive `50`): region 7 the hint (RCX, 40 bytes); the front's cursor past
it. -/
def c50 : Cut2 :=
  base 50 [(.rdi, .ptr 1 0), (.rcx, .ptr 7 0)]
    [⟨1, 40, 8, .var 28⟩, ⟨1, 48, 8, .var 26⟩] [(27, 40)] [7]

/-- The front's words past a witness hint. -/
def frontWords : List Write := [⟨1, 40, 8, .var 28⟩, ⟨1, 48, 8, .var 26⟩]

/-- `Fold`'s multiplier, as RCX holds it. -/
def kLit : Sym := .lit 0x9e3779b97f4a7c15

/-- **Two bytes of the name's hash** (`L17`, directive `89`): R11 the name, RBX its length, RSI the
cursor (region 7, 2 bytes), R8 the bytes left in pairs, RDX the hash so far. -/
def c89 : Cut2 :=
  base 89 [(.rdi, .ptr 1 0), (.r10, .ptr 4 0), (.r11, .var 29), (.rbx, .var 30), (.rcx, kLit),
    (.rsi, .ptr 7 0), (.r8, .var 32), (.rdx, .var 33)] frontWords [(31, 2)] [7]

/-- **The name's last byte** (`L19`, directive `105`): RSI the cursor (region 7, 1 byte), R8 the
length. -/
def c105 : Cut2 :=
  base 105 [(.rdi, .ptr 1 0), (.r10, .ptr 4 0), (.r11, .var 29), (.r8, .var 30), (.rcx, kLit),
    (.rsi, .ptr 7 0), (.rdx, .var 33)] frontWords [(31, 1)] [7]

/-- **The bytes hashed** (`L21`, directive `113`): RDX the hash before the last fold. -/
def c113 : Cut2 :=
  base 113 [(.rdi, .ptr 1 0), (.r10, .ptr 4 0), (.r11, .var 29), (.r8, .var 30), (.rcx, kLit),
    (.rdx, .var 33)] frontWords

/-- XMM1's lanes at the probe: `h2` broadcast (ghosts `40`, `41`); XMM2 all ones. -/
def probeV : List (RegMm × List Sym) :=
  [(.mm1, [.var 40, .var 41]), (.mm2, [.lit 18446744073709551615, .lit 18446744073709551615])]

/-- The registers the probe keeps: the index's header, the name, its length, the hash, `h2`. -/
def probeRegs : List (Reg64 × Sym) :=
  [(.r10, .ptr 4 0), (.r11, .var 29), (.r8, .var 30), (.r9, .var 36), (.r13, .var 37)]

/-- The index's control bytes and mask (ghosts `34`, `35`). -/
def hdrWords : List Write := [⟨4, 0, 8, .var 34⟩, ⟨4, 8, 8, .var 35⟩]

/-- **A group of the probe** (`L22`, directive `125`): R15 the control bytes, RDX the mask, RBP the
position, RSI the stride; region 7 the group at `ctrl + (pos & mask)`. -/
def c125 : Cut2 :=
  base 125 ([(.rdi, .ptr 1 0), (.r15, .var 34), (.rdx, .var 35), (.rbp, .var 38), (.rsi, .var 39)] ++
      probeRegs) (frontWords ++ hdrWords) [(42, 16)] [7]
    [(.bin .add .W64 (.var 34) (.bin .and .W64 (.var 38) (.var 35)), 7, 0)] 0 probeV

/-- The probe's words in the frame (region offsets): the header, `h2`, the hash, the mask, the
stride, the matching bytes, XMM1 and the group. -/
def spillWords : List Write :=
  [⟨0, 8, 8, .ptr 4 0⟩, ⟨0, 40, 8, .var 37⟩, ⟨0, 32, 8, .var 36⟩, ⟨0, 24, 8, .var 35⟩,
    ⟨0, 16, 8, .var 39⟩, ⟨0, 48, 8, .var 44⟩, ⟨0, 72, 8, .var 40⟩, ⟨0, 80, 8, .var 41⟩,
    ⟨0, 56, 8, .var 45⟩, ⟨0, 64, 8, .var 46⟩]

/-- **A matching byte's bucket** (directive `146`): RAX `-3` times the bucket; region 7 the bucket
(24 below `ctrl + 8 RAX`). -/
def c146 : Cut2 :=
  base 146 [(.rdi, .ptr 1 0), (.r15, .var 34), (.rbp, .var 38), (.rax, .var 43), (.r11, .var 29),
      (.r8, .var 30)] (frontWords ++ hdrWords ++ spillWords) [(47, 24)] [7]
    [(.bin .add .W64 (.var 34) (.bin .mul .W64 (.var 43) (.lit 8)), 7, 24)] 157

/-- **`bcmp`'s return** (directive `157`): EAX its result (ghost `48`), RBX past the bucket. -/
def c157 : Cut2 :=
  base 157 [(.rax, .var 48), (.r12, .ptr 1 0), (.r13, .var 30), (.r14, .var 29), (.rbx, .ptr 7 24),
      (.r15, .var 34), (.rbp, .var 38)] (frontWords ++ hdrWords ++ spillWords) [(47, 24)] [7]

/-- **The next matching byte** (`L26`, directive `162`). -/
def c162 : Cut2 :=
  base 162 [(.rdi, .ptr 1 0), (.r15, .var 34), (.rbp, .var 38), (.r11, .var 29), (.r8, .var 30)]
    (frontWords ++ hdrWords ++ spillWords)

/-- **The hit** (`L39`, directive `184`): RBX past the bucket (region 7). -/
def c184 : Cut2 :=
  base 184 [(.rdi, .ptr 1 0), (.rbx, .ptr 7 24)] (frontWords ++ hdrWords) [(47, 24)] [7]

/-- The names' buffer (ghost `51`). -/
def namesWords : List Write := [⟨5, 8, 8, .var 51⟩]

/-- `3 · x`, as `lea (%x, %x, 2)` computes it. -/
def tri (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- **The name's count** (`L41`, directive `190`): R12 the names' header, RDX the name's number;
region 7 its entry. -/
def c190 : Cut2 :=
  base 190 [(.r12, .ptr 5 0), (.rdx, .var 49)] (frontWords ++ namesWords) [(50, 24)] []
    [(.bin .add .W64 (.var 51) (.bin .mul .W64 (tri (.var 49)) (.lit 8)), 7, 0)]

/-- **The miss** (`L29`, directive `204`). -/
def c204 : Cut2 :=
  base 204 ((.rdi, .ptr 1 0) :: probeRegs) frontWords [] [] [] 281

/-- **`reserve_rehash`'s return** (directive `281`): the registers in callee-saved ones. -/
def c281 : Cut2 :=
  base 281 [(.rbx, .ptr 1 0), (.r14, .ptr 4 0), (.r15, .var 29), (.r12, .var 30), (.rbp, .var 36),
    (.r13, .var 37)] frontWords [] [] [] 297

/-- **`grow_one`'s return** (directive `297`). -/
def c297 : Cut2 :=
  base 297 [(.rbx, .var 36), (.rbp, .var 30), (.r15, .var 29), (.r12, .ptr 5 0), (.r13, .var 37)]
    (frontWords ++ [⟨0, 8, 8, .ptr 4 0⟩])

/-- The insert's registers: the index's header, the name, its length, the hash, `h2`, the names'
header, their new length (R14, ghost `52`). -/
def insRegs : List (Reg64 × Sym) :=
  [(.r10, .ptr 4 0), (.r11, .var 29), (.r8, .var 30), (.r13, .var 37), (.r12, .ptr 5 0)]

/-- The index's control bytes and mask, at the insert (ghosts `56`, `57`). -/
def insHdr : List Write := [⟨4, 0, 8, .var 56⟩, ⟨4, 8, 8, .var 57⟩]

/-- **The name's push** (`L33`, directive `211`): R14 the names' length, region 7 the new entry,
region 8 the insert's first group. -/
def c211 : Cut2 :=
  base 211 ([(.r14, .var 52), (.r9, .var 36)] ++ insRegs) (frontWords ++ insHdr ++ [⟨5, 8, 8, .var 54⟩])
    [(53, 24), (55, 16)] [8]
    [(.bin .add .W64 (.var 54) (.bin .mul .W64 (tri (.var 52)) (.lit 8)), 7, 0),
     (.bin .add .W64 (.var 56) (.bin .and .W64 (.var 36) (.var 57)), 8, 0)]

/-- **A group of the insert slot's search, before its position** (`L35`, directive `263`). -/
def c263 : Cut2 :=
  base 263 ([(.r14, .var 52), (.rax, .var 56), (.rcx, .var 57), (.r9, .var 58), (.rsi, .var 59)] ++
    insRegs) (frontWords ++ insHdr)

/-- **A group of the insert slot's search** (directive `266`): region 7 the group at `ctrl + R9`. -/
def c266 : Cut2 :=
  base 266 ([(.r14, .var 52), (.rax, .var 56), (.rcx, .var 57), (.r9, .var 58), (.rsi, .var 59)] ++
    insRegs) (frontWords ++ insHdr) [(60, 16)] [7] [(.bin .add .W64 (.var 56) (.var 58), 7, 0)]

/-- **The slot's control byte** (directive `231`): RDX the slot, region 7 its byte. -/
def c231 : Cut2 :=
  base 231 ([(.r14, .var 62), (.rax, .var 56), (.rcx, .var 57), (.rdx, .var 61)] ++ insRegs)
    (frontWords ++ insHdr) [(63, 1)] [7] [(.bin .add .W64 (.var 56) (.var 61), 7, 0)]

/-- **The fix-up's group** (`L37`, directive `302`): region 7 the first group (RAX, 16-aligned). -/
def c302 : Cut2 :=
  base 302 ([(.r14, .var 62), (.rax, .ptr 7 0), (.rcx, .var 57)] ++ insRegs) (frontWords ++ insHdr)
    [(56, 16)] [7] [] 0 [] [alignFact 7 16]

/-- **The fix-up's slot** (directive `306`): RDX the slot, region 7 its byte. -/
def c306 : Cut2 :=
  base 306 ([(.r14, .var 62), (.rax, .var 56), (.rcx, .var 57), (.rdx, .var 61)] ++ insRegs)
    (frontWords ++ insHdr) [(63, 1)] [7] [(.bin .add .W64 (.var 56) (.var 61), 7, 0)]

/-- **The slot's control bytes' writes** (directive `237`): RDI the mirror's position, RSI the old
control byte; region 7 the slot's byte, region 8 its mirror. -/
def c237 : Cut2 :=
  base 237 ([(.r14, .var 62), (.rax, .var 56), (.rcx, .var 57), (.rdx, .var 61), (.rdi, .var 64),
      (.rsi, .var 65)] ++ insRegs) (frontWords ++ insHdr) [(63, 1), (66, 1)] []
    [(.bin .add .W64 (.var 56) (.var 61), 7, 0), (.bin .add .W64 (.var 56) (.var 64), 8, -16)]

/-- **The bucket's write** (directive `244`): RCX `-3` times the slot plus one, RBX past the
bucket (region 7), RDX whether the slot was empty. -/
def c244 : Cut2 :=
  base 244 ([(.r14, .var 62), (.rax, .var 56), (.rcx, .var 67), (.rdx, .var 68), (.rbx, .ptr 7 24)] ++
      insRegs) (frontWords ++ insHdr) [(69, 24)] []
    [(.bin .add .W64 (.var 56) (.bin .mul .W64 (.var 67) (.lit 8)), 7, 24)]

/-- **The bounds panic** (`L43`, directive `256`). -/
def c256 : Cut2 := base 256 [] frontWords

end

end ProverX64V3Clmul.PlanNew
