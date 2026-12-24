module

public import Elf.X64.Sym.Cfg.Got
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Contract

/-!
# `next` (x86-64): the cuts

The numbering iterator's `next`, ingested as `ProverX64V3Clmul.Execute.ExecutePlanNext`, by its
cuts (`Elf.X64.Sym.Cfg.Cut2`).

Region 0 is the frame: the 144 bytes below the entry's RSP (six pushes, 88 bytes of locals, a
callee's return slot) and the return address. A body offset `x` (from RSP after the prologue) is
frame offset `x + 8`: the spills of the probe at 8 (the map's header), 16 (the stride), 24 (the
mask), 32 (the hash), 40 (`h2`), 48 (the matches left), 56 (the group's bytes) and 72 (`h2` in each
byte). Region 1 is the iterator (RDI, 72 bytes), regions 2, 3 label regions: `.LCPI557_0` and
`bcmp`'s GOT slot. Past the entry, regions 4 to 6 are the captures: the `FastMap`'s header (ghost
22), the names' `Vec` (23), the flag (24). From region 7 on a cut has windows.

The ghosts past the entry's:
- the iterator: 25, 26 the current list's hints' cursor and end; 27, 28 the lists' cursor and end;
  29 the hint; 30 the hints' cursor past it;
- the name's hash: 31 its pointer, 32 its length; 33 the hash so far, 34 the bytes' cursor, 35 the
  even count of bytes left; 36 the hash;
- the probe: 38 the control bytes, 39 the mask, 40 the group's position (before the mask), 41 the
  stride, 42 and 43 the group's bytes, 44 the matches left, 46 the masked position, 47 `h2` in each
  byte; 48 the name's index (the found path);
- the insert: 49 the names' length, 50 the insert's group position, 51 the stride, 52 the special
  bytes left, 53 the slot, 54 its old control byte;
- the windows' bases: 60 to 69; 72 the iterator's front at `outer` (null).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 144

/-- The label regions: `.LCPI557_0` and `bcmp`'s GOT slot. -/
def labs : List (Label × Nat) := [(nextPoolLabel, 16), (gotLabel "bcmp", 8)]

/-- The label regions' words, and `back`'s null cursor at the iterator's `56`. -/
def labWords : List Write :=
  [⟨2, 0, 8, .lit 0⟩, ⟨2, 8, 8, .lit 18446744073709551615⟩, ⟨3, 0, 8, .label "bcmp"⟩,
    ⟨1, 56, 8, .lit 0⟩]

/-- The iterator's words the entry reads, as they are (the walk from the entry knows them). -/
def iterWords : List Write :=
  [⟨1, 0, 8, .load 1 0 8⟩, ⟨1, 8, 8, .load 1 8 8⟩, ⟨1, 16, 8, .load 1 16 8⟩,
    ⟨1, 24, 8, .load 1 24 8⟩, ⟨1, 32, 8, .load 1 32 8⟩, ⟨1, 40, 8, .load 1 40 8⟩,
    ⟨1, 48, 8, .load 1 48 8⟩]

/-- The read-only regions every cut has: the label regions. -/
def baseRo : List Nat := [2, 3]

/-- The facts every cut has: the pool 16-aligned, the frame's 16-byte spills aligned. -/
def baseBounds : List (Sym × Nat) := [alignFact 2 16, alignFactAt 0 56 16, alignFactAt 0 72 16]

/-- The entry: the frame, the iterator at RDI, the label regions. -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 72)] labs (labWords ++ iterWords) 0 baseRo baseBounds

/-- The regions every cut past the entry has. -/
def baseRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 72), (18, 16), (19, 8), (22, 32), (23, 24), (24, 1)]

/-- The label regions' places. -/
def baseLabels : List (Label × Nat) := [(nextPoolLabel, 2), (gotLabel "bcmp", 3)]

/-- The frame's words: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 144, 8, .var 16⟩, ⟨0, 136, 8, .var Reg64.rbp.idx⟩, ⟨0, 128, 8, .var Reg64.r15.idx⟩,
    ⟨0, 120, 8, .var Reg64.r14.idx⟩, ⟨0, 112, 8, .var Reg64.r13.idx⟩,
    ⟨0, 104, 8, .var Reg64.r12.idx⟩, ⟨0, 96, 8, .var Reg64.rbx.idx⟩]

/-- The iterator's captures, as the code reads them (ghosts 22 to 24): the map's header, the names'
`Vec`, the flag. -/
def capAliases : List (Sym × Nat × Int) := [(.var 22, 4, 0), (.var 23, 5, 0), (.var 24, 6, 0)]

/-- The iterator's captures' words: the map's header, the names' `Vec`, the flag. -/
def capWords : List Write := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨1, 16, 8, .var 24⟩]

/-- The words every cut past the entry knows. -/
def bodyWords : List Write := frameWords ++ labWords ++ capWords

/-- The registers every cut past the entry keeps: RSP, and RDI the iterator up to the insert. -/
def bodyRegs (rdi : Bool) : List (Reg64 × Sym) :=
  if rdi then [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)] else [(.rsp, .ptr 0 8)]

/-- The ranges a cut past the entry may have changed: the frame and the caller's objects (the
iterator, the map's header, the names' `Vec`, the flag). -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, frameSize), (1, 0, 72), (4, 0, 32), (5, 0, 24), (6, 0, 1)]

/-- A cut past the entry with windows `more`. -/
def bodyCut (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (aliases : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (ret : Nat := 0)
    (vregs : List (RegMm × List Sym) := []) (bounds : List (Sym × Nat) := []) (rdi : Bool := true) :
    Cut2 where
  i := i
  rs := baseRs ++ more
  regs := regs ++ bodyRegs rdi
  vregs := vregs
  words := bodyWords ++ words
  bounds := baseBounds ++ bounds
  aliases := capAliases ++ aliases
  labels := baseLabels
  ro := baseRo ++ ro
  born := born
  dirty := dirtyRs
  ret := ret

/-! ## The iterator -/

/-- `.LBB557_2`: the current list's hints' cursor (ghost 25) and end (26). -/
def front : Cut2 :=
  bodyCut 16 [] [(.rcx, .var 25), (.r8, .var 26), (.rdx, .lit 0), (.rsi, .var 27), (.rax, .var 28)]
    [⟨1, 24, 8, .var 27⟩, ⟨1, 32, 8, .var 28⟩, ⟨1, 40, 8, .var 25⟩, ⟨1, 48, 8, .var 26⟩]

/-- The words of the iterator with the front null (ghost 72, `0`). -/
def outerWords : List Write := [⟨1, 24, 8, .var 27⟩, ⟨1, 32, 8, .var 28⟩, ⟨1, 40, 8, .var 72⟩]

/-- `.LBB557_3`: the lists' cursor (27) and end (28), the front null. -/
def outer : Cut2 :=
  bodyCut 22 [] [(.rsi, .var 27), (.rax, .var 28), (.rdx, .lit 0)] outerWords

/-- Past the lists' checks: region 7 the list's first 16 bytes at the cursor. -/
def list : Cut2 :=
  bodyCut 27 [(27, 16)] [(.rsi, .ptr 7 0), (.rax, .var 28), (.rdx, .lit 0)] outerWords (ro := [7])

/-! ## The hint and its name's hash -/

/-- The iterator's words past the hint: the lists' cursor and end, the hints' cursor past it and
their end. -/
def hintWords : List Write :=
  [⟨1, 24, 8, .var 27⟩, ⟨1, 32, 8, .var 28⟩, ⟨1, 40, 8, .var 30⟩, ⟨1, 48, 8, .var 26⟩]

/-- `.LBB557_10`: region 7 the hint's 40 bytes (ghost 29). -/
def hint : Cut2 :=
  bodyCut 50 [(29, 40)] [(.rcx, .ptr 7 0)] hintWords (ro := [7])

/-- `Fold`'s multiplier, `0x9e3779b97f4a7c15`. -/
def foldK : Sym := .lit 11400714819323198485

/-- The registers of the hash: the map's header, the name's pointer and length, the multiplier. -/
def hashRegs : List (Reg64 × Sym) := [(.r10, .var 22), (.r11, .var 31), (.rcx, foldK)]

/-- `.LBB557_17`: two bytes at the cursor (ghost 34, region 7), the hash so far (33), the even count
left (35), the length in RBX (32). -/
def hashLoop : Cut2 :=
  bodyCut 89 [(34, 2)] ((.rdx, .var 33) :: (.rsi, .ptr 7 0) :: (.r8, .var 35) :: (.rbx, .var 32) ::
    hashRegs) hintWords (ro := [7])

/-- `.LBB557_19`: the last byte (region 7 at the cursor), the length in R8. -/
def hashOdd : Cut2 :=
  bodyCut 105 [(34, 1)] ((.rdx, .var 33) :: (.rsi, .ptr 7 0) :: (.r8, .var 32) :: hashRegs)
    hintWords (ro := [7])

/-- `.LBB557_21`: RDX the hash's last input (ghost 33, the state with `0xff`). -/
def hashed : Cut2 :=
  bodyCut 113 [] ((.rdx, .var 33) :: (.r8, .var 32) :: hashRegs) hintWords

/-! ## The probe -/

/-- The key's `h2`. -/
def h2S : Sym := .bin .shr .W64 (.var 36) (.lit 57)

/-- The probe's registers: the map's header, the name, the hash, `h2`, the control bytes, the mask,
the stride. -/
def probeRegs : List (Reg64 × Sym) :=
  [(.r10, .var 22), (.r11, .var 31), (.r8, .var 32), (.r9, .var 36), (.r13, h2S), (.r15, .var 38),
    (.rdx, .var 39), (.rsi, .var 41)]

/-- `h2` in each byte (XMM1, ghost 47), all ones (XMM2). -/
def probeVregs : List (RegMm × List Sym) :=
  [(.mm1, [.var 47, .var 47]), (.mm2, [.lit 18446744073709551615, .lit 18446744073709551615])]

/-- The map's header as the probe knows it: `ctrl`, `bucket_mask`. -/
def mapWords : List Write := [⟨4, 0, 8, .var 38⟩, ⟨4, 8, 8, .var 39⟩]

/-- The group's address: `ctrl + (pos & mask)`. -/
def groupS : Sym := .bin .add .W64 (.var 38) (.bin .and .W64 (.var 40) (.var 39))

/-- `.LBB557_22`: a group (position ghost 40); region 7 its 16 control bytes (ghost 60), in a block
of the table. -/
def group : Cut2 :=
  bodyCut 125 [(60, 16)] ((.rbp, .var 40) :: probeRegs) hintWords
    (aliases := [(groupS, 7, 0)]) (ro := [7]) (born := [7]) (vregs := probeVregs)

/-- `.LBB557_22` in the empty table: the group the static empty group (region 7, read-only). -/
def group0 : Cut2 :=
  bodyCut 125 [(60, 16)] ((.rbp, .var 40) :: probeRegs) hintWords
    (aliases := [(groupS, 7, 0)]) (ro := [7]) (vregs := probeVregs)

/-- The probe's spills: the map's header, the stride, the mask, the hash, `h2`, the group's bytes,
`h2` in each byte. -/
def spillWords : List Write :=
  [⟨0, 8, 8, .var 22⟩, ⟨0, 16, 8, .var 41⟩, ⟨0, 24, 8, .var 39⟩, ⟨0, 32, 8, .var 36⟩,
    ⟨0, 40, 8, h2S⟩, ⟨0, 56, 8, .var 42⟩, ⟨0, 64, 8, .var 43⟩, ⟨0, 72, 8, .var 47⟩,
    ⟨0, 80, 8, .var 47⟩]

/-- The bucket of the lowest match left: `(pos + tzcnt matches) & mask`. -/
def matchS : Sym := .bin .and .W64 (.bin .add .W64 (.var 46) (.un .ctz .W32 (.var 44))) (.var 39)

/-- The bucket's end: `ctrl - 24 bucket`. -/
def bucketEndS : Sym :=
  .bin .add .W64 (.var 38) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 matchS)
    (.bin .mul .W64 (.un .neg .W64 matchS) (.lit 2))) (.lit 8))

/-- `.LBB557_24`: the matches left (ghost 44, RAX), the masked position (46, RBP); region 7 the
bucket's 24 bytes (ghost 61) below its end. -/
def hits : Cut2 :=
  bodyCut 139 [(61, 24)] ((.rax, .var 44) :: (.rbp, .var 46) :: probeRegs)
    (hintWords ++ spillWords)
    (aliases := [(bucketEndS, 7, 24)]) (ro := [7]) (born := [7])
    (vregs := probeVregs ++ [(.mm3, [.var 42, .var 43])]) (ret := 157)

/-- After `bcmp` (157): RBX the bucket's end, the matches left at 48. -/
def compared : Cut2 :=
  bodyCut 157 [(61, 24)] ((.rbx, bucketEndS) :: (.rbp, .var 46) :: (.r12, .ptr 1 0) ::
      (.r13, .var 32) :: (.r14, .var 31) :: (.r15, .var 38) :: [])
    (hintWords ++ spillWords ++ [⟨0, 48, 8, .var 44⟩]) (aliases := [(bucketEndS, 7, 24)]) (ro := [7])
    (born := [7]) (ret := 261) (rdi := false)

/-! ## The name's count -/

/-- `.LBB557_41`: the name's index (ghost 48, RDX); region 7 its 24 bytes (ghost 62). -/
def found : Cut2 :=
  bodyCut 190 [(62, 24)] [(.rdx, .var 48), (.r12, .var 23)] hintWords
    (aliases := [(.bin .add .W64 (.load 5 8 8) (.bin .mul .W64
      (.bin .add .W64 (.var 48) (.bin .mul .W64 (.var 48) (.lit 2))) (.lit 8)), 7, 0)])
    (born := [7]) (rdi := false)

/-! ## The insert -/

/-- The insert's registers: the map's header, the name, the hash, `h2`. -/
def insRegs : List (Reg64 × Sym) :=
  [(.r10, .var 22), (.r11, .var 31), (.r8, .var 32), (.r9, .var 36), (.r13, h2S)]

/-- `.LBB557_29`: the key not in the map (its call of `reserve_rehash` returns to 281). -/
def absent : Cut2 :=
  bodyCut 204 [] insRegs hintWords (ret := 281)

/-- After `reserve_rehash` (281). -/
def rehashed : Cut2 :=
  bodyCut 281 [] [(.rbp, .var 36), (.r12, .var 32), (.r15, .var 31), (.r14, .var 22),
    (.rbx, .ptr 1 0), (.r13, h2S)] hintWords (rdi := false)

/-- `.LBB557_32`: the names' `Vec` full (its length, ghost 49, in R14), before `grow_one` (its
call returns to 297). -/
def growCall : Cut2 :=
  bodyCut 290 [] ((.r12, .var 23) :: (.r14, .var 49) :: insRegs) hintWords (ret := 297)

/-- After `grow_one` (297): the names' `Vec` grown. -/
def grown : Cut2 :=
  bodyCut 297 [] [(.rbx, .var 36), (.rbp, .var 32), (.r15, .var 31), (.r12, .var 23),
    (.r14, .var 49), (.r13, h2S)] (hintWords ++ [⟨0, 8, 8, .var 22⟩]) (rdi := false)

/-- `.LBB557_33`: the names' length (ghost 49, R14); region 7 the new name's 24 bytes (ghost 63). -/
def push : Cut2 :=
  bodyCut 211 [(63, 24)] ((.r12, .var 23) :: (.r14, .var 49) :: insRegs) hintWords
    (aliases := [(.bin .add .W64 (.load 5 8 8) (.bin .mul .W64
      (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 8)), 7, 0)])
    (born := [7]) (rdi := false)

/-- The insert's registers past the push: the names' new length in R14. -/
def slotRegs : List (Reg64 × Sym) :=
  [(.r12, .var 23), (.r14, .bin .add .W64 (.var 49) (.lit 1))] ++ insRegs

/-- The words the insert knows. -/
def insWords : List Write := hintWords

/-- Past the push (219): the first group of the insert's probe at `ctrl + (hash & mask)`, region 7
(ghost 64). -/
def slot0 : Cut2 :=
  bodyCut 219 [(64, 16)] slotRegs insWords
    (aliases := [(.bin .add .W64 (.load 4 0 8) (.bin .and .W64 (.var 36) (.load 4 8 8)), 7, 0)])
    (ro := [7]) (born := [7]) (rdi := false)

/-- `.LBB557_35`: a later group of the insert's probe (position ghost 50, stride 51); region 7 its
bytes at `ctrl + ((pos + stride) & mask)` (ghost 65). -/
def slotNext : Cut2 :=
  bodyCut 263 [(65, 16)] ((.r9, .var 50) :: (.rsi, .var 51) :: (.rax, .var 38) :: (.rcx, .var 39) ::
      slotRegs.filter (·.1 != .r9)) insWords
    (aliases := [(.bin .add .W64 (.var 38) (.bin .and .W64 (.bin .add .W64 (.var 51) (.var 50))
      (.var 39)), 7, 0)]) (ro := [7]) (born := [7]) (rdi := false)

/-- `.LBB557_36`: the group's special bytes (ghost 52) at the masked position (50); region 7 the
lowest's control byte (ghost 66). -/
def slotHit : Cut2 :=
  bodyCut 226 [(66, 1)] ((.rdx, .var 52) :: (.r9, .var 50) :: (.rax, .var 38) :: (.rcx, .var 39) ::
      slotRegs.filter (·.1 != .r9)) insWords
    (aliases := [(.bin .add .W64 (.var 38) (.bin .and .W64 (.bin .add .W64 (.var 50)
      (.un .ctz .W32 (.var 52))) (.var 39)), 7, 0)]) (ro := [7]) (born := [7]) (rdi := false)

/-- The names' length less one, R14 past `decl %r14d`: the new name's index. -/
def r14S : Sym := .bin .sub .W32 (.bin .add .W64 (.var 49) (.lit 1)) (.lit 1)

/-- The insert's registers past `decl %r14d`. -/
def slotRegs' : List (Reg64 × Sym) := (.r14, r14S) :: slotRegs.filter (·.1 != .r14)

/-- `.LBB557_37`: the fix-up; region 7 the first group (at `ctrl`, ghost 67). -/
def fixup : Cut2 :=
  bodyCut 302 [(67, 16)] ((.rax, .var 38) :: (.rcx, .var 39) :: slotRegs'.filter (·.1 != .r9))
    insWords (aliases := [(.var 38, 7, 0)]) (ro := [7]) (born := [7]) (rdi := false)
    (bounds := [alignFact 7 16])

/-- Past the fix-up's `tzcnt` (306): the first group's lowest special byte (ghost 55, RDX); region
7 its control byte (ghost 59). -/
def fixByte : Cut2 :=
  bodyCut 306 [(59, 1)] ((.rdx, .var 55) :: (.rax, .var 38) :: (.rcx, .var 39) ::
      slotRegs'.filter (·.1 != .r9)) insWords
    (aliases := [(.bin .add .W64 (.var 38) (.var 55), 7, 0)]) (ro := [7]) (born := [7])
    (rdi := false)

/-- `.LBB557_38`: the slot (ghost 53, RDX) and its old control byte (54, SIL); region 7 its control
byte (ghost 68). -/
def store : Cut2 :=
  bodyCut 234 [(68, 1)] ((.rdx, .var 53) :: (.rsi, .var 54) :: (.rax, .var 38) :: (.rcx, .var 39) ::
      (.r14, r14S) :: (slotRegs.filter (fun q => q.1 != .r14 && q.1 != .r9)))
    insWords (aliases := [(.bin .add .W64 (.var 38) (.var 53), 7, 0)]) (born := [7]) (rdi := false)

/-- The slot's bucket's end: `ctrl - 24 slot`. -/
def bucketEnd2S : Sym :=
  .bin .add .W64 (.var 38) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 (.var 53))
    (.bin .mul .W64 (.un .neg .W64 (.var 53)) (.lit 2))) (.lit 8))

/-- The mirror's position less 16: `(slot - 16) & mask`. -/
def mirrorS : Sym :=
  .bin .and .W64 (.bin .add .W64 (.var 53) (.lit 18446744073709551600)) (.var 39)

/-- Past the slot's byte (238): region 7 the mirror's byte (ghost 69), region 8 the bucket's 24 bytes
(ghost 61). -/
def mirror : Cut2 :=
  bodyCut 238 [(69, 1), (61, 24)] ((.rdx, .var 53) :: (.rsi, .var 54) :: (.rax, .var 38) ::
      (.rdi, mirrorS) :: (.r14, r14S) ::
      (slotRegs.filter (fun q => q.1 != .r14 && q.1 != .r9))) insWords
    (aliases := [(.bin .add .W64 (.var 38) mirrorS, 7, -16), (bucketEnd2S, 8, 24)]) (born := [7, 8])
    (ret := 261) (rdi := false)

/-- The cuts of the walks. -/
def cuts : List Nat :=
  [16, 22, 27, 50, 89, 105, 113, 125, 139, 157, 190, 204, 211, 219, 226, 234, 238, 263, 281, 290,
    297, 302, 306]

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
