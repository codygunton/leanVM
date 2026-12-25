module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# `GatheredPass::run`'s task closure: the cuts of `with_scratch`

The closure (`RunClosure0.code`, 1640 directives) from its entry to directive `102`: the pass and the
thread's `SCRATCH`, borrowed and its lines grown. The frame is region `0` (ghost `17`, 568 bytes):
`run_layers`' stack arguments and return address (56 bytes), the 456 bytes `subq` reserves, the six
pushes and the return address. In the body RSP is its offset `56`, so the code's `o(%rsp)` is the
region's offset `o + 56`. The regions, each with its base's ghost:

- `1`, the environment at RDI (`5`, 32 bytes): the pass, the window, the table, `basep`;
- `2`, `3`, the GOT slots of `memcpy` and `memset` (`18`, `19`);
- `4`, the pass (`20`, 193 bytes), from directive `13`;
- `5`, `SCRATCH`'s cell (`21`, 40 bytes): the borrow flag, the lines' capacity, buffer and length, the
  state byte; `6`, the window's header (`23`, 32 bytes); `7`, `basep`'s word (`24`, 8 bytes); all from
  directive `21`;
- `8`, the jump table `.LJTI627_0` (`25`, 16 bytes), a label region from the entry on. A label region
  is one of the entry's and an edge puts its new regions last, so the table is region `4` at the
  entry and at `13` and region `5` at `20` and `21` (`rs21`);
- `9`, born, at `71` only: a line (`44`, 64 bytes).

The ghosts of values: `22` `__tls_get_addr`'s result, `26` the table, `27` the scratch's words
(`stage_len + scratch_len`), `40` the lines' old length, `41` the lines to add, `42` the lines' buffer,
`43` the length read again, `45` the last new line's index, `46` the lines' words, `48` the lines needed;
at `102`, `30` `scratch_len`, `31` `stage_len`, `32` the lines' buffer, `33` the scratch's address, `34`
the stream byte.

The cuts: the entry `0`, `13`, after `__tls_get_addr` `20`, `21`, after `register` `1593`, the borrow
`27`, after `do_reserve_and_handle` `1608`, the lines' growth `52`, after `memset` `65`, the last new
line's zeroing `71`, the slices' checks `87`, and `102`, where the scratch is taken.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `with_scratch`'s thread-local `SCRATCH`. -/
def scratchLbl : Label :=
  "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL"

/-- `SCRATCH`'s `@DTPOFF`. -/
def dtpS : Sym := .label (scratchLbl ++ "@DTPOFF")

/-- The code's jumps (`jumpTable code`, written out: the closure has 1640 directives). -/
def jt : List (Nat × Nat) :=
  [(24, 1586), (26, 1596), (35, 87), (44, 81), (51, 1602), (58, 71), (80, 83), (89, 1571),
   (92, 1578), (103, 134), (106, 1516), (109, 1516), (133, 941), (137, 1516), (158, 166),
   (165, 1516), (184, 160), (187, 196), (195, 160), (200, 1550), (215, 225), (222, 233), (223, 262),
   (232, 262), (256, 245), (284, 305), (286, 1532), (289, 1558), (295, 343), (302, 189), (303, 351),
   (309, 1554), (313, 322), (320, 189), (321, 330), (329, 189), (334, 1562), (338, 394), (342, 398),
   (350, 189), (387, 374), (392, 364), (393, 189), (404, 411), (409, 406), (410, 189), (446, 437),
   (456, 431), (457, 189), (466, 1550), (473, 478), (477, 482), (487, 511), (510, 497), (518, 160),
   (521, 528), (527, 160), (546, 590), (568, 635), (571, 1532), (574, 1558), (580, 714), (587, 522),
   (588, 722), (613, 654), (616, 1532), (619, 1558), (625, 760), (632, 522), (633, 768), (639, 1554),
   (644, 672), (651, 522), (652, 680), (659, 1554), (663, 693), (670, 522), (671, 701), (679, 522),
   (684, 1562), (688, 806), (692, 810), (700, 522), (705, 1562), (709, 870), (713, 874), (721, 522),
   (753, 740), (758, 730), (759, 522), (767, 522), (799, 786), (804, 776), (805, 522), (815, 822),
   (820, 817), (821, 522), (857, 848), (868, 841), (869, 522), (879, 886), (884, 881), (885, 522),
   (921, 912), (932, 905), (933, 522), (940, 1516), (949, 956), (955, 935), (971, 951), (974, 982),
   (981, 951), (1001, 1159), (1017, 1203), (1020, 1029), (1028, 1203), (1059, 1095), (1061, 1128),
   (1090, 1083), (1093, 1024), (1123, 1116), (1126, 1024), (1157, 1150), (1158, 1021), (1182, 1225),
   (1184, 1532), (1187, 1541), (1193, 1303), (1200, 976), (1201, 1311), (1208, 1244), (1210, 1532),
   (1213, 1541), (1219, 1348), (1223, 1352), (1230, 1537), (1234, 1263), (1241, 976), (1242, 1271),
   (1248, 1537), (1254, 1283), (1261, 976), (1262, 1291), (1270, 976), (1274, 1546), (1278, 1392),
   (1282, 1396), (1290, 976), (1294, 1546), (1298, 1455), (1302, 1459), (1310, 976), (1341, 1328),
   (1346, 1319), (1347, 976), (1357, 976), (1386, 1373), (1390, 1365), (1391, 976), (1401, 1407),
   (1405, 1402), (1406, 976), (1442, 1433), (1453, 1427), (1454, 976), (1464, 1471), (1469, 1466),
   (1470, 976), (1504, 1494), (1514, 1488), (1515, 976), (1518, 1520), (1536, 1567), (1540, 1567),
   (1545, 1567), (1549, 1567), (1553, 1567), (1557, 1565), (1561, 1565), (1570, 1584), (1577, 1584),
   (1588, 1599), (1595, 27), (1610, 52), (1612, 1631), (1614, 1631), (1616, 1631), (1618, 1631),
   (1625, 1631), (1627, 1631), (1629, 1631), (1633, 1635)]

/-- The calls of stop entries on the way to `102` (`slice_index_fail`, `panic_fmt`,
`panic_already_borrowed`, `panic_access_error`). -/
def scrStops : List Nat := [1576, 1583, 1598, 1601]

/-- The cuts the walks of `with_scratch` stop at. -/
def scrCuts : List Nat := [13, 20, 21, 27, 52, 65, 71, 87, 102, 1593, 1608] ++ scrStops

/-- `-1`, as the code's literal. -/
def m1 : Nat := 18446744073709551615

/-- The frame's size below the entry's RSP. -/
abbrev fsz : Nat := 560

/-- The pass's jump table on its rows' count. -/
def jtLbl : Label := ".LJTI627_0"

/-- The entry's label regions: the GOT slots of `memcpy` and `memset`, the jump table. -/
def entryLabs : List (Label × Nat) := gotLabs ["memcpy", "memset"] ++ [(jtLbl, 16)]

/-- The entry: the frame (region 0), the environment at RDI (region 1), the label regions. -/
def entry : Cut2 :=
  Cut2.entry fsz [(5, 32)] entryLabs (gotWords 1 ["memcpy", "memset"]) 0 [1, 2, 3, 4]

/-- The pushed registers and the return address, in the frame. -/
def savedWords : List Write :=
  [⟨0, 560, 8, .var 16⟩, ⟨0, 552, 8, .var 7⟩, ⟨0, 544, 8, .var 15⟩, ⟨0, 536, 8, .var 14⟩,
    ⟨0, 528, 8, .var 13⟩, ⟨0, 520, 8, .var 12⟩, ⟨0, 512, 8, .var 1⟩]

/-- The GOT slots' words. -/
def gotWords2 : List Write := [⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 0, 8, .label "memset"⟩]

/-- The label regions, the jump table at region `r`. -/
def labsAt (r : Nat) : List (Label × Nat) :=
  [("memcpy@GOTPCREL", 2), ("memset@GOTPCREL", 3), (jtLbl, r)]

/-- The regions the entry and every cut begin with. -/
def rs0 : List (Nat × Nat) := [(17, 568), (5, 32), (18, 8), (19, 8)]

/-- The regions from the borrow on: and the pass, the cell, the window's header, `basep`'s word, the
jump table. -/
def rsG : List (Nat × Nat) := rs0 ++ [(20, 193), (21, 40), (23, 32), (24, 8), (25, 16)]

/-- The read-only regions: all but the frame and the cell. -/
def roG : List Nat := [1, 2, 3, 4, 6, 7, 8]

/-- The label regions from the borrow on. -/
def labsG : List (Label × Nat) := labsAt 8

/-- The addresses of the regions from `4`, as the ghosts and as the loads that read them. -/
def aliasesG : List (Sym × Nat × Int) :=
  [(.var 20, 4, 0), (.load 1 0 8, 4, 0), (.var 21, 5, 0), (.var 23, 6, 0), (.load 1 8 8, 6, 0),
    (.var 24, 7, 0), (.load 1 24 8, 7, 0)]

/-- The frame's words every cut keeps: `hi`, the window. -/
def keepWords : List Write := [⟨0, 264, 8, .var 3⟩, ⟨0, 272, 8, .var 23⟩]

/-- The common fields of the prologue's cuts, the pass at region `p` and the jump table at `j`. -/
def pro (i p j : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs
  regs := (.rsp, .ptr 0 56) :: regs
  words := savedWords ++ gotWords2 ++ keepWords ++ ⟨0, 112, 8, .var 4⟩ :: words
  aliases := [(.var 20, p, 0), (.load 1 0 8, p, 0)]
  dirty := [(0, 0, 560)]
  labels := labsAt j
  ro := [1, 2, 3, 4, 5]
  ret := ret

/-- **The pass a region** (directive `13`): R15 the pass. -/
def c13 : Cut2 :=
  pro 13 5 4 (rs0 ++ [(25, 16), (20, 193)]) [(.r15, .var 20), (.rdi, .ptr 1 0)] [] 20

/-- The registers `with_scratch` keeps: R13 the scratch's words, R12 the table, R15 the pass. -/
def keepRegs : List (Reg64 × Sym) := [(.r13, .var 27), (.r12, .var 26), (.r15, .var 20)]

/-- **After `__tls_get_addr`** (directive `20`): RAX its result. -/
def c20 : Cut2 :=
  pro 20 4 5 (rs0 ++ [(20, 193), (25, 16)]) ((.rax, .var 22) :: keepRegs) [⟨0, 248, 8, .var 24⟩]

/-- The regions at directive `21`: the cell, the window's header and `basep`'s word new. -/
def rs21 : List (Nat × Nat) := rs0 ++ [(20, 193), (25, 16), (21, 40), (23, 32), (24, 8)]

/-- The addresses of directive `21`'s regions; the state byte's as that directive computes it from
`__tls_get_addr`'s result. -/
def aliases21 : List (Sym × Nat × Int) :=
  [(.var 20, 4, 0), (.load 1 0 8, 4, 0), (.var 21, 6, 0),
    (.bin .add .W64 (.var 22) (.bin .add .W64 dtpS (.lit 32)), 6, 32), (.var 23, 7, 0),
    (.load 1 8 8, 7, 0), (.var 24, 8, 0), (.load 1 24 8, 8, 0)]

/-- **The cell a region** (directive `21`): RAX `__tls_get_addr`'s result, RBX the cell. -/
def c21 : Cut2 :=
  { pro 21 4 5 rs21 ([(.rax, .var 22), (.rbx, .var 21)] ++ keepRegs) [⟨0, 248, 8, .var 24⟩] 1593 with
    aliases := aliases21
    ro := [1, 2, 3, 4, 5, 7, 8] }

/-- The common fields of the cuts from the borrow on: the extra aliases `al` first. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := []) (ret : Nat := 0)
    (rs : List (Nat × Nat) := rsG) (al : List (Sym × Nat × Int) := []) (born : List Nat := [])
    (bounds : List (Sym × Nat) := []) (ro : List Nat := roG) (rsp : Nat := 56) : Cut2 where
  i := i
  rs := rs
  regs := (.rsp, .ptr 0 rsp) :: regs
  words := savedWords ++ gotWords2 ++ keepWords ++ ⟨0, 248, 8, .var 24⟩ :: ⟨0, 200, 8, .var 21⟩ :: words
  aliases := al ++ aliasesG
  bounds := bounds
  dirty := [(0, 0, 560), (5, 0, 40)]
  labels := labsG
  ro := ro
  born := born
  ret := ret

/-- `lo`'s word in the frame. -/
def loWord : List Write := [⟨0, 112, 8, .var 4⟩]

/-- **After `register`** (directive `1593`): RBX the cell. -/
def c1593 : Cut2 := base 1593 ((.rbx, .var 21) :: keepRegs) loWord

/-- **The borrow** (directive `27`): RBX the cell. -/
def c27 : Cut2 := base 27 ((.rbx, .var 21) :: keepRegs) loWord 1608

/-- The frame's words from the borrow on: `lo`, the pass, the table. -/
def borrowWords : List Write := loWord ++ [⟨0, 80, 8, .var 20⟩, ⟨0, 216, 8, .var 26⟩]

/-- The lines the scratch needs, `⌈words / 8⌉`, as directives `36` to `41` compute it. -/
def needS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.var 27) (.lit 3)) (.lit m1))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.var 27)) (.lit 7)) (.lit 1)) (.lit 1) (.lit 0))

/-- The registers of the lines' growth: RBX the lines needed (ghost `48`), R14 the old length, R15 the
lines to add, R13 the scratch's words. -/
def growRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 48), (.r14, .var 40), (.r15, .var 41), (.r13, .var 27)]

/-- **After `do_reserve_and_handle`** (directive `1608`). -/
def c1608 : Cut2 := base 1608 growRegs borrowWords

/-- **The lines' growth** (directive `52`): RCX the cell, R12 the first line to zero. -/
def c52 : Cut2 := base 52 ([(.rcx, .var 21), (.r12, .var 43)] ++ growRegs) borrowWords 65

/-- **After `memset`** (directive `65`): RBP the lines' buffer, R12 the old length. -/
def c65 : Cut2 :=
  base 65 [(.rbp, .var 42), (.r12, .var 43), (.r15, .var 41), (.r13, .var 27)] borrowWords

/-- **The last new line's zeroing** (directive `71`): RDI the line (region `9`, born, 64 bytes,
32-aligned), R12 its index. -/
def c71 : Cut2 :=
  base 71 [(.rdi, .ptr 9 0), (.r12, .var 45), (.r13, .var 27)] borrowWords
    (rs := rsG ++ [(44, 64)]) (born := [9]) (bounds := [alignFactAt 9 0 32])

/-- **The slices' checks** (directive `87`): RSI the scratch's words, RBX the lines' words. -/
def c87 : Cut2 :=
  base 87 [(.rsi, .var 27), (.rbx, .var 46), (.r15, .var 20), (.r12, .var 26)] borrowWords

/-- The frame's words of the scratch taken: `scratch_len`, `stage_len`, the buffer, the scratch's
address, the stream byte. -/
def takenWords : List Write :=
  borrowWords ++ [⟨0, 152, 8, .var 30⟩, ⟨0, 128, 8, .var 31⟩, ⟨0, 104, 8, .var 32⟩,
    ⟨0, 120, 8, .var 33⟩, ⟨0, 71, 1, .var 34⟩]

/-- **The scratch taken** (directive `102`): R15 the pass, R12 the table. -/
def c102 : Cut2 := base 102 [(.r15, .var 20), (.r12, .var 26)] takenWords

end

end ProverX64V3Clmul.Ntt.Gathered
