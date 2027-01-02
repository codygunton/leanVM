module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverAsm.Statement.Runtime.Pool
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence

/-!
# `segments::run`'s serial part (x86-64): the templates' base

Part (a) of `segments::run` (`Execute.SegmentsRun.code`, directives `1`-`1902`, and the cold blocks
its branches reach) is proved by its own table of symbolic cuts (`Cut2`), whose first is the
loop's head `Head` (`Top.Cuts`, directive `44`). This module fixes what every template of the part
shares.

The frame (region 0, ghost 17): `frameSize = 2448` bytes below the entry's RSP (six pushes, 2392
bytes of locals, the callees' return slot) and the return address. RSP in the body is
`.ptr 0 8`: a body offset `x` (`x(%rsp)`) is frame offset `x + 8`. The pushed registers are at
frame offsets `2400` (RBX) to `2440` (RBP), the return address at `2448`.

The regions every cut has (`baseRs`):

| region | ghost | bytes | what |
|---|---|---|---|
| 0 | 17 | 2456 | the frame |
| 1 | RDI | 104 | the result (`walkResBytes`) |
| 2 | RSI | 48 | the plan's header (read-only) |
| 3 | RDX | 768 | the `Mem` (`memBytes`) |
| 4 | RCX | 288 | the `Run` (`runBytes`) |
| 5 | R8 | 24 | the Keccak steps' `Vec` |
| 6-9 | 18-21 | 8 | the GOT slots of `malloc`, `free`, `calloc`, `bcmp` (read-only) |
| 10, 11 | 22, 23 | 16 | `.LCPI485_0`, `.LCPI485_1` (read-only) |
| 12 | 24 | 20 | `TOPOLOGY` (read-only) |

Ghosts: 0 to 15 the entry's registers, 16 the return address, 17 the frame's base, 18 to 24 the
label regions; 40 to 43 the plan's words `8`, `16`, `40`, `32` (the marks' pointer and length, the
loops' length and pointer), 44 `IN_TASK`'s address; from 45 on, each cut's own.

The frame's words at the loop's head (`headW`): `Top.HeadSlots`' at frame offsets (body offset
plus 8).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 2448

/-- The GOT slots part (a) calls through. -/
def gotSyms : List Label := ["malloc", "free", "calloc", "bcmp"]

/-- `.LCPI485_0`: the reduction table of `GF(2^64)`'s products (`vpshufb`). -/
def lcpi0 : Label := ".LCPI485_0"

/-- `.LCPI485_1`: the `Stop::At` template's first 16 bytes (`vpinsrd`). -/
def lcpi1 : Label := ".LCPI485_1"

/-- The label regions: the GOT slots, the two constants, `TOPOLOGY`. -/
def labs : List (Label × Nat) :=
  gotLabs gotSyms ++ [(lcpi0, 16), (lcpi1, 16), (ProverAsm.Runtime.topologyLabel, 20)]

/-- The label regions' words: the GOT slots'. -/
def labWords : List Write := gotWords 5 gotSyms

/-- The read-only regions every cut has. (`TOPOLOGY`, region 12, among them: its `OnceLock`'s
initialization, called at 1675, is not reached, its `Once` word being `0`, `TopologyAt`, from
`Sofar.pool`.) -/
def baseRo : List Nat := [2, 6, 7, 8, 9, 10, 11, 12]

/-- The regions every cut has. -/
def baseRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 104), (Reg64.rsi.idx, 48), (Reg64.rdx.idx, 768),
    (Reg64.rcx.idx, 288), (Reg64.r8.idx, 24), (18, 8), (19, 8), (20, 8), (21, 8), (22, 16),
    (23, 16), (24, 20)]

/-- The label regions' places. -/
def baseLabels : List (Label × Nat) :=
  [(gotLabel "malloc", 6), (gotLabel "free", 7), (gotLabel "calloc", 8), (gotLabel "bcmp", 9),
    (lcpi0, 10), (lcpi1, 11), (ProverAsm.Runtime.topologyLabel, 12)]

/-- The pushed registers and the return address. -/
def frameWords : List Write :=
  [⟨0, 2448, 8, .var 16⟩, ⟨0, 2440, 8, .var Reg64.rbp.idx⟩, ⟨0, 2432, 8, .var Reg64.r15.idx⟩,
    ⟨0, 2424, 8, .var Reg64.r14.idx⟩, ⟨0, 2416, 8, .var Reg64.r13.idx⟩,
    ⟨0, 2408, 8, .var Reg64.r12.idx⟩, ⟨0, 2400, 8, .var Reg64.rbx.idx⟩]

/-- `.Lanon.fa7bb112913a791c48da4d7d7df50f96.331`, whose address the head keeps at `432`. -/
def anon331 : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.331"

/-- The frame's words at the loop's head (`Top.HeadSlots`), at frame offsets. -/
def headW : List Write :=
  [⟨0, 16, 8, .ptr 3 0⟩, ⟨0, 128, 8, .ptr 4 0⟩, ⟨0, 280, 8, .ptr 5 0⟩, ⟨0, 328, 8, .ptr 1 0⟩,
    ⟨0, 448, 8, .ptr 2 0⟩, ⟨0, 1024, 8, .var 40⟩, ⟨0, 768, 8, .var 41⟩, ⟨0, 760, 8, .var 42⟩,
    ⟨0, 1016, 8, .var 43⟩, ⟨0, 984, 8, .ptr 3 696⟩, ⟨0, 664, 8, .ptr 3 48⟩,
    ⟨0, 976, 8, .ptr 3 728⟩, ⟨0, 1008, 8, .ptr 4 24⟩, ⟨0, 1000, 8, .ptr 4 48⟩,
    ⟨0, 72, 8, .var 44⟩, ⟨0, 752, 8, .lit 0⟩, ⟨0, 992, 8, .lit 36028797018963966⟩,
    ⟨0, 440, 8, .label anon331⟩]

/-- The words every cut keeps. (The plan's header, region 2, has none: the code reads its words
only at the entry, into the frame, `headW`.) -/
def baseW : List Write := frameWords ++ headW ++ labWords

/-- The frame's 16-byte spills (`vmovdqa`): body offsets `128`, `480`, `896`, `912`, `1744` are
multiples of 16 (the base is `8` modulo `16`); `.LCPI485_0` and `.LCPI485_1` (regions 10, 11) are
16-aligned. -/
def spillAligned : List (Sym × Nat) :=
  [alignFactAt 0 136 16, alignFactAt 0 488 16, alignFactAt 0 904 16, alignFactAt 0 920 16,
    alignFactAt 0 1752 16, alignFact 10 16, alignFact 11 16]

/-- The regions that are born at every cut: all but the five writable ones (the frame, the result,
the objects), whose bytes are the outer memory's complement (`Bridge`). -/
def baseBorn : List Nat := [2, 6, 7, 8, 9, 10, 11, 12]

/-- The writable regions, whole: every cut's dirty ranges. -/
def writable : List (Nat × Nat × Nat) :=
  [(0, 0, frameSize + 8), (1, 0, 104), (3, 0, 768), (4, 0, 288), (5, 0, 24)]

/-- A cut of part (a): directive `i`, RSP in the frame, the registers `regs`, the base's words and
`words`, the base's regions and `rs` (from 13, all born), aliases `al`, read-only regions of its
own; the writable regions dirty; facts `bnds` of its own (a window's alignment), dirty ranges `dty` of its own (a window a callee may
write). -/
def sc (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := [])
    (rs : List (Nat × Nat) := []) (al : List (Sym × Nat × Int) := []) (ro born : List Nat := [])
    (vregs : List (RegMm × List Sym) := []) (ret : Nat := 0) (labs : List (Label × Nat) := [])
    (bnds : List (Sym × Nat) := []) (dty : List (Nat × Nat × Nat) := []) : Cut2 where
  i := i
  rs := baseRs ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := baseW ++ words
  bounds := spillAligned ++ bnds
  aliases := al
  labels := baseLabels ++ labs
  ro := baseRo ++ ro
  born := baseBorn ++ (List.range rs.length).map (13 + ·) ++ born
  dirty := writable ++ dty
  ret := ret

/-- The jumps of part (a)'s code, from `jumpTable code` (a hint the walk checks; the whole
function's table is too costly for the kernel to compute). -/
def jt : List (Nat × Nat) :=
  [(59, 4795), (61, 4839), (64, 4934), (69, 4939), (75, 4853), (78, 4943), (101, 4795),
    (103, 4839), (111, 126), (117, 44), (125, 306), (141, 4987), (143, 148), (147, 245),
    (160, 164), (163, 245), (167, 170), (169, 219), (216, 180), (218, 245), (244, 232), (251, 266),
    (265, 259), (269, 287), (286, 274), (294, 306), (305, 1591), (310, 351), (316, 5005),
    (327, 339), (338, 357), (341, 329), (345, 4947), (350, 331), (356, 360), (376, 4806),
    (378, 4828), (387, 414), (394, 4996), (396, 409), (408, 420), (413, 503), (419, 549),
    (424, 427), (426, 476), (473, 437), (475, 503), (502, 490), (509, 524), (523, 517), (527, 547),
    (546, 534), (558, 1021), (565, 574), (570, 580), (573, 1021), (579, 642), (584, 5016),
    (592, 600), (599, 642), (602, 611), (610, 633), (616, 626), (618, 605), (625, 603),
    (630, 1021), (632, 1019), (638, 1021), (646, 5010), (651, 1015), (654, 1015), (659, 989),
    (673, 704), (703, 989), (713, 752), (717, 4982), (745, 771), (749, 797), (750, 986),
    (758, 699), (770, 786), (777, 783), (781, 797), (782, 1006), (791, 1006), (793, 1006),
    (795, 986), (802, 808), (804, 808), (807, 975), (812, 1006), (956, 1006), (973, 1006),
    (982, 677), (985, 674), (988, 699), (1004, 1046), (1005, 1051), (1008, 1011), (1017, 1021),
    (1023, 1026), (1029, 1486), (1054, 1500), (1085, 1675), (1100, 1545), (1102, 1545),
    (1109, 1545), (1115, 1545), (1137, 4858), (1139, 4894), (1147, 1157), (1151, 5021),
    (1154, 1160), (1156, 1239), (1159, 1251), (1162, 1165), (1164, 1214), (1211, 1175),
    (1213, 1239), (1238, 1226), (1250, 1244), (1259, 5031), (1264, 1284), (1275, 5027),
    (1279, 1287), (1283, 1328), (1286, 1339), (1322, 1299), (1326, 1336), (1335, 1328),
    (1346, 1647), (1348, 1647), (1355, 1645), (1357, 1363), (1385, 1436), (1387, 1395),
    (1394, 1388), (1401, 1415), (1405, 5001), (1414, 1420), (1423, 1530), (1425, 1530),
    (1429, 1530), (1431, 1530), (1434, 1383), (1435, 1530), (1439, 1451), (1445, 1451),
    (1454, 1123), (1466, 4915), (1474, 4919), (1485, 1621), (1499, 1520), (1528, 44), (1529, 1591),
    (1532, 1545), (1538, 1545), (1547, 1551), (1558, 1564), (1568, 1574), (1590, 44), (1610, 44),
    (1620, 1657), (1625, 1630), (1629, 1634), (1641, 1611), (1644, 1614), (1649, 1653),
    (1655, 1541), (1656, 1545), (1660, 1664), (1663, 1688), (1671, 1678), (1674, 1681),
    (1677, 1086), (1693, 1699), (1698, 1704), (1724, 1751), (1726, 1734), (1733, 1727),
    (1741, 1744), (1743, 1541), (1747, 1722), (1749, 1722), (1750, 1541), (1756, 1862),
    (1763, 4924), (1774, 1818), (1777, 1782), (1781, 1862), (1792, 1778), (1798, 1803),
    (1802, 1778), (1805, 1799), (1809, 5071), (1814, 1541), (1816, 1799), (1817, 1541),
    (1821, 1826), (1825, 1862), (1836, 1822), (1842, 1847), (1846, 1822), (1849, 1843),
    (1853, 5071), (1858, 1541), (1860, 1843), (1861, 1541), (1866, 1893), (1872, 4359),
    (1895, 1903), (1902, 1867), (1908, 4991), (1911, 1896), (1914, 1896), (4363, 1873), (4755, 44), (4756, 1591),
    (4805, 4843), (4817, 4821), (4824, 4843), (4827, 4843), (4830, 4833), (4836, 4839),
    (4870, 4875), (4877, 4881), (4883, 4887), (4889, 4843), (4893, 4843), (4896, 4899),
    (4902, 4905), (4907, 4910), (4913, 4837), (4914, 4839), (5026, 4919)]

/-- No walk of part (a) comes to the launch, but from `near2006`. -/
instance (priority := low) fence2006Serial {cuts : List Nat} : FenceAt 2006 ProverX64V3Clmul.Execute.SegmentsRun.code jt cuts := FenceAt.all ⟨near2006, by heavy_decide, code_noInd⟩

/-- **The loop's head** (`.LBB485_1`, directive 44): the base alone. -/
def head : Cut2 := sc 44 [] (ret := 56)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
