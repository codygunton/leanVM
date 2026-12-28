module

public import ProverAsm.Bus.X64.Balance.Shapes.Cuts

/-!
# `prove_balance` from `count_weights` to the shapes (776 to 1584): the cuts

After `β`'s draw (`Samples.cB`, 776): `count_weights` (`malloc(384)` at 778, its block zeroed and `F192::ONE` in its
first slot, 781 to 798); `sides` inlined (799 to 832: the three `(blocks, layout, weights, β)` in the frame from
1680, part C's `sideW`); `build_leaves`' columns (`malloc` 870, two `memcpy`s 879 and 887); for each side `s` (RBX
`64 s`, R14 `s`, `c915 s`) its blocks' sizes (`Σ 2^κ`: the vector loops 955 and 1026, the scalar one 1052) and, for
each block (`c1065 s`), its terms (`malloc` 1093, a `push_terms` per coordinate, 1105 to 1123) and its `LeafBlock`
pushed (`grow_one` 1156, 1159); then the levels' six `__rust_alloc`s (1195 to 1583) and the shapes' scan (1584).

A cut inside the sides loop is a function of the side `s`, so that each side's walk reads fixed slots: R11 or
`144(%rsp)` `64 s`, R14 or `96(%rsp)` `s`, R15 or `64(%rsp)` layout `s`'s frame address (`1304 + 32 s`), the
sides' array at 1888 with each layout's frame address. Each cut names its live registers (ghosts from 31) and the
frame's slots a later read needs and an earlier write set (`frameW`); the constants a walk reads (`F192::ONE`,
`.LCPI332_2`, `.LCPI332_3`) and the inputs it reads through a pointer (a side's `Block`s, 40 bytes each; a block's
coordinates, 24 bytes each) are read-only regions from 7, a block the code allocated a region too.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's 16-aligned slots this part's aligned vector moves read or write (`o(%rsp)` at `o + 8`). -/
def alignL : List (Sym × Nat) := alignF ++ [120, 1144, 1224, 2088].map fun o => alignFactAt 0 o 16

/-- The cuts this part adds to `Balance.cuts`: the blocks' and the coordinates' loops' bodies, the levels' start and
their calls of `__rust_alloc`. -/
def extraC : List Nat := [781, 889, 1109, 1138, 1159, 1195, 1215, 1240, 1280, 1356, 1389, 1431, 1475, 1507, 1549]

/-- The cuts this part's walks stop at. -/
def cutsC : List Nat := cuts ++ extraC

def c779 : Cut2 where
  i := 779
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 600, 728, 1104, 1216, 1224, 1232, 1296, 1304, 1312, 1320, 1328, 1336,
      1344, 1352, 1360, 1368, 1376, 1384] ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignL

def c781 : Cut2 where
  i := 781
  rs := rsF ++ [(1400, 384), (1401, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0), (.rbp, .var 31), (.r12, .var 32), (.r13, .var 33), (.r14, .var 34),
      (.r15, .var 35)]
  words := baseW ++ frameW [16, 56, 64, 208, 600, 728, 1104, 1216, 1224, 1232, 1296, 1304, 1312, 1320, 1328, 1336,
      1344, 1352, 1360, 1368, 1376, 1384] ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF ++ [(7, 0, 384)]
  labels := labsF
  ro := roF ++ [8]
  born := [7]
  ret := 871
  bounds := alignL
  aliases := [(.label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", 8, 0)]

def c871 : Cut2 where
  i := 871
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [56, 208, 240, 600, 728, 1104, 1888, 1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976,
      1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩,
      ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 880
  bounds := alignL

def c880 : Cut2 where
  i := 880
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [56, 208, 240, 600, 728, 1104, 1888, 1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976,
      1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩,
      ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 888
  bounds := alignL

def c888 : Cut2 where
  i := 888
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW [56, 208, 240, 600, 728, 1104, 1888, 1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976,
      1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩,
      ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignL

def c889 : Cut2 where
  i := 889
  rs := rsF ++ [(1402, 8), (1403, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW [56, 208, 240, 600, 728, 1104, 1888, 1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976,
      1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩,
      ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8]
  bounds := alignL
  aliases := [(.label ".LCPI332_2", 7, 0), (.label ".LCPI332_3", 8, 0)]

def c915 (s : Nat) : Cut2 where
  i := 915
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 31), (.r9, .var 32), (.r10, .var 33), (.r11, .lit (64 * s)), (.r14, .lit s)]
  words := baseW ++ frameW [8, 16, 48, 56, 208, 240, 592, 600, 608, 616, 624, 632, 648, 656, 664, 672, 680, 688, 696,
      728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1888, 1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976,
      1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩,
      ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignL

def c955 (s : Nat) : Cut2 where
  i := 955
  rs := rsF ++ [(1410, 608)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rcx, .var 33), (.rdx, .var 34), (.rsi, .var 1420),
      (.r8, .var 35), (.r9, .var 36), (.r10, .var 37), (.r11, .lit (64 * s)), (.r12, .var 38), (.r14, .lit s),
      (.r15, .ptr 0 (1304 + 32 * s))]
  words := baseW ++ frameW [8, 16, 48, 56, 104, 208, 240, 592, 600, 608, 616, 624, 632, 648, 656, 672, 680, 688, 696,
      728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1888, 1896, 1912, 1920, 1928, 1936, 1944,
      1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072] ++ keepW ++
      [⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  bounds := alignL
  aliases := [(.var 1420, 7, 600)]
  vregs := [(.mm0, [.var 1500, .var 1501, .var 1502, .var 1503]), (.mm1, [.var 1504, .var 1505, .var 1506,
      .var 1507]), (.mm2, [.var 1508, .var 1509, .var 1510, .var 1511]), (.mm3, [.var 1512, .var 1513, .var 1514,
      .var 1515]), (.mm10, [.var 1516, .var 1517, .var 1518, .var 1519]), (.mm11, [.var 1520, .var 1521, .var 1522,
      .var 1523])]

def c1026 (s : Nat) : Cut2 where
  i := 1026
  rs := rsF ++ [(1410, 128)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rcx, .var 33), (.rdx, .var 34), (.rsi, .var 1420),
      (.r9, .var 35), (.r10, .var 36), (.r11, .lit (64 * s)), (.r12, .var 37), (.r14, .lit s),
      (.r15, .ptr 0 (1304 + 32 * s))]
  words := baseW ++ frameW [8, 16, 48, 56, 104, 208, 240, 592, 600, 608, 616, 624, 632, 648, 656, 672, 680, 688, 696,
      728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1888, 1896, 1912, 1920, 1928, 1936, 1944,
      1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072] ++ keepW ++
      [⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  bounds := alignL
  aliases := [(.var 1420, 7, 120)]
  vregs := [(.mm0, [.var 1500, .var 1501, .var 1502, .var 1503]), (.mm4, [.var 1504, .var 1505, .var 1506,
      .var 1507]), (.mm5, [.var 1508, .var 1509, .var 1510, .var 1511])]

def c1052 (s : Nat) : Cut2 where
  i := 1052
  rs := rsF ++ [(1410, 1)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rcx, .ptr 7 0), (.rdx, .var 33), (.rsi, .var 34),
      (.r9, .var 35), (.r10, .var 36), (.r11, .lit (64 * s)), (.r12, .var 37), (.r14, .lit s),
      (.r15, .ptr 0 (1304 + 32 * s))]
  words := baseW ++ frameW [8, 16, 48, 56, 104, 208, 240, 592, 600, 608, 616, 624, 632, 648, 656, 672, 680, 688, 696,
      728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1888, 1896, 1912, 1920, 1928, 1936, 1944,
      1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072] ++ keepW ++
      [⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  bounds := alignL

def c1065 (s : Nat) : Cut2 where
  i := 1065
  rs := rsF ++ [(1411, 8), (1412, 40)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 8 0), (.rbp, .var 31), (.r9, .var 32), (.r10, .var 33),
      (.r11, .lit (64 * s)), (.r12, .var 34), (.r14, .lit s), (.r15, .ptr 0 (1304 + 32 * s))]
  words := baseW ++ frameW [8, 16, 48, 56, 104, 208, 232, 240, 592, 600, 608, 616, 624, 632, 648, 656, 672, 680, 688,
      696, 728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1888, 1896, 1912, 1920, 1928, 1936,
      1944, 1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072] ++ keepW ++
      [⟨0, 72, 8, .ptr 0 (1304 + 32 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩,
      ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8]
  born := [7]
  ret := 1094
  bounds := alignL
  aliases := [(mkAdd64 (.var (1163 + 4 * s)) (mkBin .mul .W64 (.var 31) (.lit 8)), 7, 0),
      (mkAdd64 (mkBin .mul .W64 (.var 31) (.lit 8)) (.var (1163 + 4 * s)), 7, 0)]

def c1094 (s : Nat) : Cut2 where
  i := 1094
  rs := rsF ++ [(1412, 40)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .ptr 7 0), (.rbp, .var 32), (.r12, .var 33), (.r14, .var 34),
      (.r15, .var 35)]
  words := baseW ++ frameW [8, 16, 32, 48, 56, 104, 160, 208, 232, 240, 592, 600, 608, 616, 624, 632, 648, 656, 672,
      680, 688, 696, 728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1888, 1896, 1912, 1920, 1928,
      1936, 1944, 1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056, 2064, 2072, 2080, 2088,
      2096] ++ keepW ++ [⟨0, 72, 8, .ptr 0 (1304 + 32 * s)⟩, ⟨0, 104, 8, .lit s⟩, ⟨0, 152, 8, .lit (64 * s)⟩,
      ⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩, ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  bounds := alignL

def c1105 (s : Nat) : Cut2 where
  i := 1105
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [8, 16, 32, 48, 56, 104, 160, 192, 208, 232, 240, 592, 600, 608, 616, 624, 632, 648, 656,
      672, 680, 688, 696, 728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1392, 1400, 1408, 1888,
      1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056,
      2064, 2072, 2080, 2088, 2096] ++ keepW ++ [⟨0, 72, 8, .ptr 0 (1304 + 32 * s)⟩, ⟨0, 104, 8, .lit s⟩,
      ⟨0, 152, 8, .lit (64 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩,
      ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignL

def c1109 (s : Nat) : Cut2 where
  i := 1109
  rs := rsF ++ [(1413, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .ptr 7 0), (.r14, .var 34),
      (.r15, .var 35)]
  words := baseW ++ frameW [8, 16, 32, 48, 56, 104, 160, 192, 208, 232, 240, 592, 600, 608, 616, 624, 632, 648, 656,
      672, 680, 688, 696, 728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1392, 1400, 1408, 1888,
      1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056,
      2064, 2072, 2080, 2088, 2096] ++ keepW ++ [⟨0, 72, 8, .ptr 0 (1304 + 32 * s)⟩, ⟨0, 104, 8, .lit s⟩,
      ⟨0, 152, 8, .lit (64 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩,
      ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  ret := 1119
  bounds := alignL

def c1119 (s : Nat) : Cut2 where
  i := 1119
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [8, 16, 32, 48, 56, 104, 160, 192, 208, 232, 240, 592, 600, 608, 616, 624, 632, 648, 656,
      672, 680, 688, 696, 728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1392, 1400, 1408, 1888,
      1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056,
      2064, 2072, 2080, 2088, 2096] ++ keepW ++ [⟨0, 72, 8, .ptr 0 (1304 + 32 * s)⟩, ⟨0, 104, 8, .lit s⟩,
      ⟨0, 152, 8, .lit (64 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩,
      ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignL

def c1138 (s : Nat) : Cut2 where
  i := 1138
  rs := rsF ++ [(1411, 8), (1412, 40)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 0 (1304 + 32 * s)), (.rbp, .var 31), (.r12, .var 32)]
  words := baseW ++ frameW [8, 16, 32, 48, 56, 104, 160, 192, 208, 232, 240, 592, 600, 608, 616, 624, 632, 648, 656,
      672, 680, 688, 696, 728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152, 1392, 1400, 1408, 1888,
      1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048, 2056,
      2064, 2072, 2080, 2088, 2096] ++ keepW ++ [⟨0, 72, 8, .ptr 0 (1304 + 32 * s)⟩, ⟨0, 104, 8, .lit s⟩,
      ⟨0, 152, 8, .lit (64 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩,
      ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7, 8]
  born := [7]
  ret := 1157
  bounds := alignL
  aliases := [(mkAdd64 (.var (1163 + 4 * s)) (mkBin .mul .W64 (.var 31) (.lit 8)), 7, 0),
      (mkAdd64 (mkBin .mul .W64 (.var 31) (.lit 8)) (.var (1163 + 4 * s)), 7, 0), (.var 1004, 8, 0)]

def c1157 (s : Nat) : Cut2 where
  i := 1157
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [16, 32, 48, 56, 104, 112, 120, 160, 192, 208, 232, 240, 272, 280, 288, 592, 600, 608, 616,
      624, 632, 648, 656, 672, 680, 688, 696, 728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152,
      1888, 1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048,
      2056, 2064, 2072] ++ keepW ++ [⟨0, 72, 8, .ptr 0 (1304 + 32 * s)⟩, ⟨0, 104, 8, .lit s⟩,
      ⟨0, 152, 8, .lit (64 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩,
      ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignL

def c1159 (s : Nat) : Cut2 where
  i := 1159
  rs := rsF ++ [(1414, 88)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [8, 16, 32, 48, 56, 104, 112, 120, 160, 192, 208, 232, 240, 272, 280, 288, 592, 600, 608,
      616, 624, 632, 648, 656, 672, 680, 688, 696, 728, 872, 880, 888, 1096, 1104, 1112, 1120, 1128, 1136, 1144, 1152,
      1888, 1896, 1912, 1920, 1928, 1936, 1944, 1952, 1960, 1976, 1984, 1992, 2000, 2008, 2016, 2024, 2040, 2048,
      2056, 2064, 2072] ++ keepW ++ [⟨0, 72, 8, .ptr 0 (1304 + 32 * s)⟩, ⟨0, 104, 8, .lit s⟩,
      ⟨0, 152, 8, .lit (64 * s)⟩, ⟨0, 1296, 8, .ptr 1 0⟩, ⟨0, 1912, 8, .ptr 0 1304⟩, ⟨0, 1976, 8, .ptr 0 1336⟩,
      ⟨0, 2040, 8, .ptr 0 1368⟩]
  dirty := dirtyF ++ [(7, 0, 88)]
  labels := labsF
  ro := roF
  born := [7]
  bounds := alignL
  aliases := [(mkAdd64 (.var 1001) (mkBin .mul .W64 (mkBin .mul .W64 (.var 1002) (.lit 88)) (.lit 1)), 7, 0),
      (mkAdd64 (.var 1001) (mkBin .mul .W64 (.var 1002) (.lit 88)), 7, 0),
      (mkAdd64 (mkBin .mul .W64 (.var 1002) (.lit 88)) (.var 1001), 7, 0)]

def c1195 : Cut2 where
  i := 1195
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 31)]
  words := baseW ++ frameW [16, 56, 208, 240, 592, 600, 648, 656, 664, 728, 872, 880, 888, 1096, 1104, 1112, 1120,
      1128] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1216 : Cut2 where
  i := 1216
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 592, 600, 648, 656, 664, 728, 872, 880, 888, 1096, 1104] ++ keepW ++
      [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1241 : Cut2 where
  i := 1241
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rbp, .var 33), (.r12, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 592, 600, 648, 656, 664, 728, 872, 880, 888, 1096,
      1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1281 : Cut2 where
  i := 1281
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 296, 304, 312, 592, 600, 648, 656, 664, 728, 872,
      880, 888, 1096, 1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1357 : Cut2 where
  i := 1357
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r13, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 592, 600, 648, 656, 664, 728, 872, 880, 888, 896, 904, 912, 920,
      928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1390 : Cut2 where
  i := 1390
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rbp, .var 33), (.r12, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 592, 600, 648, 656, 664, 728, 872, 880, 888, 896,
      904, 912, 920, 928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1432 : Cut2 where
  i := 1432
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.rbp, .var 33), (.r12, .var 34), (.r14, .var 35),
      (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 296, 304, 312, 592, 600, 648, 656, 664, 728, 872,
      880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1476 : Cut2 where
  i := 1476
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r13, .var 33), (.r14, .var 34), (.r15, .var 35)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 592, 600, 648, 656, 664, 728, 736, 744, 752, 760, 768, 776, 784,
      792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++
      [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1508 : Cut2 where
  i := 1508
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 592, 600, 648, 656, 664, 728, 736, 744, 752, 760,
      768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++
      [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1550 : Cut2 where
  i := 1550
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.rbx, .var 32), (.r12, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW [16, 56, 208, 240, 272, 280, 288, 296, 304, 312, 592, 600, 648, 656, 664, 728, 736, 744,
      752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 1096,
      1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  bounds := alignF

def c1215 : Cut2 where
  i := 1215
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .lit 8), (.rdi, .var 32), (.r12, .var 33), (.r13, .var 34),
      (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 592, 600, 648, 656, 664, 728, 872, 880, 888, 1096, 1104] ++ keepW ++
      [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1216
  bounds := alignF

def c1240 : Cut2 where
  i := 1240
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .lit 8), (.rdi, .var 32), (.rbp, .var 33), (.r12, .var 34),
      (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 592, 600, 648, 656, 664, 728, 872, 880, 888, 1096,
      1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1241
  bounds := alignF

def c1280 : Cut2 where
  i := 1280
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rsi, .lit 8), (.rdi, .var 31), (.rbp, .var 32), (.r12, .var 33), (.r14, .var 34),
      (.r15, .var 35)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 296, 304, 312, 592, 600, 648, 656, 664, 728, 872,
      880, 888, 1096, 1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1281
  bounds := alignF

def c1356 : Cut2 where
  i := 1356
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .lit 8), (.rdi, .var 32), (.r12, .var 33), (.r13, .var 34),
      (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 592, 600, 648, 656, 664, 728, 872, 880, 888, 896, 904, 912, 920,
      928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1357
  bounds := alignF

def c1389 : Cut2 where
  i := 1389
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .lit 8), (.rdi, .var 32), (.rbp, .var 33), (.r12, .var 34),
      (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 592, 600, 648, 656, 664, 728, 872, 880, 888, 896,
      904, 912, 920, 928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1390
  bounds := alignF

def c1431 : Cut2 where
  i := 1431
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .lit 8), (.rdi, .var 32), (.rbp, .var 33), (.r12, .var 34),
      (.r14, .var 35), (.r15, .var 36)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 296, 304, 312, 592, 600, 648, 656, 664, 728, 872,
      880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1432
  bounds := alignF

def c1475 : Cut2 where
  i := 1475
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .lit 8), (.rdi, .var 32), (.r13, .var 33), (.r14, .var 34),
      (.r15, .var 35)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 592, 600, 648, 656, 664, 728, 736, 744, 752, 760, 768, 776, 784,
      792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++
      [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1476
  bounds := alignF

def c1507 : Cut2 where
  i := 1507
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .lit 8), (.rdi, .var 32), (.r12, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW [16, 56, 64, 208, 240, 272, 280, 288, 592, 600, 648, 656, 664, 728, 736, 744, 752, 760,
      768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 1096, 1104] ++ keepW ++
      [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1508
  bounds := alignF

def c1549 : Cut2 where
  i := 1549
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 31), (.rsi, .lit 8), (.rdi, .var 32), (.r12, .var 33), (.r14, .var 34)]
  words := baseW ++ frameW [16, 56, 208, 240, 272, 280, 288, 296, 304, 312, 592, 600, 648, 656, 664, 728, 736, 744,
      752, 760, 768, 776, 784, 792, 800, 872, 880, 888, 896, 904, 912, 920, 928, 936, 944, 952, 960, 1096,
      1104] ++ keepW ++ [⟨0, 1296, 8, .ptr 1 0⟩]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1550
  bounds := alignF

end

end ProverAsm.Bus.X64.Balance
