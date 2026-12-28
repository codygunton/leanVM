module

public import ProverAsm.Bus.X64.Balance.Groups.Cuts
public import ProverAsm.Bus.X64.Balance.LeafChkF
public import ProverAsm.Bus.X64.Balance.Dispatch.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Groups.Cuts
public meta import ProverAsm.Bus.X64.Balance.LeafChk
public meta import ProverAsm.Bus.X64.Balance.Dispatch.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `prove_balance`'s groups: the walks

The walk from each cut of the groups to the cuts it reaches (`cutsB`), and what their leaves are (`walkB`), checked in
the fast form (`walkB_of_F`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

sym_walk w1798 := run code jumpTargets cutsB c1798.i c1798.S
sym_walk w1803 := run code jumpTargets cutsB c1803.i c1803.S
sym_walk w1817 := run code jumpTargets cutsB c1817.i c1817.S
sym_walk w1823 := run code jumpTargets cutsB c1823.i c1823.S
sym_walk w1827 := run code jumpTargets cutsB c1827.i c1827.S
sym_walk w1835 := run code jumpTargets cutsB c1835.i c1835.S
sym_walk w1836 := run code jumpTargets cutsB c1836.i c1836.S
sym_walk w1838 := run code jumpTargets cutsB c1838.i c1838.S
sym_walk w1846 := run code jumpTargets cutsB c1846.i c1846.S
sym_walk w1849 := run code jumpTargets cutsB c1849.i c1849.S
sym_walk w1853 := run code jumpTargets cutsB c1853.i c1853.S
sym_walk w1867 := run code jumpTargets cutsB c1867.i c1867.S
sym_walk w1868 := run code jumpTargets cutsB c1868.i c1868.S
sym_walk w1871 := run code jumpTargets cutsB c1871.i c1871.S
sym_walk w1884 := run code jumpTargets cutsB c1884.i c1884.S
sym_walk w1886 := run code jumpTargets cutsB c1886.i c1886.S
sym_walk w1887 := run code jumpTargets cutsB c1887.i c1887.S
sym_walk w1891 := run code jumpTargets cutsB c1891.i c1891.S
sym_walk w1896 := run code jumpTargets cutsB c1896.i c1896.S
sym_walk w1897 := run code jumpTargets cutsB c1897.i c1897.S
sym_walk w1904 := run code jumpTargets cutsB c1904.i c1904.S
sym_walk w1923 := run code jumpTargets cutsB c1923.i c1923.S
sym_walk w1924 := run code jumpTargets cutsB c1924.i c1924.S
sym_walk w1930 := run code jumpTargets cutsB c1930.i c1930.S
sym_walk w1931 := run code jumpTargets cutsB c1931.i c1931.S
sym_walk w1936 := run code jumpTargets cutsB c1936.i c1936.S
sym_walk w1958 := run code jumpTargets cutsB c1958.i c1958.S
sym_walk w1969 := run code jumpTargets cutsB c1969.i c1969.S
sym_walk w1970 := run code jumpTargets cutsB c1970.i c1970.S
sym_walk w1971 := run code jumpTargets cutsB c1971.i c1971.S
sym_walk w1974 := run code jumpTargets cutsB c1974.i c1974.S
sym_walk w1985 := run code jumpTargets cutsB c1985.i c1985.S
sym_walk w1993 := run code jumpTargets cutsB c1993.i c1993.S
sym_walk w1995 := run code jumpTargets cutsB c1995.i c1995.S
sym_walk w2007 := run code jumpTargets cutsB c2007.i c2007.S
sym_walk w2008 := run code jumpTargets cutsB c2008.i c2008.S
sym_walk w2016 := run code jumpTargets cutsB c2016.i c2016.S
sym_walk w2017 := run code jumpTargets cutsB c2017.i c2017.S
sym_walk w2023 := run code jumpTargets cutsB c2023.i c2023.S
sym_walk w2034 := run code jumpTargets cutsB c2034.i c2034.S
sym_walk w2057 := run code jumpTargets cutsB c2057.i c2057.S
sym_walk w2064 := run code jumpTargets cutsB c2064.i c2064.S
sym_walk w2069 := run code jumpTargets cutsB c2069.i c2069.S
sym_walk w2070 := run code jumpTargets cutsB c2070.i c2070.S
sym_walk w2075 := run code jumpTargets cutsB c2075.i c2075.S
sym_walk w2085 := run code jumpTargets cutsB c2085.i c2085.S
sym_walk w2087 := run code jumpTargets cutsB c2087.i c2087.S
sym_walk w2097 := run code jumpTargets cutsB c2097.i c2097.S
sym_walk w2102 := run code jumpTargets cutsB c2102.i c2102.S
sym_walk w2113 := run code jumpTargets cutsB c2113.i c2113.S
sym_walk w2118 := run code jumpTargets cutsB c2118.i c2118.S
sym_walk w2128 := run code jumpTargets cutsB c2128.i c2128.S
sym_walk w2151 := run code jumpTargets cutsB c2151.i c2151.S
sym_walk w2153 := run code jumpTargets cutsB c2153.i c2153.S
sym_walk w2168 := run code jumpTargets cutsB c2168.i c2168.S
sym_walk w2169 := run code jumpTargets cutsB c2169.i c2169.S
sym_walk w2185 := run code jumpTargets cutsB c2185.i c2185.S
sym_walk w2186 := run code jumpTargets cutsB c2186.i c2186.S
sym_walk w2204 := run code jumpTargets cutsB c2204.i c2204.S
sym_walk w2205 := run code jumpTargets cutsB c2205.i c2205.S
sym_walk w2211 := run code jumpTargets cutsB c2211.i c2211.S
sym_walk w2212 := run code jumpTargets cutsB c2212.i c2212.S
sym_walk w2217 := run code jumpTargets cutsB c2217.i c2217.S
sym_walk w2223 := run code jumpTargets cutsB c2223.i c2223.S
sym_walk w2224 := run code jumpTargets cutsB c2224.i c2224.S
sym_walk w2227 := run code jumpTargets cutsB c2227.i c2227.S
sym_walk w2242 := run code jumpTargets cutsB c2242.i c2242.S
sym_walk w2243 := run code jumpTargets cutsB c2243.i c2243.S
sym_walk w2249 := run code jumpTargets cutsB c2249.i c2249.S
sym_walk w2250 := run code jumpTargets cutsB c2250.i c2250.S
sym_walk w2254 := run code jumpTargets cutsB c2254.i c2254.S
sym_walk w2255 := run code jumpTargets cutsB c2255.i c2255.S
sym_walk w2280 := run code jumpTargets cutsB c2280.i c2280.S
sym_walk w3965 := run code jumpTargets cutsB c3965.i c3965.S
sym_walk w3966 := run code jumpTargets cutsB c3966.i c3966.S

def l1798_1803 : LeafB := .edge c1803 7
  (some [(41, .bin .add .W64 (.var 1018) (.bin .mul .W64 (.var 1018) (.lit 2))), (31, .var 1036), (32, .var 1018),
    (40, .var 1006), (107, .bin .add .W64 (.var 1006)
      (.bin .mul .W64 (.bin .add .W64 (.var 1018) (.bin .mul .W64 (.var 1018) (.lit 2))) (.lit 8)))])
  (some [])

def l1803_2280 : LeafB := .edge c2280 7
  (some [(31, .bin .add .W64 (.var 1143) (.bin .mul .W64 (.bin .add .W64 (.var 1014)
      (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))), (32, .var 1023), (33, .ptr 0 1400), (34, .ptr 0 1144),
    (1102, .var 1142), (1103, .var 1143), (1104, .var 1014), (1174, .var 1084), (1175, .var 1023), (1176, .var 1143),
    (1177, .bin .add .W64 (.var 1143) (.bin .mul .W64 (.bin .add .W64 (.var 1014)
      (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))), (1178, .lit 0), (1179, .var 1014), (1180, .lit 0)])
  (some [⟨0, 1544, 1, .lit 2⟩, ⟨0, 1496, 1, .lit 2⟩, ⟨0, 1448, 8, .lit 0⟩, ⟨0, 1440, 8, .var 1014⟩,
    ⟨0, 1432, 8, .lit 0⟩, ⟨0, 1424, 8, .bin .add .W64 (.var 1143) (.bin .mul .W64 (.bin .add .W64 (.var 1014)
      (.bin .mul .W64 (.var 1014) (.lit 2))) (.lit 8))⟩, ⟨0, 1416, 8, .var 1143⟩, ⟨0, 1408, 8, .var 1023⟩,
    ⟨0, 1400, 8, .var 1084⟩, ⟨0, 840, 8, .var 1014⟩, ⟨0, 832, 8, .var 1143⟩, ⟨0, 824, 8, .var 1142⟩,
    ⟨0, 152, 8, .bin .add .W64 (.var 32) (.lit 1)⟩, ⟨7, 8, 8, .var 1035⟩, ⟨7, 0, 8, .var 1034⟩, ⟨7, 16, 8, .var 31⟩])

def l1803_3965 : LeafB := .edge c3965 7
  (some [(31, .lit 88)])
  (some [⟨0, 152, 8, .bin .add .W64 (.var 32) (.lit 1)⟩, ⟨7, 8, 8, .var 1035⟩, ⟨7, 0, 8, .var 1034⟩,
    ⟨7, 16, 8, .var 31⟩])

def l1803_1817 : LeafB := .edge c1817 7
  (some [(31, .var 1083), (41, .bin .shl .W64 (.bin .add .W64 (.var 32) (.lit 1)) (.lit 4)),
    (1018, .bin .add .W64 (.var 32) (.lit 1)),
    (108, .bin .add .W64 (.var 1084) (.bin .shl .W64 (.bin .add .W64 (.var 32) (.lit 1)) (.lit 4)))])
  (some [⟨0, 152, 8, .bin .add .W64 (.var 32) (.lit 1)⟩, ⟨7, 8, 8, .var 1035⟩, ⟨7, 0, 8, .var 1034⟩,
    ⟨7, 16, 8, .var 31⟩])

theorem w1798_ok : (run code jumpTargets cutsB c1798.i c1798.S).all (walkB c1798
    [l1798_1803]) = true := by
  rw [w1798]; exact walkB_of_F (by decide +kernel)

theorem w1803_ok : (run code jumpTargets cutsB c1803.i c1803.S).all (walkB c1803
    [l1803_2280, l1803_3965, l1803_1817]) = true := by
  rw [w1803]; exact walkB_of_F (by decide +kernel)

theorem w1817_ok : (run code jumpTargets cutsB c1817.i c1817.S).all (walkB c1817
    [.edge c1827 7 (some [(31, .bin .mul .W64 (.var 31) (.lit 88)), (32, .load 7 0 8),
      (33, .bin .add .W64 (.var 1082) (.bin .mul .W64 (.var 31) (.lit 88))), (34, .load 7 8 8), (100, .var 1082)])
      (some [])]) = true := by
  rw [w1817]; exact walkB_of_F (by decide +kernel)

theorem w1823_ok : (run code jumpTargets cutsB c1823.i c1823.S).all (walkB c1823
    [.edge c3965 7 (some [(31, .lit 88)]) (some []),
     .edge c1827 7 (some [(31, .bin .add .W64 (.lit 18446744073709551528) (.var 31)), (34, .var 35), (100, .var 34)])
      (some [])]) = true := by
  rw [w1823]; exact walkB_of_F (by decide +kernel)

theorem w1827_ok : (run code jumpTargets cutsB c1827.i c1827.S).all (walkB c1827
    [.edge c1823 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some []),
     .edge c1823 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some []),
     .edge c1835 7 (some [(31, .var 32), (32, .lit 32), (34, .ptr 7 88), (35, .var 34), (36, .ptr 7 0)])
      (some [])]) = true := by
  rw [w1827]; exact walkB_of_F (by decide +kernel)

theorem w1835_ok : (run code jumpTargets cutsB c1835.i c1835.S).all (walkB c1835
    [.callTo
      { B := c1836, p := 7, res := [(.rax, 31)], σ := some [(32, .var 31)], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 32)] }]) = true := by
  rw [w1835]; exact walkB_of_F (by decide +kernel)

theorem w1836_ok : (run code jumpTargets cutsB c1836.i c1836.S).all (walkB c1836
    [.stop, .edge c1838 7 (some [(109, .var 31), (31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35),
      (35, .var 36)]) (some [])]) = true := by
  rw [w1836]; exact walkB_of_F (by decide +kernel)

theorem w1838_ok : (run code jumpTargets cutsB c1838.i c1838.S).all (walkB c1838
    [.edge c1896 7 (some [(31, .lit 88), (32, .var 35), (1020, .ptr 7 0)]) (some [⟨0, 168, 8, .ptr 7 0⟩,
      ⟨0, 296, 8, .lit 1⟩, ⟨0, 288, 8, .ptr 7 0⟩, ⟨0, 280, 8, .lit 4⟩, ⟨7, 0, 8, .var 35⟩]),
     .edge c1846 7 (some [(31, .ptr 7 0), (32, .var 31), (33, .var 32), (34, .var 33), (35, .var 34), (1034, .lit 4),
      (1035, .ptr 7 0), (1076, .lit 1)]) (some [⟨0, 616, 8, .lit 1⟩, ⟨0, 296, 8, .lit 1⟩, ⟨0, 288, 8, .ptr 7 0⟩,
      ⟨0, 280, 8, .lit 4⟩, ⟨7, 0, 8, .var 35⟩])]) = true := by
  rw [w1838]; exact walkB_of_F (by decide +kernel)

theorem w1846_ok : (run code jumpTargets cutsB c1846.i c1846.S).all (walkB c1846
    [.edge c1853 7 (some [(34, .var 35), (100, .var 34)]) (some [])]) = true := by
  rw [w1846]; exact walkB_of_F (by decide +kernel)

theorem w1849_ok : (run code jumpTargets cutsB c1849.i c1849.S).all (walkB c1849
    [.edge c2254 7 (some [(31, .var 1076), (32, .var 1035), (1012, .var 1034), (1020, .var 1035)])
      (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩]),
     .edge c2249 7 (some [(31, .var 1076), (32, .var 1035), (1012, .var 1034), (1020, .var 1035)])
      (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩]),
     .edge c1884 7 (some [(1012, .var 1034), (1020, .var 1035)]) (some [⟨0, 168, 8, .var 1035⟩,
         ⟨0, 104, 8, .var 1034⟩]),
     .edge c1853 7 (some [(34, .var 35), (100, .var 34)]) (some [])]) = true := by
  rw [w1849]; exact walkB_of_F (by decide +kernel)

theorem w1853_ok : (run code jumpTargets cutsB c1853.i c1853.S).all (walkB c1853
    [.edge c1849 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some []),
     .edge c1849 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some []),
     .edge c1871 7 (some [(40, .var 31), (31, .var 32), (41, .var 1076), (32, .var 33), (33, .ptr 7 88),
      (35, .ptr 7 0), (110, .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 1076) (.lit 8)))]) (some []),
     .edge c1867 7 (some [(31, .var 32), (32, .lit 8), (33, .lit 1), (34, .var 1076), (35, .ptr 0 280), (36, .lit 8),
      (37, .var 33), (38, .ptr 7 88), (39, .var 34), (40, .ptr 7 0)]) (some [])]) = true := by
  rw [w1853]; exact walkB_of_F (by decide +kernel)

theorem w1867_ok : (run code jumpTargets cutsB c1867.i c1867.S).all (walkB c1867
    [.callTo
      { B := c1868, p := 7, res := [], resM := [(0, 280, 1034), (0, 288, 1035)], clim := [(0, 280, 296)],
        σ := some [(32, .var 37), (33, .var 38), (34, .var 39), (35, .var 40)], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 35), (.rsi, .var 34), (.rdx, .var 33), (.rcx, .var 32), (.r8, .var 36)] }]) = true := by
  rw [w1867]; exact walkB_of_F (by decide +kernel)

theorem w1868_ok : (run code jumpTargets cutsB c1868.i c1868.S).all (walkB c1868
    [.edge c1871 7 (some [(40, .var 1035), (41, .var 1076),
      (110, .bin .add .W64 (.var 1035) (.bin .mul .W64 (.var 1076) (.lit 8)))]) (some [])]) = true := by
  rw [w1868]; exact walkB_of_F (by decide +kernel)

theorem w1871_ok : (run code jumpTargets cutsB c1871.i c1871.S).all (walkB c1871
    [.edge c1846 7 (some [(31, .var 40), (32, .var 31), (33, .var 32), (34, .var 33), (35, .var 34),
      (1076, .bin .add .W64 (.var 41) (.lit 1))]) (some [⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
      ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩]),
     .edge c2254 7 (some [(31, .bin .add .W64 (.var 41) (.lit 1)), (32, .var 1035), (1012, .var 1034),
      (1020, .var 1035), (1076, .bin .add .W64 (.var 41) (.lit 1))]) (some [⟨0, 168, 8, .var 1035⟩,
      ⟨0, 104, 8, .var 1034⟩, ⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
      ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩]),
     .edge c2249 7 (some [(31, .bin .add .W64 (.var 41) (.lit 1)), (32, .var 1035), (1012, .var 1034),
      (1020, .var 1035), (1076, .bin .add .W64 (.var 41) (.lit 1))]) (some [⟨0, 168, 8, .var 1035⟩,
      ⟨0, 104, 8, .var 1034⟩, ⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
      ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩]),
     .edge c1884 7 (some [(1012, .var 1034), (1020, .var 1035), (1076, .bin .add .W64 (.var 41) (.lit 1))])
      (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩, ⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
      ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩])]) = true := by
  rw [w1871]; exact walkB_of_F (by decide +kernel)

theorem w1884_ok : (run code jumpTargets cutsB c1884.i c1884.S).all (walkB c1884
    [.edge c1886 7 (some [(31, .lit 88)]) (some [])]) = true := by
  rw [w1884]; exact walkB_of_F (by decide +kernel)

theorem w1886_ok : (run code jumpTargets cutsB c1886.i c1886.S).all (walkB c1886
    [.callTo
      { B := c1887, p := 7, res := [(.rax, 31)], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 31)] }]) = true := by
  rw [w1886]; exact walkB_of_F (by decide +kernel)

theorem w1887_ok : (run code jumpTargets cutsB c1887.i c1887.S).all (walkB c1887
    [.stop, .edge c1891 7 (some [(111, .var 1020)]) (some [])]) = true := by
  rw [w1887]; exact walkB_of_F (by decide +kernel)

theorem w1891_ok : (run code jumpTargets cutsB c1891.i c1891.S).all (walkB c1891
    [.edge c1904 7 (some [(112, .var 31), (100, .load 7 0 8)]) (some [])]) = true := by
  rw [w1891]; exact walkB_of_F (by decide +kernel)

theorem w1896_ok : (run code jumpTargets cutsB c1896.i c1896.S).all (walkB c1896
    [.callTo
      { B := c1897, p := 7, res := [(.rax, 31)], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 31)] }]) = true := by
  rw [w1896]; exact walkB_of_F (by decide +kernel)

theorem w1897_ok : (run code jumpTargets cutsB c1897.i c1897.S).all (walkB c1897
    [.stop, .edge c1904 7 (some [(112, .var 31), (100, .var 32), (1012, .lit 4), (1076, .lit 1)])
      (some [⟨0, 104, 8, .lit 4⟩, ⟨0, 616, 8, .lit 1⟩])]) = true := by
  rw [w1897]; exact walkB_of_F (by decide +kernel)

theorem w1904_ok : (run code jumpTargets cutsB c1904.i c1904.S).all (walkB c1904
    [.edge c1936 7 (some [(31, .load 7 48 8), (32, .load 7 16 8), (33, .lit 8), (60, .load 7 16 8),
      (61, .load 7 24 8), (62, .load 7 32 8), (63, .load 7 40 8), (1034, .load 7 56 8), (1035, .load 7 64 8),
      (1036, .load 7 72 8)]) (some [⟨0, 288, 8, .load 7 64 8⟩, ⟨0, 280, 8, .load 7 56 8⟩, ⟨0, 296, 8, .load 7 72 8⟩]),
     .edge c1923 7 (some [(112, .ptr 8 0), (31, .lit 8), (32, nbytes (.load 7 16 8)), (33, .load 7 8 8),
      (34, nbytes (.load 7 16 8)), (35, .load 7 16 8), (100, .ptr 7 0), (1002, .load 7 48 8), (1008, .load 7 16 8),
        (1009, .load 7 24 8), (1010, .load 7 32 8),
      (1011, .load 7 40 8), (1034, .load 7 56 8), (1035, .load 7 64 8), (1036, .load 7 72 8)])
      (some [⟨0, 24, 8, .load 7 48 8⟩, ⟨0, 96, 8, .load 7 40 8⟩, ⟨0, 88, 8, .load 7 32 8⟩, ⟨0, 80, 8, .load 7 24 8⟩,
        ⟨0, 72, 8, .load 7 16 8⟩, ⟨0, 288, 8, .load 7 64 8⟩, ⟨0, 280, 8, .load 7 56 8⟩, ⟨0, 296, 8, .load 7 72 8⟩])])
          = true := by
  rw [w1904]; exact walkB_of_F (by decide +kernel)

theorem w1923_ok : (run code jumpTargets cutsB c1923.i c1923.S).all (walkB c1923
    [.callTo
      { B := c1924, p := 7, res := [(.rax, 31)], σ := some [(32, .var 33), (33, .var 34), (34, .var 35)],
        ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 32), (.rsi, .var 31)] }]) = true := by
  rw [w1923]; exact walkB_of_F (by decide +kernel)

theorem w1924_ok : (run code jumpTargets cutsB c1924.i c1924.S).all (walkB c1924
    [.stop, .edge c1930 7 (some [(31, .var 33), (33, .var 31), (35, .var 31)]) (some [])]) = true := by
  rw [w1924]; exact walkB_of_F (by decide +kernel)

theorem w1930_ok : (run code jumpTargets cutsB c1930.i c1930.S).all (walkB c1930
    [.callTo
      { B := c1931, p := 7, res := [], σ := some [(31, .var 34), (32, .var 35)],
        ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 33), (.rsi, .var 32), (.rdx, .var 31)] }]) = true := by
  rw [w1930]; exact walkB_of_F (by decide +kernel)

theorem w1931_ok : (run code jumpTargets cutsB c1931.i c1931.S).all (walkB c1931
    [.edge c1936 7 (some [(31, .var 1002), (32, .var 31), (33, .var 32), (60, .var 1008), (61, .var 1009),
      (62, .var 1010), (63, .var 1011)]) (some [])]) = true := by
  rw [w1931]; exact walkB_of_F (by decide +kernel)

theorem w1936_ok : (run code jumpTargets cutsB c1936.i c1936.S).all (walkB c1936
    [.edge c1993 7 (some [(114, .var 1020), (1013, .var 1020), (1260, .lit 1), (1261, .ptr 8 0), (1262, .lit 1)])
    (some (cloneW ++
      [⟨0, 1408, 8, .var 1035⟩, ⟨0, 1400, 8, .var 1034⟩, ⟨0, 1416, 8, .var 1036⟩])),
     .edge c1958 7 (some [(1260, .lit 1), (1261, .ptr 8 0), (1262, .lit 1)]) (some (cloneW ++
      [⟨0, 1408, 8, .var 1035⟩, ⟨0, 1400, 8, .var 1034⟩, ⟨0, 1416, 8, .var 1036⟩]))]) = true := by
  rw [w1936]; exact walkB_of_F (by decide +kernel)

def l1958_1798 : LeafB := .edge c1798 7
  (some [(1034, .var 1260), (1035, .var 1261), (1036, .var 1262)])
  (some [⟨0, 288, 8, .var 1261⟩, ⟨0, 280, 8, .var 1260⟩, ⟨0, 296, 8, .var 1262⟩])

def l1958_1969 : LeafB := .edge c1969 7
  (some [(31, .var 1020), (1034, .var 1260), (1035, .var 1261), (1036, .var 1262)])
  (some [⟨0, 288, 8, .var 1261⟩, ⟨0, 280, 8, .var 1260⟩, ⟨0, 296, 8, .var 1262⟩])

def l1969_1970 : LeafB := .callTo
  { B := c1970, p := 7, res := [], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 31)] }

def l1970_1798 : LeafB := .edge c1798 7 (some []) (some [])

theorem w1958_ok : (run code jumpTargets cutsB c1958.i c1958.S).all (walkB c1958
    [l1958_1798, l1958_1969]) = true := by
  rw [w1958]; exact walkB_of_F (by decide +kernel)

theorem w1969_ok : (run code jumpTargets cutsB c1969.i c1969.S).all (walkB c1969
    [l1969_1970]) = true := by
  rw [w1969]; exact walkB_of_F (by decide +kernel)

theorem w1970_ok : (run code jumpTargets cutsB c1970.i c1970.S).all (walkB c1970
    [l1970_1798]) = true := by
  rw [w1970]; exact walkB_of_F (by decide +kernel)

def l2186_1971 : LeafB := .edge c1971 7
  (some [])
  (some [])

def l1971_1974 : LeafB := .edge c1974 7
  (some [(40, .var 1261), (41, .bin .mul .W64 (.var 35) (.lit 88)),
    (113, .bin .add .W64 (.var 1261) (.bin .mul .W64 (.var 35) (.lit 88)))])
  (some [])

def l1974_1985 : LeafB := .edge c1985 7
  (some [(1262, .bin .add .W64 (.var 35) (.lit 1))])
  (some [⟨0, 2104, 8, .bin .add .W64 (.var 35) (.lit 1)⟩, ⟨7, 80, 1, .lit 1⟩, ⟨7, 72, 8, .var 34⟩,
    ⟨7, 64, 8, .var 1003⟩, ⟨7, 56, 8, .var 1002⟩, ⟨7, 48, 8, .var 1011⟩, ⟨7, 40, 8, .var 1010⟩, ⟨7, 32, 8,
    .var 1009⟩, ⟨7, 24, 8, .var 1008⟩, ⟨7, 16, 8, .var 33⟩, ⟨7, 8, 8, .var 31⟩, ⟨7, 0, 8, .var 32⟩])

def l1985_1958 : LeafB := .edge c1958 7
  (some [])
  (some [⟨0, 616, 8, .bin .add .W64 (.var 1076) (.lit 18446744073709551615)⟩])

def l1985_1993 : LeafB := .edge c1993 7
  (some [(114, .var 1013), (1076, .bin .add .W64 (.var 1076) (.lit 18446744073709551615))])
  (some [⟨0, 616, 8, .bin .add .W64 (.var 1076) (.lit 18446744073709551615)⟩])

theorem w1971_ok : (run code jumpTargets cutsB c1971.i c1971.S).all (walkB c1971
    [l1971_1974]) = true := by
  rw [w1971]; exact walkB_of_F (by decide +kernel)

theorem w1974_ok : (run code jumpTargets cutsB c1974.i c1974.S).all (walkB c1974
    [l1974_1985]) = true := by
  rw [w1974]; exact walkB_of_F (by decide +kernel)

theorem w1985_ok : (run code jumpTargets cutsB c1985.i c1985.S).all (walkB c1985
    [l1985_1958, l1985_1993]) = true := by
  rw [w1985]; exact walkB_of_F (by decide +kernel)

theorem w1993_ok : (run code jumpTargets cutsB c1993.i c1993.S).all (walkB c1993
    [.edge c1995 7 (some [(115, .load 7 0 8), (116, .load 7 8 8)]) (some [])]) = true := by
  rw [w1993]; exact walkB_of_F (by decide +kernel)

theorem w1995_ok : (run code jumpTargets cutsB c1995.i c1995.S).all (walkB c1995
    [.edge c2023 7 (some [(31, .lit 8), (32, .load 7 16 8), (1029, .ptr 7 0), (1034, .lit 0), (1035, .lit 8)])
      (some [⟨0, 288, 8, .lit 8⟩, ⟨0, 280, 8, .lit 0⟩, ⟨0, 240, 8, .ptr 7 0⟩]),
     .edge c2007 7 (some [(31, .lit 8), (32, nbytes (.load 7 16 8)), (33, .load 7 8 8), (34, .load 7 16 8),
      (35, nbytes (.load 7 16 8)), (36, .ptr 8 0), (1029, .ptr 7 0)]) (some [⟨0, 240, 8, .ptr 7 0⟩])]) = true := by
  rw [w1995]; exact walkB_of_F (by decide +kernel)

theorem w2007_ok : (run code jumpTargets cutsB c2007.i c2007.S).all (walkB c2007
    [.callTo
      { B := c2008, p := 7, res := [(.rax, 31)], σ := some [(32, .var 33), (33, .var 34), (34, .var 35),
          (35, .var 36)], ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 32), (.rsi, .var 31)] }]) = true := by
  rw [w2007]; exact walkB_of_F (by decide +kernel)

theorem w2008_ok : (run code jumpTargets cutsB c2008.i c2008.S).all (walkB c2008
    [.stop, .edge c2016 7 (some [(32, .var 34), (33, .var 32), (34, .var 31), (35, .var 33), (36, .var 35),
      (1034, .var 33), (1035, .var 31)]) (some [⟨0, 288, 8, .var 31⟩, ⟨0, 280, 8, .var 33⟩])]) = true := by
  rw [w2008]; exact walkB_of_F (by decide +kernel)

theorem w2016_ok : (run code jumpTargets cutsB c2016.i c2016.S).all (walkB c2016
    [.callTo
      { B := c2017, p := 7, res := [], σ := some [(32, .var 35), (33, .var 36)],
        ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 34), (.rsi, .var 33), (.rdx, .var 32)] }]) = true := by
  rw [w2016]; exact walkB_of_F (by decide +kernel)

theorem w2017_ok : (run code jumpTargets cutsB c2017.i c2017.S).all (walkB c2017
    [.edge c2023 7 (some [(116, .var 33)]) (some [])]) = true := by
  rw [w2017]; exact walkB_of_F (by decide +kernel)

/-! ## The delta's leaves

`delta`'s `add_term` over `group[j + 1]`'s terms, 2023 to 2168: each leaf's ghosts and writes, named for its edge
(`l2034_2064`: from 2034 to 2064), which the edges' proofs take. -/

def l2023_2168 : LeafB := .edge c2168 7
  (some [(120, .bin .add .W64 (.lit 8) (.var 1013)), (32, .ptr 7 0), (33, .var 32), (34, .var 32),
    (1013, .bin .add .W64 (.lit 8) (.var 1013))])
  (some [⟨0, 112, 8, .bin .add .W64 (.lit 8) (.var 1013)⟩, ⟨0, 296, 8, .var 32⟩])

def l2023_2034 : LeafB := .edge c2034 7
  (some [(117, .load 7 8 8), (1001, .bin .add .W64 (.load 7 8 8) (nbytes3 (.load 7 16 8))), (1024, .ptr 7 0),
    (1036, .var 32)])
  (some [⟨0, 16, 8, .bin .add .W64 (.load 7 8 8) (nbytes3 (.load 7 16 8))⟩, ⟨0, 200, 8, .ptr 7 0⟩,
    ⟨0, 296, 8, .var 32⟩])

/-- The search's first entry (2034 to 2102, 2118, 2057): term `t`'s words read, its coefficient to frame slots. -/
def srchσ : List (Nat × Sym) :=
  [(31, nbytes (.var 32)), (40, .var 31), (32, .lit 0), (41, .lit 0), (33, .load 7 16 8), (34, .load 7 0 8),
    (35, .var 32), (36, .ptr 7 0), (37, .load 7 8 8), (1002, .load 7 40 8), (1004, .load 7 24 8),
    (1008, .load 7 32 8), (118, .bin .add .W64 (.var 31) (.lit 0))]

/-- Term `t`'s coefficient's limbs, to the frame slots `16`, `64` and `32`. -/
def coefW : List Write := [⟨0, 24, 8, .load 7 40 8⟩, ⟨0, 72, 8, .load 7 32 8⟩, ⟨0, 40, 8, .load 7 24 8⟩]

/-- The search's next entry (2102 to 2097, 2118 to 2113). -/
def nextσ : List (Nat × Sym) :=
  [(32, .var 40), (33, .var 32), (34, .var 41), (35, .var 33), (36, .var 34), (37, .var 35), (38, .var 36),
    (39, .var 37)]

/-- The search past the last entry (2097, 2113 to 2064). -/
def endσ : List (Nat × Sym) :=
  [(31, .var 32), (32, .var 35), (33, .var 36), (34, .var 37), (35, .var 38), (36, .var 39)]

/-- The search's entry after (2097 to 2102, 2113 to 2118). -/
def stepσ : List (Nat × Sym) :=
  [(40, .var 32), (32, .bin .add .W64 (.var 33) (.lit 1)), (41, .bin .add .W64 (.lit 48) (.var 34)),
    (33, .var 35), (34, .var 36), (35, .var 37), (36, .var 38), (37, .var 39),
    (118, .bin .add .W64 (.var 32) (.bin .add .W64 (.lit 48) (.var 34)))]

/-- The search's entry found (2102, 2118, 2057 to 2128). -/
def foundσ : List (Nat × Sym) :=
  [(41, nbytes3 (.var 32)), (31, .var 35), (32, .var 36), (119, .bin .add .W64 (.var 40) (nbytes3 (.var 32)))]

def l2034_2064 : LeafB := .edge c2064 7
  (some [(32, .load 7 16 8), (33, .load 7 0 8), (34, .var 32), (35, .ptr 7 0), (36, .load 7 8 8),
    (1002, .load 7 40 8), (1004, .load 7 24 8), (1008, .load 7 32 8)])
  (some [⟨0, 24, 8, .load 7 40 8⟩, ⟨0, 72, 8, .load 7 32 8⟩, ⟨0, 40, 8, .load 7 24 8⟩])

def l2057_2057 : LeafB := .edge c2057 7
  (some [(32, .bin .add .W64 (.var 32) (.lit 1)), (41, .bin .add .W64 (.lit 48) (.var 41)),
    (118, .bin .add .W64 (.var 40) (.bin .add .W64 (.lit 48) (.var 41)))])
  (some [])

def l2057_2064 : LeafB := .edge c2064 7
  (some [(31, .var 40), (32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36), (36, .var 37)])
  (some [])

def l2064_2075 : LeafB := .edge c2075 7
  (some [(41, nbytes3 (.var 34)), (40, .var 31), (31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35),
    (35, .var 36), (119, .bin .add .W64 (.var 31) (nbytes3 (.var 34)))])
  (some [])

def l2064_2069 : LeafB := .edge c2069 7
  (some [(31, .ptr 0 280)])
  (some [])

def l2069_2070 : LeafB := .callTo
  { B := c2070, p := 7, res := [], resM := [(0, 280, 1034), (0, 288, 1035)], clim := [(0, 280, 296)],
    σ := some [(31, .var 32), (32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36)],
    ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 31)] }

def l2070_2075 : LeafB := .edge c2075 7
  (some [(41, nbytes3 (.var 33)), (40, .var 1035), (119, .bin .add .W64 (.var 1035) (nbytes3 (.var 33)))])
  (some [])

def l2075_2085 : LeafB := .edge c2085 7
  (some [(31, .var 40), (32, .bin .add .W64 (.var 33) (.lit 1)), (33, .var 34)])
  (some [⟨7, 40, 8, .var 1002⟩, ⟨7, 32, 8, .var 1008⟩, ⟨7, 24, 8, .var 1004⟩, ⟨7, 16, 8, .var 31⟩, ⟨7, 8, 8, .var 35⟩,
    ⟨7, 0, 8, .var 32⟩])

def l2085_2087 : LeafB := .edge c2087 7
  (some [(1036, .var 32)])
  (some [⟨0, 296, 8, .var 32⟩])

def l2087_2034 : LeafB := .edge c2034 7
  (some [(117, .bin .add .W64 (.lit 48) (.var 33))])
  (some [])

def l2087_2168 : LeafB := .edge c2168 7
  (some [(120, .bin .add .W64 (.lit 8) (.var 1013)), (31, .var 1035), (32, .var 1024), (33, .var 1034),
    (34, .var 1036), (1013, .bin .add .W64 (.lit 8) (.var 1013))])
  (some [⟨0, 112, 8, .bin .add .W64 (.lit 8) (.var 1013)⟩])

def l2128_2087 : LeafB := .edge c2087 7
  (some [(31, .var 40), (32, .var 31), (33, .var 32)])
  (some [⟨7, 40, 8, .bin .xor .W64 (.load 7 40 8) (.var 1002)⟩, ⟨7, 32, 8, .bin .xor .W64 (.load 7 32 8) (.var 1008)⟩,
    ⟨7, 24, 8, .bin .xor .W64 (.var 1004) (.load 7 24 8)⟩])

def l2128_2151 : LeafB := .edge c2151 7
  (some [(43, .bin .add .W64 (.var 40) (.var 41)), (42, nbytes3 (.bin .sub .W64 (.var 31) (.lit 1))),
    (31, .bin .sub .W64 (.var 31) (.lit 1)),
    (124, .bin .add .W64 (.var 40) (nbytes3 (.bin .sub .W64 (.var 31) (.lit 1))))])
  (some [⟨7, 40, 8, .bin .xor .W64 (.load 7 40 8) (.var 1002)⟩, ⟨7, 32, 8, .bin .xor .W64 (.load 7 32 8) (.var 1008)⟩,
    ⟨7, 24, 8, .bin .xor .W64 (.var 1004) (.load 7 24 8)⟩])

def l2151_2153 : LeafB := .edge c2153 7
  (some [(125, .var 43), (31, .var 40), (32, .var 31), (33, .var 32), (50, .load 7 0 8), (51, .load 7 8 8),
    (52, .load 7 16 8), (53, .load 7 24 8), (54, .load 7 16 8), (55, .load 7 24 8), (56, .load 7 32 8),
    (57, .load 7 40 8)])
  (some [])

def l2153_2085 : LeafB := .edge c2085 7
  (some [])
  (some [⟨7, 24, 8, .var 53⟩, ⟨7, 16, 8, .var 52⟩, ⟨7, 8, 8, .var 51⟩, ⟨7, 0, 8, .var 50⟩, ⟨7, 40, 8, .var 57⟩,
    ⟨7, 32, 8, .var 56⟩])

def l2169_2217 : LeafB := .edge c2217 7
  (some [(32, .load 7 72 8), (33, .lit 8), (34, .load 7 16 8), (1002, .var 32), (1004, .load 7 56 8),
    (1005, .load 7 64 8), (1008, .load 7 24 8), (1009, .load 7 32 8), (1010, .load 7 40 8), (1011, .load 7 48 8)])
  (some [⟨0, 48, 8, .load 7 64 8⟩, ⟨0, 40, 8, .load 7 56 8⟩, ⟨0, 96, 8, .load 7 48 8⟩, ⟨0, 88, 8, .load 7 40 8⟩,
    ⟨0, 80, 8, .load 7 32 8⟩, ⟨0, 72, 8, .load 7 24 8⟩, ⟨0, 24, 8, .var 32⟩])

def l2169_2204 : LeafB := .edge c2204 7
  (some [(32, .lit 8), (33, nbytes (.load 7 16 8)), (34, .ptr 7 0), (35, nbytes (.load 7 16 8)), (36, .load 7 8 8),
    (37, .load 7 16 8), (1001, .load 7 72 8), (1002, .var 32), (1004, .load 7 56 8), (1005, .load 7 64 8),
    (1008, .load 7 24 8), (1009, .load 7 32 8), (1010, .load 7 40 8), (1011, .load 7 48 8)])
  (some [⟨0, 16, 8, .load 7 72 8⟩, ⟨0, 48, 8, .load 7 64 8⟩, ⟨0, 40, 8, .load 7 56 8⟩, ⟨0, 96, 8, .load 7 48 8⟩,
    ⟨0, 88, 8, .load 7 40 8⟩, ⟨0, 80, 8, .load 7 32 8⟩, ⟨0, 72, 8, .load 7 24 8⟩, ⟨0, 24, 8, .var 32⟩])

def l2169_1971 : LeafB := .edge c1971 7
  (some [(34, .bin .xor .W64 (.load 8 72 8) (.load 9 72 8)), (35, .var 1262),
    (1002, .bin .xor .W64 (.load 8 56 8) (.load 9 56 8)), (1003, .bin .xor .W64 (.load 8 64 8) (.load 9 64 8)),
    (1008, .load 8 24 8), (1009, .load 8 32 8), (1010, .load 8 40 8), (1011, .load 8 48 8)])
  (some [⟨0, 96, 8, .load 8 48 8⟩, ⟨0, 88, 8, .load 8 40 8⟩, ⟨0, 80, 8, .load 8 32 8⟩, ⟨0, 72, 8, .load 8 24 8⟩,
    ⟨0, 32, 8, .bin .xor .W64 (.load 8 64 8) (.load 9 64 8)⟩, ⟨0, 24, 8,
    .bin .xor .W64 (.load 8 56 8) (.load 9 56 8)⟩])

def l2169_2185 : LeafB := .edge c2185 7
  (some [(32, .ptr 0 2088), (33, .var 32), (34, .var 33), (35, .bin .xor .W64 (.load 8 72 8) (.load 9 72 8)),
    (36, .var 1262), (1002, .bin .xor .W64 (.load 8 56 8) (.load 9 56 8)), (1003,
    .bin .xor .W64 (.load 8 64 8) (.load 9 64 8)), (1008, .load 8 24 8), (1009, .load 8 32 8), (1010, .load 8 40 8),
    (1011, .load 8 48 8)])
  (some [⟨0, 96, 8, .load 8 48 8⟩, ⟨0, 88, 8, .load 8 40 8⟩, ⟨0, 80, 8, .load 8 32 8⟩, ⟨0, 72, 8, .load 8 24 8⟩,
    ⟨0, 32, 8, .bin .xor .W64 (.load 8 64 8) (.load 9 64 8)⟩, ⟨0, 24, 8,
    .bin .xor .W64 (.load 8 56 8) (.load 9 56 8)⟩])

def l2185_2186 : LeafB := .callTo
  { B := c2186, p := 7, res := [], resM := [(0, 2088, 1260), (0, 2096, 1261)], clim := [(0, 2088, 2104)],
    σ := some [(32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36)],
    ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 32)] }

theorem w2023_ok : (run code jumpTargets cutsB c2023.i c2023.S).all (walkB c2023
    [l2023_2168, l2023_2034]) = true := by
  rw [w2023]; exact walkB_of_F (by decide +kernel)

theorem w2034_ok : (run code jumpTargets cutsB c2034.i c2034.S).all (walkB c2034
    [l2034_2064, .edge c2102 7 (some srchσ) (some coefW), .edge c2118 7 (some srchσ) (some coefW), l2034_2064,
      .edge c2057 7 (some srchσ) (some coefW)]) = true := by
  rw [w2034]; exact walkB_of_F (by decide +kernel)

theorem w2057_ok : (run code jumpTargets cutsB c2057.i c2057.S).all (walkB c2057
    [.edge c2128 7 (some foundσ) (some []), l2057_2057, l2057_2064]) = true := by
  rw [w2057]; exact walkB_of_F (by decide +kernel)

theorem w2064_ok : (run code jumpTargets cutsB c2064.i c2064.S).all (walkB c2064
    [l2064_2075, l2064_2069]) = true := by
  rw [w2064]; exact walkB_of_F (by decide +kernel)

theorem w2069_ok : (run code jumpTargets cutsB c2069.i c2069.S).all (walkB c2069
    [l2069_2070]) = true := by
  rw [w2069]; exact walkB_of_F (by decide +kernel)

theorem w2070_ok : (run code jumpTargets cutsB c2070.i c2070.S).all (walkB c2070
    [l2070_2075]) = true := by
  rw [w2070]; exact walkB_of_F (by decide +kernel)

theorem w2075_ok : (run code jumpTargets cutsB c2075.i c2075.S).all (walkB c2075
    [l2075_2085]) = true := by
  rw [w2075]; exact walkB_of_F (by decide +kernel)

theorem w2085_ok : (run code jumpTargets cutsB c2085.i c2085.S).all (walkB c2085
    [l2085_2087]) = true := by
  rw [w2085]; exact walkB_of_F (by decide +kernel)

theorem w2087_ok : (run code jumpTargets cutsB c2087.i c2087.S).all (walkB c2087
    [l2087_2034, l2087_2168]) = true := by
  rw [w2087]; exact walkB_of_F (by decide +kernel)

theorem w2097_ok : (run code jumpTargets cutsB c2097.i c2097.S).all (walkB c2097
    [.edge c2064 7 (some endσ) (some []), .edge c2102 7 (some stepσ) (some [])]) = true := by
  rw [w2097]; exact walkB_of_F (by decide +kernel)

theorem w2102_ok : (run code jumpTargets cutsB c2102.i c2102.S).all (walkB c2102
    [.edge c2097 7 (some nextσ) (some []), .edge c2097 7 (some nextσ) (some []),
      .edge c2128 7 (some foundσ) (some [])]) = true := by
  rw [w2102]; exact walkB_of_F (by decide +kernel)

theorem w2113_ok : (run code jumpTargets cutsB c2113.i c2113.S).all (walkB c2113
    [.edge c2064 7 (some endσ) (some []), .edge c2118 7 (some stepσ) (some [])]) = true := by
  rw [w2113]; exact walkB_of_F (by decide +kernel)

theorem w2118_ok : (run code jumpTargets cutsB c2118.i c2118.S).all (walkB c2118
    [.edge c2113 7 (some nextσ) (some []), .edge c2113 7 (some nextσ) (some []), .edge c2113 7 (some nextσ) (some []),
      .edge c2128 7 (some foundσ) (some [])]) = true := by
  rw [w2118]; exact walkB_of_F (by decide +kernel)

theorem w2128_ok : (run code jumpTargets cutsB c2128.i c2128.S).all (walkB c2128
    [l2128_2087, l2128_2087, l2128_2087, l2128_2151]) = true := by
  rw [w2128]; exact walkB_of_F (by decide +kernel)

theorem w2151_ok : (run code jumpTargets cutsB c2151.i c2151.S).all (walkB c2151
    [l2151_2153]) = true := by
  rw [w2151]; exact walkB_of_F (by decide +kernel)

theorem w2153_ok : (run code jumpTargets cutsB c2153.i c2153.S).all (walkB c2153
    [l2153_2085]) = true := by
  rw [w2153]; exact walkB_of_F (by decide +kernel)

theorem w2168_ok : (run code jumpTargets cutsB c2168.i c2168.S).all (walkB c2168
    [.edge c2169 7 (some [(122, .var 32), (121, .load 7 0 8), (32, .var 33), (33, .var 34)]) (some [])]) = true := by
  rw [w2168]; exact walkB_of_F (by decide +kernel)

theorem w2169_ok : (run code jumpTargets cutsB c2169.i c2169.S).all (walkB c2169
    [l2169_2217, l2169_2204, l2169_1971, l2169_2185]) = true := by
  rw [w2169]; exact walkB_of_F (by decide +kernel)

theorem w2185_ok : (run code jumpTargets cutsB c2185.i c2185.S).all (walkB c2185
    [l2185_2186]) = true := by
  rw [w2185]; exact walkB_of_F (by decide +kernel)

theorem w2186_ok : (run code jumpTargets cutsB c2186.i c2186.S).all (walkB c2186
    [l2186_1971]) = true := by
  rw [w2186]; exact walkB_of_F (by decide +kernel)

def l2204_2205 : LeafB := .callTo
  { B := c2205, p := 7, res := [(.rax, 31)], σ := some [(32, .var 31), (33, .var 34), (34, .var 35), (35, .var 36),
      (36, .var 37)], ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 33), (.rsi, .var 32)] }

def l2205_2211 : LeafB := .edge c2211 7
  (some [(31, .var 32), (32, .var 34), (33, .var 35), (34, .var 31), (35, .var 33), (36, .var 31), (37, .var 36)])
  (some [])

def l2211_2212 : LeafB := .callTo
  { B := c2212, p := 7, res := [], σ := some [(32, .var 35), (33, .var 36), (34, .var 37)],
    ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 34), (.rsi, .var 33), (.rdx, .var 32)] }

def l2212_2217 : LeafB := .edge c2217 7 (some [(121, .var 32), (32, .var 1001)]) (some [])

def l2217_2224 : LeafB := .edge c2224 7
  (some [(32, .un (.zext .W8) .W32 (.load 7 80 1)), (33, .var 1262), (34, .var 32), (35, .var 33), (36, .var 34)])
  (some [])

def l2217_2223 : LeafB := .edge c2223 7
  (some [(32, .ptr 0 2088), (33, .un (.zext .W8) .W32 (.load 7 80 1)), (34, .var 1262), (35, .var 32),
    (36, .var 33), (37, .var 34)])
  (some [])

def l2223_2224 : LeafB := .callTo
  { B := c2224, p := 7, res := [], resM := [(0, 2088, 1260), (0, 2096, 1261)], clim := [(0, 2088, 2104)],
    σ := some [(32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36), (36, .var 37)],
    ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 32)] }

def l2224_2227 : LeafB := .edge c2227 7
  (some [(40, .var 1261), (41, .bin .mul .W64 (.var 33) (.lit 88)),
    (113, .bin .add .W64 (.var 1261) (.bin .mul .W64 (.var 33) (.lit 88)))])
  (some [])

/-- The writes of the edges out of 2227: the clone of `group[j + 1]` into `filled`'s slot `j + 1`. -/
def clone2227W : List Write :=
  [⟨0, 2104, 8, .bin .add .W64 (.var 33) (.lit 1)⟩, ⟨7, 80, 1, .un .trunc .W8 (.var 32)⟩, ⟨7, 72, 8, .var 34⟩,
    ⟨7, 64, 8, .var 1005⟩, ⟨7, 56, 8, .var 1004⟩, ⟨7, 48, 8, .var 1011⟩, ⟨7, 40, 8, .var 1010⟩,
    ⟨7, 32, 8, .var 1009⟩, ⟨7, 24, 8, .var 1008⟩, ⟨7, 16, 8, .var 36⟩, ⟨7, 8, 8, .var 35⟩, ⟨7, 0, 8, .var 36⟩]

def l2227_1985 : LeafB := .edge c1985 7 (some [(1262, .bin .add .W64 (.var 33) (.lit 1))]) (some clone2227W)

def l2227_2242 : LeafB := .edge c2242 7 (some [(1262, .bin .add .W64 (.var 33) (.lit 1))]) (some clone2227W)

def l2242_2243 : LeafB := .callTo
  { B := c2243, p := 7, res := [], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 31)] }

def l2243_1985 : LeafB := .edge c1985 7 (some []) (some [])

theorem w2204_ok : (run code jumpTargets cutsB c2204.i c2204.S).all (walkB c2204
    [l2204_2205]) = true := by
  rw [w2204]; exact walkB_of_F (by decide +kernel)

theorem w2205_ok : (run code jumpTargets cutsB c2205.i c2205.S).all (walkB c2205
    [.stop, l2205_2211]) = true := by
  rw [w2205]; exact walkB_of_F (by decide +kernel)

theorem w2211_ok : (run code jumpTargets cutsB c2211.i c2211.S).all (walkB c2211
    [l2211_2212]) = true := by
  rw [w2211]; exact walkB_of_F (by decide +kernel)

theorem w2212_ok : (run code jumpTargets cutsB c2212.i c2212.S).all (walkB c2212
    [l2212_2217]) = true := by
  rw [w2212]; exact walkB_of_F (by decide +kernel)

theorem w2217_ok : (run code jumpTargets cutsB c2217.i c2217.S).all (walkB c2217
    [l2217_2224, l2217_2223]) = true := by
  rw [w2217]; exact walkB_of_F (by decide +kernel)

theorem w2223_ok : (run code jumpTargets cutsB c2223.i c2223.S).all (walkB c2223
    [l2223_2224]) = true := by
  rw [w2223]; exact walkB_of_F (by decide +kernel)

theorem w2224_ok : (run code jumpTargets cutsB c2224.i c2224.S).all (walkB c2224
    [l2224_2227]) = true := by
  rw [w2224]; exact walkB_of_F (by decide +kernel)

theorem w2227_ok : (run code jumpTargets cutsB c2227.i c2227.S).all (walkB c2227
    [l2227_1985, l2227_2242]) = true := by
  rw [w2227]; exact walkB_of_F (by decide +kernel)

theorem w2242_ok : (run code jumpTargets cutsB c2242.i c2242.S).all (walkB c2242
    [l2242_2243]) = true := by
  rw [w2242]; exact walkB_of_F (by decide +kernel)

theorem w2243_ok : (run code jumpTargets cutsB c2243.i c2243.S).all (walkB c2243
    [l2243_1985]) = true := by
  rw [w2243]; exact walkB_of_F (by decide +kernel)

theorem w2249_ok : (run code jumpTargets cutsB c2249.i c2249.S).all (walkB c2249
    [.callTo
      { B := c2250, p := 7, res := [], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 32), (.rsi, .var 31)] }]) = true := by
  rw [w2249]; exact walkB_of_F (by decide +kernel)

theorem w2250_ok : (run code jumpTargets cutsB c2250.i c2250.S).all (walkB c2250
    [.edge c1884 7 (some []) (some [])]) = true := by
  rw [w2250]; exact walkB_of_F (by decide +kernel)

theorem w2254_ok : (run code jumpTargets cutsB c2254.i c2254.S).all (walkB c2254
    [.callTo
      { B := c2255, p := 7, res := [], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 32), (.rsi, .var 31)] }]) = true := by
  rw [w2254]; exact walkB_of_F (by decide +kernel)

theorem w2255_ok : (run code jumpTargets cutsB c2255.i c2255.S).all (walkB c2255
    [.edge c1884 7 (some []) (some [])]) = true := by
  rw [w2255]; exact walkB_of_F (by decide +kernel)

theorem w2280_ok : (run code jumpTargets cutsB c2280.i c2280.S).all (walkB c2280
    [.callTo { B := c2281, p := 7, res := [] }]) = true := by
  rw [w2280]; exact walkB_of_F (by decide +kernel)

theorem w3965_ok : (run code jumpTargets cutsB c3965.i c3965.S).all (walkB c3965
    [.callTo
      { B := c3966, p := 7, res := [(.rax, 31)], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 31)] }]) = true := by
  rw [w3965]; exact walkB_of_F (by decide +kernel)

theorem w3966_ok : (run code jumpTargets cutsB c3966.i c3966.S).all (walkB c3966
    [.stop, .stop]) = true := by
  rw [w3966]; exact walkB_of_F (by decide +kernel)

end

end ProverAsm.Bus.X64.Balance
