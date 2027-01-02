module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Frame
public import ProverAsm.Whir.Rec.Commit.Walks5
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import ProverAsm.Whir.Rec.Commit.Walks5
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import ProverAsm.Whir.Rec.Kit.Cuts

/-!
# The code around the three jobs of the lift and of the folded lanes: its walks (x86-64)

For each job: from its layout to the test of `POOL` or to the body's own call of the trampoline (`atA`), that call (`atB`), and the store that clears `IN_TASK` (`atClr`). `jtZ`: the jumps of the code from directive 1128 to
2123 but those inside the dispatches.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.Commit (topoW topoL)
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the code. -/
def jtZ : List (Nat × Nat) := [
  (1149, 8329), (1159, 8338), (1164, 1172), (1171, 9498), (1176, 1188), (1186, 1191), (1187, 1166), (1196, 1330), (1201, 1236), (1235, 1333), (1245, 7766), (1247, 7774), (1250, 1266),
    (1258, 8903), (1265, 1269), (1325, 1203), (1329, 1203), (1345, 8345), (1347, 1358), (1354, 8347), (1357, 1360), (1377, 1383), (1382, 1388), (1398, 8392), (1402, 8400), (1405, 1523),
    (1409, 1523), (1525, 1531), (1541, 8353), (1549, 9123), (1563, 8404), (1574, 1580), (1579, 1585), (1594, 8409), (1598, 8416), (1602, 1716), (1606, 1716), (1718, 1723), (1726, 1729),
    (1738, 8419), (1740, 8424), (1748, 1752), (1751, 1755), (1762, 1769), (1768, 9498), (1771, 1846), (1778, 1764), (1784, 1849), (1786, 1883), (1848, 1895), (1880, 1861), (1882, 1895),
    (1903, 8431), (1905, 1914), (1911, 8433), (1913, 1916), (1932, 8613), (1936, 8620), (1941, 2057), (1945, 2057), (2066, 2069), (2073, 2087), (2081, 2084), (2086, 2103), (2089, 2092),
    (2097, 2100), (2107, 2110), (2112, 2115), (2119, 2122)]

/-- Where the walks of the jobs stop. -/
def cutsJ : List Nat := [1410, 1523, 1531, 1533, 1607, 1716, 1723, 1725, 1946, 2057, 2062, 2065]

/-- The patterns' weights (directive 1397): R13 is the address of `IN_TASK`, R14 the number of the tasks. -/
def atA55 : Cut2 where
  i := 1397
  rs := [(17, 7840), (30, 20), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.r13, .ptr 2 0), (.r14, .var 20)]
  words := (⟨2, 0, 1, .lit 0⟩ :: topoW) ++ []
  labels := [(topoL, 1)]

/-- The lifted weight (directive 1593): RBX is its length. -/
def atA56 : Cut2 where
  i := 1593
  rs := [(17, 7840), (30, 20), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.r13, .ptr 2 0), (.r14, .var 20), (.rbx, .var 21)]
  words := (⟨2, 0, 1, .lit 0⟩ :: topoW) ++ []
  labels := [(topoL, 1)]

/-- The folded lanes (directive 1930): RBP is the length, RAX the address of `IN_TASK`. -/
def atA57 : Cut2 where
  i := 1930
  rs := [(17, 7840), (30, 20), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 2 0), (.rbp, .var 21)]
  words := (⟨2, 0, 1, .lit 0⟩ :: topoW) ++ [fw 72 (.var 22)]
  labels := [(topoL, 1)]

/-- The body calls the trampoline itself, from directive `i`, with the return at `r`. R14 is the number of the tasks. -/
def atB (i r : Nat) : Cut2 where
  i := i
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 20)]
  words := []
  ret := r

/-- The job is done, R13 the address of `IN_TASK`. -/
def atClr (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7832), (31, 1)]
  regs := [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]
  words := []

/-- The folded lanes are there; the address of `IN_TASK` is in the frame. -/
def atClr57 : Cut2 where
  i := 2062
  rs := [(17, 7832), (31, 1)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 8 (.ptr 1 0)]

sym_walk wA55 := run code jtZ cutsJ atA55.i atA55.S
sym_walk wA56 := run code jtZ cutsJ atA56.i atA56.S
sym_walk wA57 := run code jtZ cutsJ atA57.i atA57.S
sym_walk wB55 := run code jtZ cutsJ (atB 1523 1531).i (atB 1523 1531).S
sym_walk wB56 := run code jtZ cutsJ (atB 1716 1723).i (atB 1716 1723).S
sym_walk wB57 := run code jtZ cutsJ (atB 2057 2062).i (atB 2057 2062).S
sym_walk wE55 := run code jtZ cutsJ (atClr 1531).i (atClr 1531).S
sym_walk wE56 := run code jtZ cutsJ (atClr 1723).i (atClr 1723).S
sym_walk wE57 := run code jtZ cutsJ atClr57.i atClr57.S

end

end ProverAsm.Whir.Rec.Zero
