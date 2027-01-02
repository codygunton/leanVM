module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Contract.Whir.X64
import ProverAsm.Heavy

/-!
# The dispatches of the lift and of the folded lanes in the recursive prover: their code (x86-64)

`site55`, `site56`, `site57`: the dispatches of the jobs that make the patterns' weights, the lifted weight and the folded lanes, each inlined, with the checks on its code (`site55_ok`, `site56_ok`, `site57_ok`).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps of the site. -/
def jt55 : List (Nat × Nat) := [
  (1412, 8453), (1420, 8457), (1424, 8465), (1430, 8474), (1444, 8486), (1448, 1787), (1460, 1456), (1465, 1471), (1470, 1466), (1476, 8494), (1480, 8501), (1485, 8507), (1492, 1497),
    (1496, 8653), (1501, 8517), (1503, 1509), (1508, 8660), (1515, 8528), (1517, 1531), (1792, 1797), (1796, 1449), (1800, 1793), (1803, 1793), (1808, 1793), (1816, 1793), (8456, 1413),
    (8526, 1504), (8527, 1509), (8535, 1531), (8536, 1518), (8657, 1497), (8659, 1497), (8664, 1509), (8666, 1509)]

/-- **The site** of the patterns' weights. R13 holds the pool, R14 the number of tasks; the panic flag is at `48(%rsp)`, the lock's address at `464(%rsp)`, RBP at `16(%rsp)`, the environment at `288(%rsp)`. -/
def site55 : SiteC where
  code := code
  jt := jt55
  N := 1000
  tk := .r14
  kn := []
  start := 1410
  openI := 1440
  ret := 1453
  out := 18
  fin := 1531
  pR := .r13
  slots := []
  regs := [(.r13, .rel 8), (.rbp, .sav 16), (.r15, .kept)]
  lk := none
  lslot := none
  frW := [(464, 8), (16, 8), (48, 4)]
  vt := ProverAsm.Statement.Whir.X64.liftBVtableLabel
  env := 288
  cert := ⟨1452, 1798, [.r12], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1454", 8486), (".LWhirRecursiveProverWithPreparedBasis_272", 1787), (".LWhirRecursiveProverWithPreparedBasis_205", 1449), (".LWhirRecursiveProverWithPreparedBasis_274", 1797), (".LWhirRecursiveProverWithPreparedBasis_273", 1793)]⟩
  pubX := [8453, 8457, 8465, 8474]
  relX := [1518, 8494, 8501, 8507, 8517, 8528, 8653, 8660]
  lits := []
  wrs := []

/-- The jumps of the site. -/
def jt56 : List (Nat × Nat) := [
  (1609, 8537), (1616, 8540), (1620, 8547), (1625, 8553), (1639, 8563), (1643, 1817), (1654, 1650), (1659, 1665), (1664, 1660), (1671, 8570), (1675, 8577), (1680, 8583), (1686, 1691),
    (1690, 8667), (1695, 8593), (1697, 1703), (1702, 8673), (1708, 8603), (1710, 1723), (1822, 1827), (1826, 1644), (1830, 1823), (1833, 1823), (1838, 1823), (1845, 1823), (8539, 1610),
    (8601, 1698), (8602, 1703), (8611, 1723), (8612, 1711), (8670, 1691), (8672, 1691), (8676, 1703), (8678, 1703)]

/-- **The site** of the lifted weight. R15 holds the pool, R14 the number of tasks, RBP the lock's address; the panic flag is at `16(%rsp)`, the environment at `752(%rsp)`. -/
def site56 : SiteC where
  code := code
  jt := jt56
  N := 1000
  tk := .r14
  kn := []
  start := 1607
  openI := 1635
  ret := 1647
  out := 18
  fin := 1723
  pR := .r15
  slots := []
  regs := [(.r13, .rel 8)]
  lk := some .rbp
  lslot := none
  frW := [(16, 4)]
  vt := ProverAsm.Statement.Whir.X64.liftAVtableLabel
  env := 752
  cert := ⟨1646, 1828, [.rbx], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1464", 8563), (".LWhirRecursiveProverWithPreparedBasis_278", 1817), (".LWhirRecursiveProverWithPreparedBasis_239", 1644), (".LWhirRecursiveProverWithPreparedBasis_280", 1827), (".LWhirRecursiveProverWithPreparedBasis_279", 1823)]⟩
  pubX := [8537, 8540, 8547, 8553]
  relX := [1711, 8570, 8577, 8583, 8593, 8603, 8667, 8673]
  lits := []
  wrs := []

/-- The jumps of the site. -/
def jt57 : List (Nat × Nat) := [
  (1948, 8679), (1956, 8682), (1960, 8689), (1965, 8695), (1980, 8705), (1984, 7536), (1994, 1990), (1999, 2005), (2004, 2000), (2011, 8712), (2015, 8719), (2020, 8725), (2026, 2031),
    (2030, 8785), (2035, 8735), (2037, 2043), (2042, 8791), (2048, 8745), (2051, 2062), (7541, 7546), (7545, 1985), (7549, 7542), (7552, 7542), (7557, 7542), (7564, 7542), (8681, 1949),
    (8743, 2038), (8744, 2043), (8754, 2062), (8755, 2052), (8788, 2031), (8790, 2031), (8794, 2043), (8796, 2043)]

/-- **The site** of the folded lanes. R12 holds the pool, R14 the number of tasks; the panic flag is at `48(%rsp)`, the lock's address at `96(%rsp)`, the output at `16(%rsp)`, the environment at `288(%rsp)`. -/
def site57 : SiteC where
  code := code
  jt := jt57
  N := 1000
  tk := .r14
  kn := []
  start := 1946
  openI := 1976
  ret := 1988
  out := 17
  fin := 2062
  pR := .r12
  slots := []
  regs := [(.r12, .sav 16), (.rbx, .rel 72), (.rbp, .kept)]
  lk := none
  lslot := none
  frW := [(16, 8), (48, 4), (96, 8)]
  vt := ProverAsm.Statement.Whir.X64.foldLanesVtableLabel
  env := 288
  cert := ⟨1987, 7547, [.r15], [], [], [(".LWhirRecursiveProverWithPreparedBasis_1488", 8705), (".LWhirRecursiveProverWithPreparedBasis_1259", 7536), (".LWhirRecursiveProverWithPreparedBasis_304", 1985), (".LWhirRecursiveProverWithPreparedBasis_1261", 7546), (".LWhirRecursiveProverWithPreparedBasis_1260", 7542)]⟩
  pubX := [8679, 8682, 8689, 8695]
  relX := [2052, 8712, 8719, 8725, 8735, 8745, 8785, 8791]
  lits := []
  wrs := []

end

theorem c55_pub : site55.pubOk = true := by decide +kernel
theorem c55_opn : Open.check site55.cert site55.fins site55.code site55.hd 60 site55.openI (Open.openSt site55.pR [] site55.cert) = true := by decide +kernel
theorem c55_fixed : site55.fins.fixed site55.cert = true := by decide +kernel
theorem c55_fin : site55.finOk = true := by decide +kernel
theorem c55_chk : Quiet.check site55.pR site55.slots site55.wcode site55.out (Quiet.start site55.known) = true := by decide +kernel
theorem c55_wait : site55.waitOk = true := by decide +kernel
theorem c55_last : Quiet.isInstr site55.wcode[site55.out - 1]? = true := by decide +kernel
theorem c55_rel : site55.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site55_ok : site55.Ok :=
  ⟨c55_pub, c55_opn, c55_fixed, c55_fin, c55_chk, c55_wait, c55_last, c55_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

theorem c56_pub : site56.pubOk = true := by decide +kernel
theorem c56_opn : Open.check site56.cert site56.fins site56.code site56.hd 60 site56.openI (Open.openSt site56.pR [] site56.cert) = true := by decide +kernel
theorem c56_fixed : site56.fins.fixed site56.cert = true := by decide +kernel
theorem c56_fin : site56.finOk = true := by decide +kernel
theorem c56_chk : Quiet.check site56.pR site56.slots site56.wcode site56.out (Quiet.start site56.known) = true := by decide +kernel
theorem c56_wait : site56.waitOk = true := by decide +kernel
theorem c56_last : Quiet.isInstr site56.wcode[site56.out - 1]? = true := by decide +kernel
theorem c56_rel : site56.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site56_ok : site56.Ok :=
  ⟨c56_pub, c56_opn, c56_fixed, c56_fin, c56_chk, c56_wait, c56_last, c56_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

theorem c57_pub : site57.pubOk = true := by decide +kernel
theorem c57_opn : Open.check site57.cert site57.fins site57.code site57.hd 60 site57.openI (Open.openSt site57.pR [] site57.cert) = true := by decide +kernel
theorem c57_fixed : site57.fins.fixed site57.cert = true := by decide +kernel
theorem c57_fin : site57.finOk = true := by decide +kernel
theorem c57_chk : Quiet.check site57.pR site57.slots site57.wcode site57.out (Quiet.start site57.known) = true := by decide +kernel
theorem c57_wait : site57.waitOk = true := by decide +kernel
theorem c57_last : Quiet.isInstr site57.wcode[site57.out - 1]? = true := by decide +kernel
theorem c57_rel : site57.relOk = true := by decide +kernel

/-- **The checks.** -/
public theorem site57_ok : site57.Ok :=
  ⟨c57_pub, c57_opn, c57_fixed, c57_fin, c57_chk, c57_wait, c57_last, c57_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide⟩

#guard_axioms site55_ok
#guard_axioms site56_ok
#guard_axioms site57_ok

end ProverAsm.Whir.Rec.Zero
