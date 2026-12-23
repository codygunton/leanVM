module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Walks
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cuts

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit (EdgeChk highBorn low σPageOf σPend σPendS limOverAt
  climOverGrow limPendS usedS cntS countsS nbumpW limCellAt)

-- E → P
example : EdgeChk (σPageOf hiS) E P 3 wE.S0 [(1, 248, 256)] = true := by decide +kernel
example : EdgeChk (σPageOf hiS) E P 3 wE.S1 [(1, 248, 256)] = true := by decide +kernel
example : EdgeChk (σPageOf hiS) E P 3 wE.S2 [(1, 248, 256)] = true := by decide +kernel
example : edgeOk2 (σPageOf hiS) E P 3 wE.S2 [(1, 248, 256)] = true := by decide +kernel
-- E → O (over)
example : callOk2 [] [(.rax, 23)] [] E O 3 wE.S0 [(0, 0, 8), (1, 248, 256)] [(1, 0, 272)] [] = true := by decide +kernel
example : callOk2 [] [(.rax, 23)] [] E O 3 wE.S1 [(0, 0, 8), (1, 248, 256)] [(1, 0, 272)] [] = true := by decide +kernel
example : wE.S0.reg .rsi = some T ∧ wE.S1.reg .rsi = some T := by decide +kernel
example : (∀ i < 8, findWrite 1 (248 + i) wE.S0.mem = some (usedS, i)) ∧ (∀ i < 8, findWrite 1 (248 + i) wE.S1.mem = some (usedS, i)) ∧ (∀ i < 8, findWrite 1 (248 + i) wE.S2.mem = some (usedS, i)) := by decide +kernel
-- P → Co
example : EdgeChk [(22, cellS)] P Co 4 wP.S0 [] = true := by decide +kernel
example : edgeOk2 [(22, cellS)] P Co 4 wP.S0 [] = true := by decide +kernel
-- Co → X/W
example : edgeOk2 (σlanes 4) Co X 3 wCo.S0 limOwn = true := by decide +kernel
example : edgeOk2 (σlanes 4) Co X 3 wCo.S1 limOwn = true := by decide +kernel
example : edgeOk2 (σlanes 4) Co X 3 wCo.S2 limOwn = true := by decide +kernel
example : edgeOk2 (σlanes 4) Co X 3 wCo.S3 limOwn = true := by decide +kernel
example : EdgeChk (σlanes 4) Co X 3 wCo.S2 limOwn = true := by decide +kernel
example : EdgeChk (σlanes 4) Co W 3 wCo.S2 limOwn = true := by decide +kernel
example : EdgeChk (σlanes 4) Co X 3 wCo.S3 limOwn = true := by decide +kernel
example : EdgeChk (σlanes 4) Co W 3 wCo.S3 limOwn = true := by decide +kernel
-- O → Q
example : edgeOk2 (σlanes 3) O Q 3 wO.S0 limCopy = true := by decide +kernel
example : edgeOk2 (σlanes 3) O Q 3 wO.S1 limCopy = true := by decide +kernel
example : EdgeChk (σlanes 3) O Q 3 wO.S0 limCopy = true := by decide +kernel
example : EdgeChk (σlanes 3) O Q 3 wO.S1 limCopy = true := by decide +kernel
-- Q → O2
example : callOk2 [] [(.rax, 23)] [] Q O2 3 wQ.S0 [(0, 0, 8)] climS [] = true := by decide +kernel
example : wQ.S0.reg .rsi = some T ∧ wQ.S0.reg .rdi = some (.ptr 1 0) ∧ wQ.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
-- O2 → G
example : EdgeChk σPend O2 G 3 wO2.S0 limOv = true := by decide +kernel
example : edgeOk2 σPend O2 G 3 wO2.S0 limOv = true := by decide +kernel
example : callOk2 σPend [] [] O2 G 3 wO2.S0 ((0, 0, 8) :: limOv) climOverGrow [] = true := by decide +kernel
example : (∀ i' < 4, findWrite 3 (24 + i') wO2.S0.mem = some (cntS, i')) := by decide +kernel
-- G → H → X/W
example : EdgeChk σPendS G H 3 wG.S0 [] = true := by decide +kernel
example : EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] H X 3 wH.S0 limPendS = true := by decide +kernel
example : EdgeChk [(40, .bin .add .W64 (.var 36) (.lit 1))] H W 3 wH.S0 limPendS = true := by decide +kernel
example : (∀ i < 1, findWrite 3 (0 + i) wH.S0.mem = some (.un .trunc .W8 (.un (.zext .W8) .W32 (.var 37)), i)) := by decide +kernel
example : (∀ i < 4, findWrite 3 (4 + i) wH.S0.mem = some (.un .trunc .W32 (.var 30), i)) := by decide +kernel

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
