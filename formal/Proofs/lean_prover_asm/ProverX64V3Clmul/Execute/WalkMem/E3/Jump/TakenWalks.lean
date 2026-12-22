module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkLog
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.States
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkLog
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (sTag sSlot errRetS)

@[expose] public section

/-- At 4053: region `5` the program's ops slice header (`program + 8`, 16 bytes, read-only), its
pointer at `40(%rsp)`. -/
def sProg : SState := handlerS [16] [5] [] [] [(.load 0 48 8, 5, -8)]

end

set_option Elab.async false

sym_walk jA := run code jt [4070, 8375] 4053 sProg
sym_walk jT1 := run code jt [4090, 8296, 4079] 4070 (sTag .rdi .r12)
sym_walk jL1 := run code jt [4090, 4098, 7872, 4079] 4079 (sSlot .rcx .r12)
sym_walk jM1 := run code jt [] 4090 sNone
sym_walk jR1 := run code jt [4098, 7872] 4095 sNone
sym_walk jB := run code jt [4114, 8284] 4098 sNone
sym_walk jT2 := run code jt [4133, 8296, 4122] 4114 (sTag .rsi .r12 [(.rbp, .ptr 2 0)])
sym_walk jL2 := run code jt [4133, 4141, 4122] 4122 (sSlot .rcx .r12)
sym_walk jM2 := run code jt [] 4133 sNone
sym_walk jR2 := run code jt [4141] 4139 sNone
sym_walk jH := run code jt [126, 7885] 4141 sNone
sym_walk jN1 := run code jt [] 7872 sNone
sym_walk jN1r := run code jt [7658] 7879 (errRetS true)
sym_walk jN2 := run code jt [] 7885 sNone
sym_walk jN2r := run code jt [7658] 7893 (errRetS true)

sym_walk zA := run code jt [8270, 8271, 8272, 8273, 8274, 8275, 8276, 8277, 8278, 8279, 8280, 8281, 8282, 8283, 8284, 8285, 8286, 8287, 8288, 8289, 8290, 8291, 8292, 8293, 8294, 8295, 8296, 8297, 8298, 8299, 8360, 8361, 8362, 8363, 8364, 8365, 8366, 8367, 8368, 8369, 8370, 8371, 8372, 8373, 8374, 8375, 8376, 8377, 8378, 8379, 8075, 8076, 8077, 8078, 8079, 8080, 8081, 8082, 8083, 8084, 8085, 8086, 8087, 8088, 8089, 4070] 4053 sProg
sym_walk zT := run code jt [8270, 8271, 8272, 8273, 8274, 8275, 8276, 8277, 8278, 8279, 8280, 8281, 8282, 8283, 8284, 8285, 8286, 8287, 8288, 8289, 8290, 8291, 8292, 8293, 8294, 8295, 8296, 8297, 8298, 8299, 8360, 8361, 8362, 8363, 8364, 8365, 8366, 8367, 8368, 8369, 8370, 8371, 8372, 8373, 8374, 8375, 8376, 8377, 8378, 8379, 8075, 8076, 8077, 8078, 8079, 8080, 8081, 8082, 8083, 8084, 8085, 8086, 8087, 8088, 8089, 4070, 4090, 4079] 4070 (sTag .rdi .r12)
sym_walk zB := run code jt [8270, 8271, 8272, 8273, 8274, 8275, 8276, 8277, 8278, 8279, 8280, 8281, 8282, 8283, 8284, 8285, 8286, 8287, 8288, 8289, 8290, 8291, 8292, 8293, 8294, 8295, 8296, 8297, 8298, 8299, 8360, 8361, 8362, 8363, 8364, 8365, 8366, 8367, 8368, 8369, 8370, 8371, 8372, 8373, 8374, 8375, 8376, 8377, 8378, 8379, 8075, 8076, 8077, 8078, 8079, 8080, 8081, 8082, 8083, 8084, 8085, 8086, 8087, 8088, 8089, 4070, 4114] 4098 sNone
#check @jA
#check @jT1
#check @jL1
#check @jM1
#check @jR1
#check @jB
#check @jT2
#check @jL2
#check @jM2
#check @jR2
#check @jH
#check @jN1
#check @jN2
#print jA.S0
#print jA.S1
#print jT1.S0
#print jT1.S1
#print jT1.S2
#print jL1.S0
#print jL1.S1
#print jL1.S2
#print jL1.S3
#print jM1.S0
#print jR1.S0
#print jR1.S1
#print jB.S0
#print jB.S1
#print jT2.S0
#print jT2.S1
#print jT2.S2
#print jL2.S0
#print jL2.S1
#print jL2.S2
#print jM2.S0
#print jR2.S0
#print jH.S0
#print jH.S1
#print jN1.S0
#print jN2.S0

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
