module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Shim.C12.GotMemStatement
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintClosure0

/-!
# C12.01: the calls of `memcpy` and `memset` through their GOT slots

`memcpyGotReturn S k m` and `memsetGotReturn S k m`, each at one call. `m` is the state at the call, `k` its directive in the program, and `a` the
state at the entry of the called function. `S`, the stack of the library's contract, is free in the theorem: the row takes 2048.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The function of the call of `memcpy` below: `isa::Program::new`. -/
def programNew : String := "_RNvMs0_NtCsd8h9mZOP97a_3isa7programNtB5_7Program3new"

/-- The function of the call of `memset` below: the growth of a hash table. -/
def tableGrow : String :=
  "_RINvMs6_NtCs3BTM885nGDo_9hashbrown3rawINtB6_8RawTableTmINtNtCsgFX3jaOk65H_5alloc3vec3VecNtCsd8h9mZOP97a_3isa5RHintEEE14reserve_rehashNCINvNtB8_3map11make_hashermBR_NtNtNtCs8ZKwes1zzDd_3std4hash6random11RandomStateE0ECs4d0hOShpCcT_17leanvm_prover_pin"

def memcpyRow : Row :=
  gotRow "C12.01:memcpy" "Deployment.C12.Target.memcpyGotReturn_holds" "memcpy" programNew ProverX64V3Clmul.Isa.ProgramNew.code 824 "MemcpySpec rt S" fun e ↦ [
    atStop e "MemcpyPre a" memcpyPreB argsText,
    atStop e "StackOk a S" (stackB · 2048) argsText "S = 2048",
    atStop e "a.df = false" dfB argsText]

def memsetRow : Row :=
  gotRow "C12.01:memset" "Deployment.C12.Target.memsetGotReturn_holds" "memset" tableGrow ProverX64V3Clmul.Isa.IsaRHintClosure0.code 116 "MemsetSpec rt S" fun e ↦ [
    atStop e "MemsetPre a" memsetPreB argsText,
    atStop e "StackOk a S" (stackB · 2048) argsText "S = 2048",
    atStop e "a.df = false" dfB argsText]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
