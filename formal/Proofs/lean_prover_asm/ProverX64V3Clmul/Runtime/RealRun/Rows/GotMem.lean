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

/-- **The row of a call of `l` through its GOT slot**: `code` is the function `sym` of the call, at its directive `d`; `pre` has the premises on the state `a` at the entry of `l`. -/
def gotRow (id thm l sym : String) (code : List Directive) (d : Nat) (contract : String) (pre : List (String × String × (Stop → Bool))) : Row :=
  let call := s!"{sym}@{d}"; let entry := s!"{l}=<{call}"
  { id, thm
    stops := [{ id := call, sym := some sym, directive := some d }, { id := entry, sym := some l, after := some call, sameThread := true }]
    premises := [
      .notChecked contract "a contract of the C library over all states",
      { name := s!"Host.prog[k]? = callq *{l}@GOTPCREL(%rip)", stops := [call]
        check := fun c ↦ c.at call fun s ↦ c.onHost fun h ↦ letI : Host := h
          match placeOf code with
          | none => (.fails "the function is not in the program", "")
          | some k => (verdictOf (instrAtB (k + d) (gotCall l) && pcB s (k + d)) s!"pc {s.pc}", s!"k = {k + d}") },
      codeAt sym call,
      { name := s!"SlotBound m \"{l}\"", stops := [call]
        check := fun c ↦ c.at call fun s ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (slotBoundB s l) s!"the slot at {(gotAddr l).toNat} holds {wordVal s (gotAddr l) 8}, the function is at {(Kraken.label! l).toBitVec.toNat}", "") },
      { name := "StackOk m 8", stops := [call], check := fun c ↦ c.at call fun s ↦ (verdictOf (stackB s 8) s!"rsp {s.reg .rsp}", "") },
      { name := "a is the state that the call gives", stops := [call, entry]
        check := fun c ↦ c.at call fun s ↦ c.at entry fun a ↦ c.onHost fun h ↦ letI : Host := h
          match placeOf code with
          | none => (.fails "the function is not in the program", "")
          | some k => (verdictOf (pushedB s a (Kraken.label! l) (Host.addrOf (k + d + 1))) s!"pc {a.pc}, rsp {s.reg .rsp} and {a.reg .rsp}", "a: the recorded state at the entry") }] ++
      pre.map fun (name, ghosts, f) ↦
        { name, stops := [entry], check := fun c ↦ c.at entry fun a ↦
            (verdictOf (f a) s!"rdi {a.reg .rdi} rsi {a.reg .rsi} rdx {a.reg .rdx} rsp {a.reg .rsp}", ghosts) } }

def memcpyRow : Row :=
  gotRow "C12.01:memcpy" "Deployment.C12.Target.memcpyGotReturn_holds" "memcpy" programNew ProverX64V3Clmul.Isa.ProgramNew.code 824 "MemcpySpec S"
    [("MemcpyPre a", "", memcpyPreB), ("StackOk a S", "S = 2048", (stackB · 2048)), ("a.df = false", "", dfB)]

def memsetRow : Row :=
  gotRow "C12.01:memset" "Deployment.C12.Target.memsetGotReturn_holds" "memset" tableGrow ProverX64V3Clmul.Isa.IsaRHintClosure0.code 116 "MemsetSpec S"
    [("MemsetPre a", "", memsetPreB), ("StackOk a S", "S = 2048", (stackB · 2048)), ("a.df = false", "", dfB)]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
