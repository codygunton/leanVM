module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C1_04_fill
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq

/-!
# C1.04

`Deployment.C1.Target.packedEq_spec_libc`: from `PackedEqPre`, `packed_eq` returns the packed weights of `r`, or stops. The row checks `PackedEqPre` at the first arrival at the function's entry.

**The call**: the first arrival, on the dispatching thread (as `C1.04:fill`).

The variables are those of `C1.04:fill`, and:

- `kp : ℕ`: where `packed_eq` is placed (the host's); the row prints it.
- `S` is the least that `hS` allows, `frameSize + stackFor r.length Sc`, `Sc = calleeStack 2048`.
- `r : List E`: the `rdx` elements of 24 bytes at `rsi` (`eqEsOf`).
- `D : BitVec 64 → Prop`: the bytes that the call may write besides its stack and its output. It is chosen as `X.W` (the dispatch's writes), so that `dW` holds by choice.

What the theorem claims: the contract alone.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Mle.FillTab
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (spillWord)

@[expose] public section

/-- The symbol of `primitives::multilinear::packed_eq`. -/
def packedEqSym : String := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear9packed_eq"

/-- `S`: `frameSize + stackFor r.length Sc`, the least that `hS` allows, for `r.length = rdx`. -/
def packedS (s : Stop) : Nat := ProverX64V3Clmul.Mle.EqTab.frameSize + stackFor (eqLenP s) eqSc

def rowC1_04 : Row :=
  let e := packedEqSym; let pre := fun (k : String) ↦ "pre.PackedEqPre." ++ k
  let libc := fun (k : String) ↦ Premise.notChecked k "a contract of the C library over all states"
  let regs := fun (s : Stop) ↦ s!"rdi {s.reg .rdi} rsi {s.reg .rsi} rdx {s.reg .rdx} rsp {s.reg .rsp}; S = {packedS s}, Sc = {eqSc}"
  { id := "C1.04"
    thm := "Deployment.C1.Target.packedEq_spec_libc"
    work := ["C1.04"]
    stops := [{ id := e, sym := some e }]
    premises := [
      placedAt "Placed" e ProverX64V3Clmul.Field.MultilinearPackedEq.code,
      placedAt "Placed#2" e ProverX64V3Clmul.Field.MultilinearFillEqTable.code,
      placedAt "Placed#3" e ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code,
      placedAt "Placed#4" e ProverX64V3Clmul.Pool.Closure0Closure02.code,
      .notChecked "le" "free: rt.budget, the C library's stack; S0 = 2048 is chosen",
      libc "MallocSpec", libc "PosixMemalignSpec", libc "FreeSpec", libc "TlsGetAddrSpec",
      .notChecked "PltJmp" "a contract of the linker's jump over all states",
      .notChecked "DrainSpec" "a contract over all states",
      atStop e "tb & cell & off" (fun _ ↦ true) (fun _ ↦ "") "tb, cell and off are chosen as the arriving thread's block, its WORKER_ID and SCRATCH's offset",
      eqPool e (pre "rt") false fun h R s ↦ letI : Host := h; rtPreB R s (packedS s),
      atStop e (pre "df") dfB (fun _ ↦ "df is set"),
      atStop e (pre "rsp16") (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) regs,
      atStop e (pre "hS") (fun s ↦ decide (ProverX64V3Clmul.Mle.EqTab.frameSize + stackFor (eqLenP s) eqSc ≤ packedS s)) regs "S := frameSize + stackFor r.length Sc",
      atStop e (pre "hSc") (fun _ ↦ decide (160 ≤ eqSc)) regs,
      atStop e (pre "len") (fun s ↦ decide (eqLenP s < 59)) regs,
      atStop e (pre "rdx") (fun s ↦ decide (BitVec.ofNat 64 (eqLenP s) = s.reg .rdx)) regs "r.length = rdx",
      atStop e (pre "rAt") (fun s ↦ eqEsAtB s (s.reg .rsi) (eqLenP s)) regs "r = the rdx elements at rsi",
      eqPool e (pre "rA") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaDB R s (packedS s) (s.reg .rsi) (24 * eqLenP s),
      eqPool e (pre "out") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaDB R s (packedS s) (s.reg .rdi) 24,
      atStop e (pre "apOut") (fun s ↦ decide (eqLenP s = 0) || apartB (s.reg .rdi) 24 (s.reg .rsi) (24 * eqLenP s)) regs,
      atHost e (pre "one") (fun h s ↦ letI : Host := h; wordAtB s (addrOf oneConst) 16 1) (fun _ _ ↦ "the 16 bytes at oneConst"),
      eqPool e (pre "oneA") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaRoB R s (packedS s) (addrOf oneConst) 16,
      atHost e (pre "s32") (fun h s ↦ letI : Host := h; wordAtB s (addrOf spill32) 32 spill32Word) (fun _ _ ↦ "the 32 bytes at spill32"),
      atHost e (pre "s32Al") (fun h _ ↦ letI : Host := h; decide ((addrOf spill32).toNat % 32 = 0)) (fun _ _ ↦ ""),
      eqPool e (pre "s32A") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaRoB R s (packedS s) (addrOf spill32) 32,
      atHost e (pre "s16") (fun h s ↦ letI : Host := h; wordAtB s (addrOf spill16) 16 spillWord) (fun _ _ ↦ "the 16 bytes at spill16"),
      atHost e (pre "s16Al") (fun h _ ↦ letI : Host := h; decide ((addrOf spill16).toNat % 16 = 0)) (fun _ _ ↦ ""),
      eqPool e (pre "s16A") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaRoB R s (packedS s) (addrOf spill16) 16,
      eqPool e (pre "disp") true fun h R s ↦ letI : Host := h; fits s.dataRegions && dispAtB R s,
      eqPool e (pre "stack") true fun h R s ↦ letI : Host := h; fits s.dataRegions && stackDB R s (packedS s),
      eqPool e (pre "there") true fun h R s ↦ letI : Host := h; fits s.dataRegions && thereB R s,
      atStop e (pre "dW") (fun _ ↦ true) (fun _ ↦ "") "D := X.W, chosen: dW holds by the choice"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
