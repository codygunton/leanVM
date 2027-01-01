module

public import ProverX64V3Clmul.Runtime.RealRun.EqPre
public import ProverX64V3Clmul.Mle.EvalPar.Closed
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure02

/-!
# C1.04:fill

`Deployment.C1.Target.fillTab_spec_libc`: from `FillTabPre`, `fill_eq_table` writes the equality table of `r` to the output, or stops. The row checks `FillTabPre` at the first arrival at the
function's entry.

**The call**: the first arrival, on the dispatching thread (`WORKER_ID` is `0` there: `DispAt` checks it; a worker's arrival is a claim's call and this contract is not for it).

The variables, and how each is read:

- `rt`: free. `S0 : ℕ`: chosen, 2048. `Sc = calleeStack S0`; `S` is the least that `hS` allows, `stackFor r.length Sc`.
- `tb`, `cell`, `off`: the arriving thread's block `Stop.tbs 0`, its `WORKER_ID`, `SCRATCH`'s `@DTPOFF` (`Pool.lean`); `X : Disp` is `Stop.disp` (`Disp.lean`), `σ` is `Stop.σP`, `lines` is `Stop.scratches.lines`.
- `kf`, `kd`, `kj`: where the three functions are placed (the host's); the row prints them.
- `r : List E`: the `rsi` elements of 24 bytes at `rdi` (`eqEsOf`).

What the theorem claims: the contract alone.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Mle.FillTab
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqEval (spillWord)

@[expose] public section

/-- The symbol of `primitives::multilinear::fill_eq_table`. -/
def fillEqTableSym : String := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear13fill_eq_table"

/-- `Sc`, the callee's stack: `calleeStack 2048`. -/
def eqSc : Nat := ProverX64V3Clmul.Mle.EvalPar.calleeStack 2048

/-- `S`: `stackFor r.length Sc`, the least that `hS` allows, for `r.length = rsi`. -/
def fillS (s : Stop) : Nat := stackFor (eqLenF s) eqSc

/-- The check `f` at the stop, with the pool's ghosts. -/
def eqPool (e key : String) (needsRecords : Bool) (f : Host → Rec → Stop → Bool) : Premise :=
  onPool key e needsRecords f fun _ _ _ ↦ [(key, false)]

def rowC1_04_fill : Row :=
  let e := fillEqTableSym; let pre := fun (k : String) ↦ "pre.FillTabPre." ++ k
  let libc := fun (k : String) ↦ Premise.notChecked k "a contract of the C library over all states"
  let regs := fun (s : Stop) ↦ s!"rdi {s.reg .rdi} rsi {s.reg .rsi} rdx {s.reg .rdx} rcx {s.reg .rcx} rsp {s.reg .rsp}; S = {fillS s}, Sc = {eqSc}"
  { id := "C1.04:fill"
    thm := "Deployment.C1.Target.fillTab_spec_libc"
    work := ["C1.04:fill"]
    stops := [{ id := e, sym := some e }]
    premises := [
      placedAt "Placed" e ProverX64V3Clmul.Field.MultilinearFillEqTable.code,
      placedAt "Placed#2" e ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code,
      placedAt "Placed#3" e ProverX64V3Clmul.Pool.Closure0Closure02.code,
      .notChecked "le" "free: rt.budget, the C library's stack; S0 = 2048 is chosen",
      libc "MallocSpec", libc "FreeSpec", libc "TlsGetAddrSpec",
      .notChecked "PltJmp" "a contract of the linker's jump over all states",
      .notChecked "DrainSpec" "a contract over all states",
      atStop e "tb & cell & off" (fun _ ↦ true) (fun _ ↦ "") "tb, cell and off are chosen as the arriving thread's block, its WORKER_ID and SCRATCH's offset",
      eqPool e (pre "rt") false fun h R s ↦ letI : Host := h; rtPreB R s (fillS s),
      atStop e (pre "df") dfB (fun _ ↦ "df is set"),
      atStop e (pre "rsp16") (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) regs,
      atStop e (pre "hS") (fun s ↦ decide (stackFor (eqLenF s) eqSc ≤ fillS s)) regs "S := stackFor r.length Sc",
      atStop e (pre "hSc") (fun _ ↦ decide (160 ≤ eqSc)) regs,
      atStop e (pre "rsi") (fun s ↦ decide (BitVec.ofNat 64 (eqLenF s) = s.reg .rsi)) regs "r.length = rsi",
      atStop e (pre "rcx") (fun s ↦ decide (s.reg .rcx = BitVec.ofNat 64 (2 ^ eqLenF s))) regs,
      atStop e (pre "rAt") (fun s ↦ eqEsAtB s (s.reg .rdi) (eqLenF s)) regs "r = the rsi elements at rdi",
      eqPool e (pre "rA") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaDB R s (fillS s) (s.reg .rdi) (24 * eqLenF s),
      eqPool e (pre "out") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaDB R s (fillS s) (s.reg .rdx) (24 * 2 ^ eqLenF s),
      atStop e (pre "apOR") (fun s ↦ decide (eqLenF s = 0) || apartB (s.reg .rdx) (24 * 2 ^ eqLenF s) (s.reg .rdi) (24 * eqLenF s)) regs,
      atHost e (pre "one") (fun h s ↦ letI : Host := h; wordAtB s (addrOf oneConst) 16 1) (fun _ _ ↦ "the 16 bytes at oneConst"),
      eqPool e (pre "oneA") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaRoB R s (fillS s) (addrOf oneConst) 16,
      atHost e (pre "s32") (fun h s ↦ letI : Host := h; wordAtB s (addrOf spill32) 32 spill32Word) (fun _ _ ↦ "the 32 bytes at spill32"),
      atHost e (pre "s32Al") (fun h _ ↦ letI : Host := h; decide ((addrOf spill32).toNat % 32 = 0)) (fun _ _ ↦ ""),
      eqPool e (pre "s32A") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaRoB R s (fillS s) (addrOf spill32) 32,
      atHost e (pre "s16") (fun h s ↦ letI : Host := h; wordAtB s (addrOf spill16) 16 spillWord) (fun _ _ ↦ "the 16 bytes at spill16"),
      atHost e (pre "s16Al") (fun h _ ↦ letI : Host := h; decide ((addrOf spill16).toNat % 16 = 0)) (fun _ _ ↦ ""),
      eqPool e (pre "s16A") true fun h R s ↦ letI : Host := h; fits s.dataRegions && areaRoB R s (fillS s) (addrOf spill16) 16,
      atHost e (pre "apOConst") (fun h s ↦ letI : Host := h
        apartB (s.reg .rdx) (24 * 2 ^ eqLenF s) (addrOf oneConst) 16 && apartB (s.reg .rdx) (24 * 2 ^ eqLenF s) (addrOf spill32) 32 &&
          apartB (s.reg .rdx) (24 * 2 ^ eqLenF s) (addrOf spill16) 16) (fun _ s ↦ regs s),
      eqPool e (pre "disp") true fun h R s ↦ letI : Host := h; fits s.dataRegions && dispAtB R s,
      eqPool e (pre "stack") true fun h R s ↦ letI : Host := h; fits s.dataRegions && stackDB R s (fillS s),
      eqPool e (pre "there") true fun h R s ↦ letI : Host := h; fits s.dataRegions && thereB R s] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
