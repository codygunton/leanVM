module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.LaneA
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# C4.05 on a record: a claim's loops of `GatheredPass::run`

The theorem (`Deployment.C4.Target.C405`): `Placed Ntt.RunClosure0.code k`, `LoopCalls k N` (contracts), and of the claim:
`Site D y`, `GrowOk D y`, `LaneOk y`, `D.job.tasks = y.gp.step / 8`, `D.rt.budget + N ≤ D.S`, `∀ st, AtStop st → D.stop st`,
`ClaimOf D.T D.job.tasks c`, `Still D y c m0 st.data.dmem`, `y.need ≤ 8 * len`, `AtOctet k y m0 (cellOf D c) line len 0 st`,
`γ.tok c.worker = lineTok line`, `GhostOk`, `Solid`, `RtMem` on the token's words.

**Two stops** of one thread:
- `claim`: the closure's entry (directive 0), the first arrival: `m0`, the claim (RDI the job's environment, RSI..RDX the task range);
- `octet`: directive 941 (`AtOctet.pc`, the octet loop's head), the first arrival after `claim` of the same thread: `st`, with
  `t = 0` (RAX `0`).

**Ghosts.**
- `k`: the closure's first label's directive on the host.
- `y : GJob`: decoded from `m0`: the pass (`y.pass` = R15 at `octet`, `y.ntt` = R12) and its fields read through the job's
  environment at `m0`'s RDI.
- `c : Claim`: the arriving thread's worker number (from its `WORKER_ID` word at `fs_base + dtpoff(WORKER_ID)`) and the claimed
  range (RSI, RDX at `claim`).
- `line`, `len`: the thread's scratch (`SCRATCH` at `fs_base + dtpoff(SCRATCH)`: its line's pointer and length words).
- `D : Disp`: the pool's words (`POOL`'s static), the threads' `fs_base`s as `tbs`, and the model's runtime; `γ`: the model's
  ghost (its token for the worker is `lineTok line`, the premise that ties them). `N`: the callees' stack, chosen.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64

@[expose] public section

def runClosure0Sym : String := "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8gatheredNtB4_12GatheredPass3run0B8_"

/-- **C4.05.** -/
def c405 : Row where
  id := "C4.05"
  thm := "Deployment.C4.Target.C405"
  stops := [
    { id := "gp_claim", sym := some runClosure0Sym, directive := some 0 },
    { id := "gp_octet", sym := some runClosure0Sym, directive := some 941, after := some "gp_claim", sameThread := true }]
  premises := placedAt "Placed Ntt.RunClosure0.code k" ProverX64V3Clmul.Ntt.RunClosure0.code runClosure0Sym "gp_claim" ++ [
    contract "LoopCalls k N (the fill's, run_layers' and the stage's contracts)",
    needs "Site D y, GrowOk D y, LaneOk y (the job's words at m0's RDI)" "gJobOf (decode y from the claim stop), siteB",
    needs "D.job.tasks = y.gp.step / 8" "gJobOf, and the job's words (wordAtB)",
    model "D.rt.budget + N ≤ D.S" "the model's runtime and stacks: chosen",
    model "∀ st, AtStop st → D.stop st" "D.stop is the model's choice of the stops",
    needs "ClaimOf D.T D.job.tasks c (the claimed range)" "the range from RSI, RDX at claim; T from TOPOLOGY's words",
    needs "Still D y c m0 st.data.dmem (memory outside the claim as at m0)" "sameOutsideB of two stops",
    needs "y.need ≤ 8 * len" "gJobOf, and the scratch's words at fs_base + dtpoff(SCRATCH) (wordAtB)",
    ⟨"AtOctet.df: st.df = false", ["gp_octet"], fun c ↦ c.at "gp_octet" fun s ↦ (verdictOf (dfB s) "DF set", "")⟩,
    ⟨"AtOctet.rax: t = 0", ["gp_octet"], fun c ↦ c.at "gp_octet" fun s ↦
      (verdictOf (s.thread.r "rax" == 0) s!"rax = {(s.reg .rax).toNat}", "")⟩,
    needs "AtOctet.rsp, r15, r12: RSP = fr m0 8, R15 = y.pass, R12 = y.ntt" "gJobOf; Stop.reg",
    needs "AtOctet.loop: Loop y m0 cell line st.data.dmem" "gJobOf, the loop's words (wordAtB), sameOutsideB",
    needs "AtOctet.byte: WordAt (fr m0 240) 8 (64 * t)" "wordAtB",
    needs "AtOctet.scr: ScratchF st.data.dmem cell line (2^64 - 1) len" "scratchB (the line's words at the thread's SCRATCH)",
    model "γ.tok c.worker = lineTok line" "γ is the model's ghost; this premise chooses its token",
    model "GhostOk D.rt D.T γ st.data.dmem, Solid D γ st.data.dmem, RtMem on the token's words"
      "the model's runtime ghost: chosen from stop.live when the record traces the heap"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
