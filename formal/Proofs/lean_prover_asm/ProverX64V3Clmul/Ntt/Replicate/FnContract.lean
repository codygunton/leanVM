module

public import ProverAsm.Contract.Commit.TransformJobs
public import ProverAsm.Runtime.BarFix

/-!
# `source::replicate`: the contract that `transform` uses

`FnSpec`: from `transform`'s call (`ReplicateFnPre`), the window holds what the model's `replicate` leaves. It also has
what the caller's record needs (`Call.LateRt`): no new block stays live but the workers' lines, the hole stays unmapped,
the workers' starts (`Woken`), and the bytes that the call may write (`FnW`), which leave the dispatcher's entry of the
workers' array as it is.
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-- What `replicate` may write besides the window. -/
def FnW [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m : MachineData)
    (q : BitVec 64) : Prop :=
  scratch m S q ∨ RtMem σ T sc.lines m.dmem q ∨ InRegions (sc.regions T) q ∨
    2 ≤ T ∧ (InRange pool poolBytes q ∨ LateFree σ wp T sc.tbs q)

/-- **`replicate`'s return**: the window's words are the model's `replicate`'s, in the memory that code that dispatches
leaves, with the runtime's step. -/
def FnPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (numNtts firstRow held msgRows : Nat) (msgW : List K) (m m' : MachineData) : Prop :=
  let w := reg m .rdi
  let msg : Option Buf := if reg m .rdx = 0 then none else some fun i l ↦ msgW.getD (i * numNtts + l) 0
  let d := writeWin m.dmem w numNtts firstRow held
    (replicate msg numNtts msgRows firstRow held (winBuf m.dmem w numNtts firstRow))
  ∃ σ' lines', DispatchPostAt rt S σ σ' pool wp cell T sc (fun _ ↦ False) d lines' m m' ∧
    NewLiveIn σ σ' T sc.lines lines' [] ∧ HoleKept m m' ∧ (2 ≤ T → Woken T wp σ.thr m.dmem m'.dmem) ∧
    SameOutside d m'.dmem (FnW S σ T pool wp sc m)

/-- `replicate`'s arguments in memory: the window, and the message when it is held apart. -/
def fnArgs (numNtts held : Nat) (msgW : List K) (m : MachineData) : List (BitVec 64 × Nat) :=
  winRegion (reg m .rdi) numNtts held :: (if reg m .rdx = 0 then [] else [(reg m .rdx, 8 * msgW.length)])

/-- What the dispatch needs and `ReplicateFnPre` does not say; `it` is `IN_TASK`'s byte. -/
structure FnShared [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (rs : List (BitVec 64 × Nat)) (it : BitVec 64) (m : MachineData) : Prop where
  scr : ∀ q, InRegions (sc.regions T) q → ¬ scratchRet m S q
  itByte : WordAt m.dmem it 1 0
  itOff : ¬ scratchRet m S it ∧ ¬ σ.own it ∧ GotApart it 1 ∧ ¬ InRegions (sc.regions T ++ rs) it
  itPool : ¬ PoolBytes σ T pool wp cell sc.tbs m.dmem it
  itRo : 2 ≤ T → ¬ ThreadRo it
  index : TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel)
  indexStack : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q → ¬ scratchRet m S q
  vt : ∀ q, InRange (addrOf replicateVtableLabel + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ¬ InRegions (sc.regions T ++ rs) q ∧ q ≠ it ∧
      ¬ PoolBytes σ T pool wp cell sc.tbs m.dmem q

/-- **`replicate`'s contract**, on a pool of `T` threads, the dispatcher's `WORKER_ID` at `cell`, its thread's block at
`tb` and `SCRATCH` at its `@DTPOFF` `off`. It allocates nothing and makes no stop. -/
def FnSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) numNtts firstRow held msgRows msgW, sc.tbs 0 = tb → sc.off = off →
    Spec (Kraken.label! "_RNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6source9replicate")
      (fun m ↦ ReplicateFnPre rt S σ T pool wp cell sc numNtts held msgRows msgW m ∧
        FnShared S σ T pool wp cell sc (fnArgs numNtts held msgW m) (sc.tbs 0 + addrOf inTaskDtpoffLabel) m)
      (FnPost rt S σ T pool wp cell sc numNtts firstRow held msgRows msgW)

end

end ProverX64V3Clmul.Ntt.Replicate
