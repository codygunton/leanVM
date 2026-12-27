module

public import ProverX64V3Clmul.Trace.Append.Body.XDrainPre
public import ProverX64V3Clmul.Trace.Append.Body.XDrainFacts
public import ProverX64V3Clmul.Trace.Append.Body.XWait
public import ProverX64V3Clmul.Trace.Append.Body.XOpen
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch

/-!
# The `XOR` table's dispatch under the pool's contract, from its opening (x86-64)

The pool's contract `DrainSpecMachine` starts at `o`, the instruction that opens the dispatch: `movq $0, 256(%r13)`, directive 8
of block 54 (`AtXOpen`, reached by `append_xopen`). Its sequential view `m` of `drain`'s call is our machine at `drain`'s entry
(`AtXDrainEntry`, reached by `append_xopen`'s continuation `append_xwin`, `append_xwake`, `append_xcall`).

`xor_dispatch` applies the contract (through `Opening.dispatchAt`, `Opening.jobOk` and `ClaimRunIn.dispatch`) from `o`. What our
state gives is proved: at `o`, `Pool::entry` closed (`xopen_shut`, the contract's `QuietOpen.shut`); at the view, `DrainPre`, the
job's words, the counter, `entry` and `exited` `0` (`AtXDrainEntry.facts`, `XDrainFacts.drainPre`), the counter's room (`CounterRoom`, from the tasks'
`Vec` and the workers' array), and of `SiteOn` the pool in RDI, `drain`'s stack and its place in the call's.

What our state does not give is an EXPLICIT PREMISE of `xor_dispatch`, each with its role:
- `hopen : QuietOpen …`: the site's code from `o` to `drain`'s call, robust to the other threads (`OthersOpen`), with a bound;
  our walks are sequential and do not give it;
- `hJ`: at `drain`'s entry the states `J` (`QuietOpen`'s) have the view's callee-saved registers; with it the wait's check gives
  `QuietWait` (`xwait_quiet`, the wait closing `entry` and waiting for `exited`, robust to the others), out at `.LBB507_55`;
- `hrun`, `hc`, `hap`, `hInv` (`ClaimRunIn` of the `XOR` trampoline, `Confined`, the claims' ranges apart, the invariant) and
  `hB`, `hR`, `hW` (`JobBytes`: the places of the job's bytes): the claims' side, not on this base;
- `hway : PoolWay …` at the view: what the pool needs of the way from the entry, which this file does not carry past the lock;
- `hslot`: the site's `priv` bytes, which `QuietOpen` names, in the call's stack and off `drain`'s (the wait has no own slot);
- `hstops : StopsOk stop`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

private theorem sub_ret {F q : BitVec 64} {S Sd : Nat} (_hlo : S + 8 ≤ F.toNat) (_hhi : F.toNat + 224 ≤ 2 ^ 64)
    (hsd : Sd + 128 ≤ S) (hq : InRange (F - 8#64 - BitVec.ofNat 64 (Sd + 128)) (Sd + 128 + 8) q) :
    InRange (F + BitVec.ofNat 64 216 - BitVec.ofNat 64 (S + 224)) (S + 224 + 8) q := by
  unfold InRange at *; bv_omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **`QuietOpen.shut` at the opening**: `Pool::entry` closed at `o`, at the address the view's RDI names. -/
theorem xopen_shut {K0 : Nat} {o st0 : MachineState} (ho : AtXOpen K0 rt S C m o) (hv : AtXDrainEntry K0 rt S Sw C m st0) :
    ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (reg st0.data .rdi + BitVec.ofNat 64 poolEntry) 8 v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hrdi, -⟩ := hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, x⟩ := ho
  rw [hrdi]
  exact x.shut

/-- **The `XOR` table's dispatch from its opening `o`**, under the pool's contract: a claim stops, or the site is at the wait's end (`.LBB507_55`) in a
state of `I`, the wait over, memory as `DrainEnd` says of the view (but for what the pool's threads may write), the workers'
entries as `Woken` says. `QuietOpen`, `QuietWait`, the claims' side, `PoolWay` at the view, the site's slots and `StopsOk` are
premises (module docstring); the rest is our state's. -/
theorem xor_dispatch {K0 : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    {st0 : MachineState} (hv : AtXDrainEntry K0 rt S Sw C m st0)
    (hcode : Placed code K0) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {priv : BitVec 64 → Prop}
    {J₀ stop : MachineState → Prop} {o : MachineState}
    (hway : PoolWay rt C m σ lines st0.data.dmem)
    (hslot : ∀ q, priv q → scratchRet m (S + 224) q ∧ ¬ scratchRet st0.data (Sd + drainFrame) q)
    (hopen : ∃ μ, QuietOpen Host.exe rt Sd C.T C.wp σ (xwaitCtx C.p st0.data).Slot priv o st0.data J₀ μ)
    (hJ : ∀ st₀, J₀ st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf st0.data → reg st₀.data .rdi = C.p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = st0.data.regs.get64 g) (hstops : StopsOk stop)
    {Inv : DataMem → Prop} {Jb Wr : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    (hrun : ClaimRunIn rt Sd C.T (xorJob C) C.cell Inv Jb eff W R stop) (hc : Confined eff W R C.cell)
    (hap : ∀ c c', ClaimOf C.T (xorJob C).tasks c → ClaimOf C.T (xorJob C).tasks c' → RangesApart c c' →
      ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hB : JobBytes C .xor Sd m σ lines st0.data (xwaitCtx C.p st0.data).Slot priv Jb Wr)
    (hR : ∀ c q, ClaimOf C.T (xorJob C).tasks c → R c q → Jb q ∨ CallGot q)
    (hW : ∀ c q, ClaimOf C.T (xorJob C).tasks c → W c q → Wr q)
    (hInv : ∀ c d, ClaimOf C.T (xorJob C).tasks c → (∀ q, R c q ∨ W c q → d.get? q = st0.data.dmem.get? q) →
      (∀ q, Jb q → (d.get? q).isSome) → Inv d) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = Host.addrOf (K0 + b57Offset + 19) ∧
      Quiet.Inv (xwaitCtx C.p st0.data) (K0 + b57Offset) xwaitTable st ∧ (∃ j, Waited (reg st0.data .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd Sd C.T (xorJob C) 0 eff (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off lines st0.data
        { st0.data with dmem := st.data.dmem } σ' lines') ∧
      ProverAsm.Runtime.Woken C.T C.wp σ.thr st0.data.dmem st.data.dmem) o := by
  have f := hv.facts h
  have hK := hv.waitOk h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, hret, -, hT, r, -, -, -, -, hrsp, hrdi, -, -, hdf, -⟩ := hv
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  -- The counter's room: at most `2 ^ 58` tasks (the tasks' `Vec`), fewer than `2 ^ 61` workers.
  have hroom : CounterRoom C.T ((C.Q .xor).idx (C.Q .xor).P 0) 0 := by
    have h1 := r.frame.le
    have h2 := r.loop.cap
    have h3 : 24 * C.T < 2 ^ 64 := mul24_lt (by
      have := (PoolAt.array (h.pool hT).pool).2; unfold NoWrap workerBytes at this; omega)
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [Nat.max_def]
    split <;> omega
  have hsub : ∀ q, scratchRet st0.data (Sd + drainFrame) q → scratchRet m (S + 224) q := fun q hq ↦ by
    have e1 : rspOf st0.data = C.F - 8#64 := hrsp
    have e2 : rspOf m = C.F + BitVec.ofNat 64 216 := hP.rsp
    unfold scratchRet at hq ⊢
    rw [e1] at hq
    rw [e2]
    exact sub_ret hF.lo hP.frameHi hP.sd hq
  have hwait := xwait_quiet hcode hJ hK hret
  have hsl : ∀ q, (xwaitCtx C.p st0.data).Slot q ∨ priv q → scratchRet m (S + 224) q ∧
      ¬ scratchRet st0.data (Sd + drainFrame) q := fun q hq ↦ hq.elim (fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) (hslot q)
  have O : Opening rt S Sd C .xor (slot C.F 96) ((C.Q .xor).idx (C.Q .xor).P 0) m σ lines o st0.data
      (xwaitCtx C.p st0.data).Slot priv (Host.addrOf (K0 + b57Offset + 19))
      J₀ (Quiet.Inv (xwaitCtx C.p st0.data) (K0 + b57Offset) xwaitTable) stop :=
    ⟨hway, ⟨hrdi, f.stack, hsub, hsl⟩, f.align, hdf, f.data0, f.data, f.vtable, f.tasks, f.counter, f.entry, f.exited, hroom,
      hopen, hwait, hstops⟩
  exact ClaimRunIn.dispatch hd (O.dispatchAt h hT) hrun hc hap (fun stk mem ↦ O.jobOk h hT hB hR hW stk mem) hInv

end

end

#guard_axioms xopen_shut
#guard_axioms xor_dispatch

end ProverX64V3Clmul.Trace.Append.Body
