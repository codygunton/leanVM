module

public import ProverX64V3Clmul.Execute.ExecOnce.DispInit
public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public meta import ProverX64V3Clmul.Execute.ExecOnce.Disp
public meta import ProverX64V3Clmul.Runtime.DispKit.TopoInit

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch from `tlsC` with `TOPOLOGY` not initialized

`Plan::new`'s dispatch is the first code of a process that reads `TOPOLOGY`: `start` reaches neither
`OnceLock<Topology>::initialize` nor `POOL`'s setup before it calls `execute_with`. On the first call
of a process the test of `TOPOLOGY`'s `Once` word (249) therefore goes to the slow path (3066): the
initializer's call (3067, back at 3068) and the jump to the test's join (252, `.LBB475_37`).

- `Disp.dTopo`, `Disp.dTopoC`, `Disp.dTopoB`, `Disp.dRest`: the walks from the head to the slow path, to
  the call, from its return to the join, and from the join to the inline path or `POOL`'s test, with
  their checks;
- `eo_topo`: from `tlsC` to a stop or the ends of the path with `TOPOLOGY` initialized (`AtInlU`,
  `AtPoolU`), against the head's data after the initializer (`TopoHead`), where `TOPOLOGY` holds the
  `T` threads it detected (`HeadInvU.pub.topo`);
- `eo_disp_topo`: with the pool's setup and the drain set, to the dispatch's ends of
  `eo_disp_uninit`.

The hypotheses this file names, each open:

- `EoTopoSite`: the head's facts with neither static initialized (`HeadInvT`) at `tlsC`. Producer: the
  caller's per-thread invariant with `TOPOLOGY` fresh, kept along P0 and P1 (as `EoUninitSite`).
- `TopoInitIn`: the initializer's contract, with its premise (`Rd`) and the other bytes it writes (`G`). Producer:
  `TopoInitIn.of_spec`, from `TopologyInitSpec`.
- `PoolSetupHead` after the initializer (`hpool`): what `POOL`'s setup asks beyond the head's facts.
- `EoAfterTopo`: `eo_disp_uninit`'s own open hypotheses, for whatever thread count the initializer
  detects.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoH eoRs lvOf dCuts)

set_option Elab.async false

namespace Disp

@[expose] public section

/-- The registers the walks through the initializer keep: those the head's walk names, and R15 (the
events' count), which the task test after the join reads. -/
def topoKr : List Reg64 := [.rbx, .rbp, .r13, .r14, .r15]

/-- Fewer than two threads, as `eoH` tests it (`HeadCode.cT`): `TOPOLOGY`'s counts sum below `2`. -/
def cT : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))

sym_walk dTopo := run code jt [3060, 3066, 252] 244 eoK.headS
sym_walk dTopoC := run code jt [252] 3066 (callS 2912)
sym_walk dTopoB := run code jt [252] 3068 (callS 2912)
sym_walk dRest := run code jt (dCuts [371, 259]) 252 (restS eoK)

end

public section

/-- The head: to the slow path, or a leaf that `IN_TASK` clear or `TOPOLOGY` not initialized refutes. -/
theorem ok_dTopo : leavesOk (topoGood eoK topoKr 3066) topoBad
    (lvOf (run code jt [3060, 3066, 252] 244 eoK.headS)) = true := by
  rw [dTopo]; decide +kernel

/-- The slow path: the initializer's call. -/
theorem ok_dTopoC : coldOk topologyInitLabel topoKr 3068
    (lvOf (run code jt [252] 3066 (callS 2912))) = true := by
  rw [dTopoC]; decide +kernel

/-- The initializer's return: the jump to the join. -/
theorem ok_dTopoB : jmpOk 252 topoKr (lvOf (run code jt [252] 3068 (callS 2912))) = true := by
  rw [dTopoB]; decide +kernel

/-- The rest of the head from the join: `eoH`'s tests. -/
theorem ok_dRest : leavesOk (restGood eoK topoKr 259 cN cT) []
    (lvOf (run code jt (dCuts [371, 259]) 252 (restS eoK))) = true := by
  rw [dRest]; decide +kernel

theorem ok_topoKr : topoKrOk eoK eoRs topoKr = true := by decide

end

end Disp

@[expose] public section

/-- **The head's facts with neither static initialized**: at `tlsC`, `HeadInvT` for some runtime state
and the dispatcher's scratch lines, `G` the other bytes the initializer may write. -/
def EoTopoSite [Host] (k : Nat) (c : Call) (X : DispPool) (nc : Nat) (hs : List (Nat × List RHint))
    (ctrl : BitVec 64) (N : Nat) (tb : BitVec 64) (G : BitVec 64 → Prop) : Prop :=
  ∀ g st, AtC k c tlsC (PTls c nc hs ctrl N tb) g st →
    ∃ σc line, HeadInvT eoK (eoCtx c X) σc line G st.data

/-- The pool's parameters with the `T` threads the initializer detected. -/
abbrev withT (X : DispPool) (T : Nat) : DispPool := { X with T := T }

/-- **What `eo_disp_uninit` takes of the job, after the initializer**, `n` tasks, for each thread count
`T` and head's data `d1` it may leave (`TopoHead` from the head's `d0`): the drain set for the pool the
setup then makes (`EoDrainInit`), the trampoline's contract with the dispatcher's scratch, its site
precondition, and the site's facts with no task. -/
def EoAfterTopo [Host] (k : Nat) (c : Call) (X : DispPool) (σc : RtState) (line : BitVec 64 × Nat)
    (G : BitVec 64 → Prop) (n Sd Si : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) (d0 : MachineData) : Prop :=
  ∀ σ1 T d1, TopoHead eoK (eoCtx c X) σc line G d0 σ1 T d1 →
    EoDrainInit k c (withT X T) σ1 line n Sd Bf Val PreD d1 ∧
    CallOrStop AtStop (Kraken.label! eoK.tramp)
      (fun m ↦ reg m .rdi = eoK.e (eoCtx c (withT X T)) ∧ reg m .rsi = 0#64 ∧
        reg m .rdx = BitVec.ofNat 64 n ∧ 0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧
        m.df = false ∧ WordAt m.dmem X.cell 8 X.w0 ∧ X.w0 < T ∧ PreI σ1 (lineU line) m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σ1 1 X.tbs X.off (lineU line) Val) ∧
    (∀ st', AtTrampU eoK k (eoCtx c (withT X T)) n d1 st' → PreI σ1 (lineU line) st'.data) ∧
    (n = 0 → Val σ1 (lineU line) σ1 (lineU line) d1 d1)

end

public section

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat}

/-- **The head's frame word at the kit's `56` after the initializer** is `tlsC`'s. -/
theorem eo_topo56 {X : DispPool} {σc σ1 : RtState} {line : BitVec 64 × Nat} {G : BitVec 64 → Prop}
    {T : Nat} {d0 d1 : MachineData} (hT : HeadInvT eoK (eoCtx c X) σc line G d0)
    (h : TopoHead eoK (eoCtx c X) σc line G d0 σ1 T d1) {i : Nat} (hi : i < 8) :
    d1.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i)) =
      d0.dmem.get? ((eoCtx c X).base + BitVec.ofNat 64 (56 + i)) := by
  have hfsz : eoK.fsz = 2912 := rfl
  have ho : 56 + i < eoK.fsz := by omega
  refine h.frame hT (DispKit.inRange_of_lt _ ho) (not_headW h.inv (by omega) ho fun s hs ↦ ?_)
  have hsl : s.1 + s.2.1 ≤ 56 := (by decide : ∀ s ∈ eoK.slots, s.1 + s.2.1 ≤ 56) s hs
  exact offSlot_of h.inv.fr ho (by omega) (.inr (by omega))

/-- **`Plan::new`'s dispatch's head from `tlsC` with `TOPOLOGY` not initialized**: through the
initializer, to a stop in `Stp` or, against the head's data `d1` after it (`TopoHead`, `T` threads
detected), the inline path's head or `POOL`'s test (259), as `head_stepU` reaches them with `TOPOLOGY`
initialized. -/
theorem eo_topo (hp : Placed code k) (he2 : Entry2 c nc hs ctrl N) {tb : BitVec 64} {X : DispPool}
    (hit : TlsIt X tb) {Stp : MachineState → Prop} {St : Nat} (hSt : St + 8 ≤ c.S)
    {Rd : RtState → MachineData → Prop} {G : BitVec 64 → Prop} (hinit : TopoInitIn Stp c.rt St Rd G)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    {σc : RtState} {line : BitVec 64 × Nat} (hT : HeadInvT eoK (eoCtx c X) σc line G st.data)
    (hRd : ∀ m : MachineData, Kept st.data.dmem m.dmem →
      SameOutside st.data.dmem m.dmem (fun q ↦ eoK.Stk (eoCtx c X) q ∨ q = X.it) →
      rspOf m = (eoCtx c X).base + 8#64 → Rd σc m) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ σ1 T d1,
      TopoHead eoK (eoCtx c X) σc line G st.data σ1 T d1 ∧
      (AtInlU eoK k (eoCtx c (withT X T)) eoRs d1 st' ∨
        AtPoolU eoK eoRs k (eoCtx c (withT X T)) 259 ((hs.length + 1023) / 1024) d1 st')) st := by
  obtain ⟨r1, r2, -, -, r5, -, -, r8⟩ := eo_headRegs he2 hit hA rfl rfl fun _ _ => rfl
  exact topo_step eoH hp (lA := lvOf (run code jt [3060, 3066, 252] 244 eoK.headS))
    (lB := lvOf (run code jt [252] 3066 (callS 2912)))
    (lC := lvOf (run code jt [252] 3068 (callS 2912)))
    (lD := lvOf (run code jt (dCuts [371, 259]) 252 (restS eoK)))
    (Disp.dTopo.trans (by rw [Disp.dTopo]; rfl)) Disp.ok_dTopo
    (Disp.dTopoC.trans (by rw [Disp.dTopoC]; rfl)) Disp.ok_dTopoC
    (Disp.dTopoB.trans (by rw [Disp.dTopoB]; rfl)) Disp.ok_dTopoB
    (Disp.dRest.trans (by rw [Disp.dRest]; rfl)) Disp.ok_dRest
    Disp.ok_topoKr eoD.okSl eoD.okHs hSt hinit
    (fun env henv => by
      show CmpOp.apply .ult .W64 (env.regs .r15) (BitVec.ofNat 64 1025) = _
      rw [henv .r15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))]
      exact r8 Disp.cN rfl)
    hT ⟨hA.pc, r1, r2, r5⟩ hRd

/-- **`Plan::new`'s dispatch from `tlsC` with neither static initialized**, the first of a process:
`TOPOLOGY`'s initializer, then as `eo_disp_uninit` for the `T` threads it detected. -/
theorem eo_disp_topo (hp : Placed code k) (he2 : Entry2 c nc hs ctrl N) {tb : BitVec 64}
    {X : DispPool} (hit : TlsIt X tb) {St Sp Sd Si Sw : Nat} (hSt : St + 8 ≤ c.S)
    (hSp : Sp + 8 ≤ c.S) (hSd : Sd + drainFrame + 8 ≤ c.S) (hSi : Si + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S)
    {Rd : RtState → MachineData → Prop} {G : BitVec 64 → Prop}
    (htopo : TopoInitIn AtStop c.rt St Rd G) (hinit : PoolInitSpecDf c.rt Sp (X.tbs 0) X.off)
    (hwake : FutexWakeSpec Sw) {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    {σc : RtState} {line : BitVec 64 × Nat} (hT : HeadInvT eoK (eoCtx c X) σc line G st.data)
    (hRd : ∀ m : MachineData, Kept st.data.dmem m.dmem →
      SameOutside st.data.dmem m.dmem (fun q ↦ eoK.Stk (eoCtx c X) q ∨ q = X.it) →
      rspOf m = (eoCtx c X).base + 8#64 → Rd σc m)
    (hBf : ∀ q, Bf q → ¬ eoK.Stk (eoCtx c X) q ∧ ¬ SharedU (eoCtx c X) line q ∧
      (st.data.dmem.get? q).isSome ∧ ¬ σc.own q)
    (hpool : ∀ σ1 T d1, TopoHead eoK (eoCtx c X) σc line G st.data σ1 T d1 →
      PoolSetupHead eoK (eoCtx c (withT X T)) σ1 line d1)
    (hafter : EoAfterTopo k c X σc line G ((hs.length + 1023) / 1024) Sd Si Bf Val PreD PreI st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ σ1 T d1,
      TopoHead eoK (eoCtx c X) σc line G st.data σ1 T d1 ∧
      ((∃ σ' lines', AtDoneU eoK k (eoCtx c (withT X T)) σ1 line Bf Val d1 σ' lines' st') ∨
        ∃ σ2 p wp d2, SetupHead eoK (eoCtx c (withT X T)) σ1 line d1 σ2 p wp d2 ∧
          ∃ σ' lines', AtDoneK eoK k (initCtx (eoCtx c (withT X T)) p wp σ2.tls) σ2 (initLines line) Bf
            Val d2 σ' lines' st')) st := by
  refine Eventually.bind (eo_topo hp he2 hit hSt htopo hA hT hRd) fun s1 h1 => ?_
  rcases h1 with h1 | ⟨σ1, T, d1, hH, h1⟩
  · exact .done _ (.inl h1)
  obtain ⟨hdrain, htr, hpreI, hempty⟩ := hafter σ1 T d1 hH
  refine (eo_disp_ends hp he2 (X := withT X T) hit hSp hSd hSi hSw hinit hwake hA hH.regs hH.df
    (fun i hi => eo_topo56 hT hH hi) hH.inv
    (hpool σ1 T d1 hH) (fun q hq => ?_) hdrain htr hpreI hempty h1).mono
    fun _ h => h.imp_right fun h => ⟨σ1, T, d1, hH, h⟩
  obtain ⟨h2, h3, h4, h5⟩ := hBf q hq
  exact ⟨h2, h3, hH.kept q h5 h4, fun ho => (hH.own q ho).elim h5 (not_isNone_of_isSome h4)⟩

end

#guard_axioms eo_topo
#guard_axioms eo_disp_topo

end ProverX64V3Clmul.Execute.ExecOnce
