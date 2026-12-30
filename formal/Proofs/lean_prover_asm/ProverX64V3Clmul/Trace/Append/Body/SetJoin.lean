module

public import ProverX64V3Clmul.Trace.Append.Body.SetHead
public import ProverX64V3Clmul.Trace.Append.Body.PoolFree

/-!
# The `SET` table's `POOL` test (x86-64)

`set_pool_test`: the `SET` table's `POOL` test (block 309, `SPool`'s directive, block 305's 25), `XPool`'s code but for its labels:
`movl POOL+8(%rip), %eax; testl %eax, %eax; jne .LBB507_301`. It writes no memory and RSP is kept: the code is at the lock
(block 310, `.LBB507_259`) with memory `d`. `POOL`'s setup (`_301`) is not reached: its `Once` word is the entry's `0` where
`PoolWayNew` holds (`pool_init`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `SPool`'s directive is block 309's first; the lock is block 310's. -/
theorem spool_eq : b305Offset + 25 = b309Offset := rfl
theorem slock_eq : b309Offset + 3 = b310Offset := rfl

/-- The `SET` table's `POOL` test (block 309) and the lock's block (310), which the walk does not enter. -/
def spoolSeg : List Directive := b309 ++ b310

theorem spoolSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed spoolSeg (K + b309Offset) :=
  Placed.infix hp (isInfixAt_append_of' b309_in_code b309_next b310_in_code)
    (append_ne_nil (ne_nil_of_length b309_length (by decide)))

/-- The test's branch: `POOL`'s `Once` word not `0`. -/
def cOnce : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 0 8 4) (.load 0 8 4)) (.lit 0)).not

end

set_option Elab.async false

sym_walk wSPool := run spoolSeg (jumpTable spoolSeg) [3] 0 xpoolS

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {σ : RtState} {l : Nat → BitVec 64 × Nat}
  {d : DataMem}

/-- **`POOL`'s `Once` word `0`** where `PoolWayNew` holds (the entry's, `PoolAt`). -/
theorem pool_init (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) :
    WordAt d (addrOf poolLabel + BitVec.ofNat 64 8) 4 0 := by
  have hon : WordAt m.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0 := (h.pool hT).pool.2.1
  refine hon.of_agree fun i hi ↦ ?_
  rw [add_ofNat_add_ofNat]
  exact (static_at h w (.inr (.inl (inRange_off0 (show 8 + i < poolStaticBytes by unfold poolStaticBytes; omega)
    (by decide))))).1

/-- **A table's `POOL` test** (x86-64), at a segment `seg` placed at `K` whose walk has the test's two leaves: from memory `d`, the
lock (directive 3) with the memory still `d`, RSP and DF kept. `POOL`'s setup is not reached. -/
theorem pool_test_run {K : Nat} {seg : List Directive} (hp : Placed seg K) {S0 S1 : SState} {lp : Label}
    (hw1 : run seg (jumpTable seg) [3] 0 xpoolS =
      some [{ conds := [(cOnce, true)], S := S0, stop := .out lp }, { conds := [(cOnce, false)], S := S1, stop := .at 3 }])
    (hmem : S1.mem = []) (hrsp : S1.reg .rsp = some (.reg .rsp)) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (w : PoolWayNew rt C m σ l d) {st : MachineState} (hpc : st.pc = Host.addrOf (K + 0))
    (hd : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (K + 3) ∧ st'.data.dmem = d ∧
      reg st'.data .rsp = reg st.data .rsp ∧ st'.data.df = st.data.df) st := by
  subst hd
  obtain ⟨hmS, -⟩ := poolStatic h hT w
  let env : Env := { Env.ofMachine st.data [(addrOf poolLabel, poolStaticBytes)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hmS, h.pub.poolNw⟩, trivial⟩ ?_
    intro r' r'' b b' m' m'' hr _ h1 _
    have hr1 : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r' ∈ [0] by rw [show r' = 0 by omega]; exact List.mem_singleton_self 0) hr
  have hm0 : Match env xpoolS st.data := match_ofMachine_ro ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
  have once_of : ¬ cOnce.eval env = true := fun hc ↦ by
    have hL : env.load 0 8 4 = BitVec.ofNat 64 0 := eval_load (pool_init h hT w)
    have : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 0 8 4) (env.load 0 8 4)) (BitVec.ofNat 64 0)) = true := hc
    rw [hL] at this
    exact absurd this (by decide)
  refine walk_then hp hw1 hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    exact absurd hc1 once_of
  · rintro ⟨dd, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ ⟨hpc', hm'.dmem_eq_ro hwf hmem,
      hm'.regs .rsp _ hrsp, hm'.df⟩

/-- **The `SET` table's `POOL` test** (x86-64): from block 309 with memory `d`, the lock (block 310) with the memory still `d`,
RSP and DF kept. -/
theorem set_pool_test {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T)
    (w : PoolWayNew rt C m σ l d) {st : MachineState} (hpc : st.pc = Host.addrOf (K0 + b309Offset + 0))
    (hd : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (K0 + b310Offset) ∧ st'.data.dmem = d ∧
      reg st'.data .rsp = reg st.data .rsp ∧ st'.data.df = st.data.df) st :=
  (pool_test_run (spoolSeg_placed hcode) wSPool rfl rfl h hT w hpc hd).mono fun _ h ↦
    ⟨h.1.trans (by rw [Nat.add_assoc K0 b309Offset 3, slock_eq]), h.2⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.pool_init
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.pool_test_run
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_pool_test
