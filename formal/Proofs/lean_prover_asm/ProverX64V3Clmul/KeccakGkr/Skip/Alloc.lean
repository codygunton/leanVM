module

public import ProverX64V3Clmul.KeccakGkr.Skip.Calls
public import ProverX64V3Clmul.KeccakGkr.Skip.Conf
public import ProverX64V3Clmul.KeccakGkr.Skip.Stop

/-!
# What a new slot's allocations take of their run (x86-64)

An empty slot is filled in the program's own run, and in a claim's run on the pool, whose steps keep to the claim's bytes. One proof serves both.

- `AllocRun E rt S' m0 S In`: what that proof takes of the run `E`: its steps, the claim's stack, the input bytes `In`, and the C library's contracts with `S'` bytes of stack.
  `allocRun_seq`: the program's own run. `allocRun_claim`: a claim's ghost run.
- `SkipFail`: one of the closure's allocations failed, and the code alone goes on to its exit. `SkipFail.stop`: in the program's own run that is `SkipStop`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **What a new slot's allocations take of their run `E`** (see the module's docstring). -/
structure AllocRun [Host] (E : RunCfg) (rt : Runtime) (S' : Nat) (m0 : MachineData) (S : Nat) (In : BitVec 64 → Prop) : Prop where
  acc : E.Acc
  rtE : rt = E.rt
  thaw : ∀ d q, ¬ E.Frozen d q
  stk : ∀ q, scratchRet m0 S q → E.Stk q
  inp : ∀ d q, In q → E.Rd d q
  malloc : ∀ σ, SpecR E.tr (Kraken.label! "malloc") (fun m ↦ (RtPre rt S' σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m) ∧ E.OnStk S' m)
    (fun m m' ↦ (∃ σ', Allocated rt S' σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧ m'.df = false)
  calloc : ∀ σ, SpecR E.tr (Kraken.label! "calloc") (fun m ↦ (RtPre rt S' σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ CallRule m) ∧ E.OnStk S' m)
    (fun m m' ↦ CallocPost rt S' σ m m' Host.refuses ∧ m'.df = false)
  memalign : ∀ σ, SpecR E.tr (Kraken.label! "posix_memalign")
    (fun m ↦ (PosixMemalignPre rt S' σ m ∧ CallRule m) ∧ E.OnStk S' m ∧ ∀ q, InRange (reg m .rdi) 8 q → E.Stk q)
    (fun m m' ↦ PosixMemalignBack rt S' σ m m' ∧ m'.df = false)
  memset : SpecR E.tr (Kraken.label! "memset") (fun m ↦ (MemsetPre m ∧ StackOk m S' ∧ DataRule rt (CopyMem S' m) m) ∧
      E.OnStk S' m ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S' MemsetPost m m' ∧ m'.df = false)
  memcpy : SpecR E.tr (Kraken.label! "memcpy") (fun m ↦ (MemcpyPre m ∧ StackOk m S' ∧ DataRule rt (CopyMem S' m) m) ∧
      E.OnStk S' m ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S' MemcpyPost m m' ∧ m'.df = false)

/-- **One of the closure's allocations failed**, as the library refuses: the run is at its return, and the code alone goes on to its exit. -/
def SkipFail [Host] (E : RunCfg) (k : Nat) (st : MachineState) : Prop := ∃ s ∈ skipCalls k, FailAt E s st ∧ Host.refuses

end

public section

variable [Host] {E : RunCfg} {rt : Runtime} {S' S : Nat} {m0 : MachineData} {In : BitVec 64 → Prop}

theorem AllocRun.stk_in (h : AllocRun E rt S' m0 S In) (d : DataMem) (q : BitVec 64) (hq : scratchRet m0 S q) : E.Rd d q ∧ E.Wr d q :=
  h.acc.stk d q (h.stk q hq)

/-- A live block's bytes are the run's. -/
theorem AllocRun.live_in (h : AllocRun E rt S' m0 S In) {σ : RtState} {d : DataMem} (hi : rt.Inv σ d) (hl : LiveApart σ d) {a : BitVec 64} {n : Nat}
    (hb : (a, n) ∈ σ.live) (q : BitVec 64) (hq : InRange a n q) : E.Rd d q ∧ E.Wr d q :=
  (h.acc.live σ d (h.rtE ▸ hi) hl q ⟨_, hb, hq⟩).imp_right fun hw ↦ hw (h.thaw _ _)

/-- A call `j` bytes below `m0`'s RSP is on the run's stack. -/
theorem AllocRun.onStk (h : AllocRun E rt S' m0 S In) {m : MachineData} {j : Nat} (hT : S ≤ (rspOf m0).toNat) (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hr : (rspOf m).toNat + j = (rspOf m0).toNat) (hS : S' + j ≤ S) : E.OnStk S' m := fun q hq ↦ h.stk q (by
  rw [scratchRet_iff (by omega) (by omega)] at hq
  rw [scratchRet_iff hT htop]
  omega)

/-- **A block in the allocations' run** (`exec_at_ro`). -/
theorem AllocRun.exec_at (h : AllocRun E rt S' m0 S In) {ds : List Directive} {k : Nat} {Sx Sy : SState} {x : Exit} {env : Env} {st : MachineState}
    {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds Sx = some (Sy, x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec) (hin : EnvIn (E.Rd st.data.dmem) (E.Wr st.data.dmem) env)
    (hpc : st.pc = Host.addrOf k) (hm : Match env Sx st.data)
    (cont : ∀ st', Match env Sy st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually E.tr R st') : Eventually E.tr R st :=
  (h.acc.run _ (fun st' ↦ Match env Sy st'.data ∧ PcOk env x (Host.addrOf (k + ds.length)) st')
    (exec_atA hk hx hwf hret hin hpc hm fun _ h1 h2 ↦ .done _ ⟨h1, h2⟩)).bindR fun st' h ↦ cont st' h.1 h.2

theorem SkipFail.stop {k : Nat} {st : MachineState} (h : SkipFail (seqCfg rt) k st) : Eventually (step1 Host.exe) (SkipStop k) st := by
  obtain ⟨s, hs, h, why⟩ := h
  exact skipStop_of hs h.pc h.fails why h.seq

/-- **The program's own run.** -/
theorem allocRun_seq (hmal : MallocSpec rt S') (hca : CallocSpec rt S') (hpm : PosixMemalignSpec rt S') (hms : MemsetSpec rt S') (hmc : MemcpySpec rt S') :
    AllocRun (seqCfg rt) rt S' m0 S In where
  acc := seqCfg_acc rt
  rtE := rfl
  thaw _ _ h := h
  stk _ _ := trivial
  inp _ _ _ := trivial
  malloc σ m h := hmal σ m h.1
  calloc σ m h := hca σ m h.1
  memalign _ := memalign_back hpm
  memset m h := hms m h.1
  memcpy m h := hmc m h.1

/-- **A claim's ghost run.** -/
theorem allocRun_claim {T : Nat} (hS : rt.budget ≤ S') {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
    (hh : ∀ q, GBase T R W (fun _ ↦ False) m q → ¬ InHole q) (hstk : ∀ q, scratchRet m0 S q → scratchRet m T q) (hin : ∀ q, In q → R q ∨ W q) :
    AllocRun (claimCfg rt T tb R W m) (ghostRt rt T tb R W (fun _ ↦ False) m) S' m0 S In :=
  have hE := claim_ok (rt := rt) (tb := tb) (H := []) hh
  { acc := hE.acc
    rtE := rfl
    thaw := fun _ _ ⟨_, h, _⟩ ↦ nomatch h
    stk := hstk
    inp := fun d q hq ↦ hE.own d q (hin q hq)
    malloc := fun σ ↦ hE.malloc S' hS σ
    calloc := fun σ ↦ hE.calloc S' hS σ
    memalign := fun σ m₁ h ↦ ghost_posix_memalign hS σ m₁ ⟨h.1, h.2⟩
    memset := fun m₁ h ↦ hE.memset S' hS m₁ ⟨⟨h.1, h.2.2⟩, h.2.1⟩
    memcpy := fun m₁ h ↦ hE.memcpy S' hS m₁ ⟨⟨h.1, h.2.2⟩, h.2.1⟩ }

end

end ProverX64V3Clmul.KeccakGkr.Skip
